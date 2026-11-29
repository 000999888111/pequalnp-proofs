import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1908_aux

private lemma add_mod_sub_cancel {n : Nat} (a b : Nat) (ha : a < n) (hb : b < n) :
    (b + (a + n - b) % n) % n = a := by
  by_cases hle : b ≤ a
  · have h1 : (a + n - b) % n = a - b := by
      have he : a + n - b = (a - b) + n := by omega
      conv_lhs => rw [he]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : b + (a - b) = a := by omega
    rw [h2, Nat.mod_eq_of_lt ha]
  · have h1 : (a + n - b) % n = a + n - b := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : b + (a + n - b) = a + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma sub_mod_add_cancel {n : Nat} (a b : Nat) (ha : a < n) (hb : b < n) :
    ((b + a) % n + n - b) % n = a := by
  by_cases hlt : b + a < n
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : b + a + n - b = a + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have h1 : (b + a) % n = b + a - n := by
      have he : b + a = (b + a - n) + n := by omega
      conv_lhs => rw [he]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : b + a - n + n - b = a := by omega
    rw [h2, Nat.mod_eq_of_lt ha]

private def cycNext {n : Nat} (hn : 0 < n) (x : Fin n) : Fin n :=
  ⟨(x.val + 1) % n, Nat.mod_lt _ hn⟩

private def cycPrev {n : Nat} (hn : 0 < n) (x : Fin n) : Fin n :=
  ⟨(x.val + n - 1) % n, Nat.mod_lt _ hn⟩

private lemma cycNext_cycPrev {n : Nat} (hn : 0 < n) (x : Fin n) :
    cycNext hn (cycPrev hn x) = x := by
  apply Fin.ext
  dsimp [cycNext, cycPrev]
  have hx := x.isLt
  by_cases h0 : x.val = 0
  · rw [h0, zero_add]
    have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (x.val + n - 1) % n = x.val - 1 := by
      have he : x.val + n - 1 = (x.val - 1) + n := by omega
      conv_lhs => rw [he]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : x.val - 1 + 1 = x.val := by omega
    rw [h2, Nat.mod_eq_of_lt hx]

private lemma cycPrev_cycNext {n : Nat} (hn : 0 < n) (x : Fin n) :
    cycPrev hn (cycNext hn x) = x := by
  apply Fin.ext
  dsimp [cycNext, cycPrev]
  have hx := x.isLt
  by_cases hlast : x.val + 1 = n
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (x.val + 1) % n = x.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : x.val + 1 + n - 1 = x.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private lemma cycNext_injective {n : Nat} (hn : 0 < n) : Function.Injective (cycNext hn) := by
  intro a b hab
  have := congrArg (cycPrev hn) hab
  rwa [cycPrev_cycNext, cycPrev_cycNext] at this

private def shiftG {n : Nat} (U : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => ∃ y ∈ U, x.val = (y.val + 1) % n

private lemma mem_shiftG_iff {n : Nat} (hn : 0 < n) (U : Finset (Fin n)) (x : Fin n) :
    x ∈ shiftG U ↔ cycPrev hn x ∈ U := by
  simp only [shiftG, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hnx : cycNext hn y = x := Fin.ext hxy.symm
    have hyx : y = cycPrev hn x := by rw [← hnx, cycPrev_cycNext]
    rwa [← hyx]
  · intro hx
    refine ⟨cycPrev hn x, hx, ?_⟩
    exact (congrArg Fin.val (cycNext_cycPrev hn x)).symm

private lemma shiftG_eq_image {n : Nat} (hn : 0 < n) (U : Finset (Fin n)) :
    shiftG U = U.image (cycNext hn) := by
  ext x
  rw [mem_shiftG_iff hn, Finset.mem_image]
  constructor
  · intro hx; exact ⟨cycPrev hn x, hx, cycNext_cycPrev hn x⟩
  · rintro ⟨y, hy, rfl⟩; rwa [cycPrev_cycNext]

private lemma shiftG_card {n : Nat} (hn : 0 < n) (U : Finset (Fin n)) :
    (shiftG U).card = U.card := by
  rw [shiftG_eq_image hn, Finset.card_image_of_injective _ (cycNext_injective hn)]

private lemma card_sdiff_shiftG_eq {n : Nat} (hn : 0 < n) (A : Finset (Fin n)) :
    (shiftG A \ A).card = (A \ shiftG A).card := by
  have h1 := Finset.card_sdiff_add_card_inter A (shiftG A)
  have h2 := Finset.card_sdiff_add_card_inter (shiftG A) A
  rw [Finset.inter_comm, shiftG_card hn] at h2
  omega

private def evenV {m : Nat} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

private def oddV {m : Nat} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

private def pairOf {m : Nat} (x : Fin (2 * m)) : Fin m :=
  ⟨x.val / 2, by have := x.isLt; omega⟩

private def goodG {m : Nat} (π : Equiv.Perm (Fin (2 * m))) : Prop :=
  ∀ i : Fin (2 * m), (π i).val / 2 = i.val / 2

private def splitSet {m : Nat} (C : Finset (Fin (2 * m))) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => (evenV i ∈ C) ≠ (oddV i ∈ C)

private def fullPairs {m : Nat} (C : Finset (Fin (2 * m))) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => evenV i ∈ C ∧ oddV i ∈ C

private def rimGaps {m : Nat} (hm : 0 < m) (C : Finset (Fin (2 * m))) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => oddV i ∈ C ∧ evenV (cycNext hm i) ∈ C

private def worksG (m k h : Nat) (P : Fin h → Finset (Fin (2 * m))) : Prop :=
  (∀ j, (P j \ shiftG (P j)).card ≤ 1) ∧
  ∀ (U : Finset (Fin (2 * m))) (π ρ : Equiv.Perm (Fin (2 * m))),
    goodG π → goodG ρ →
    let A := U.image (fun i => π i)
    let B := U.image (fun i => ρ i)
    A ≠ B →
    2 * k + 1 ≤ (Finset.univ.filter fun j : Fin h =>
      (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2).card

private def splitCutWorks (m k h : Nat) (P : Fin h → Finset (Fin (2 * m))) : Prop :=
  (∀ j, (P j \ shiftG (P j)).card ≤ 1) ∧
  ∀ S : Finset (Fin m), S.Nonempty →
    2 * k + 1 ≤ (Finset.univ.filter fun j : Fin h =>
      (S ∩ splitSet (P j)).card % 2 = 1).card

private lemma sum_mod_two_congr {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → Nat)
    (h : ∀ x ∈ s, f x % 2 = g x % 2) : (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, g x) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have ha := h a (Finset.mem_insert_self a t)
    have ht := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    omega

private lemma card_fin2m_eq_sum_pairs {m : Nat} (X : Finset (Fin (2 * m))) :
    X.card = ∑ i : Fin m, ((if evenV i ∈ X then 1 else 0) + (if oddV i ∈ X then 1 else 0)) := by
  let E := X.filter fun x : Fin (2 * m) => x.val % 2 = 0
  let O := X.filter fun x : Fin (2 * m) => x.val % 2 = 1
  have hd : Disjoint E O := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  have hu : X = E ∪ O := by
    ext x; simp only [E, O, Finset.mem_union, Finset.mem_filter]
    by_cases hx : x ∈ X <;> simp [hx]; omega
  have hE : E.card = ∑ i : Fin m, if evenV i ∈ X then 1 else 0 := by
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun x _ => pairOf x) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxX, hxe⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq : evenV (pairOf x) = x := Fin.ext (by dsimp [evenV, pairOf]; omega)
      rwa [heq]
    · intro x1 hx1 x2 hx2 heq
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      have hv := congrArg Fin.val heq; dsimp [pairOf] at hv
      exact Fin.ext (by omega)
    · intro i hi
      have hiX := (Finset.mem_filter.mp hi).2
      refine ⟨evenV i, Finset.mem_filter.mpr ⟨hiX, by dsimp [evenV]; omega⟩, ?_⟩
      exact Fin.ext (by dsimp [pairOf, evenV]; omega)
  have hO : O.card = ∑ i : Fin m, if oddV i ∈ X then 1 else 0 := by
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun x _ => pairOf x) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxX, hxo⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq : oddV (pairOf x) = x := Fin.ext (by dsimp [oddV, pairOf]; omega)
      rwa [heq]
    · intro x1 hx1 x2 hx2 heq
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      have hv := congrArg Fin.val heq; dsimp [pairOf] at hv
      exact Fin.ext (by omega)
    · intro i hi
      have hiX := (Finset.mem_filter.mp hi).2
      refine ⟨oddV i, Finset.mem_filter.mpr ⟨hiX, by dsimp [oddV]; omega⟩, ?_⟩
      exact Fin.ext (by dsimp [pairOf, oddV]; omega)
  conv_lhs => rw [hu]
  rw [Finset.card_union_of_disjoint hd, hE, hO, ← Finset.sum_add_distrib]

private lemma card_eq_split_add_two_full {m : Nat} (C : Finset (Fin (2 * m))) :
    C.card = (splitSet C).card + 2 * (fullPairs C).card := by
  rw [card_fin2m_eq_sum_pairs C]
  have hs : (splitSet C).card = ∑ i : Fin m, if (evenV i ∈ C) ≠ (oddV i ∈ C) then 1 else 0 := by
    simp only [splitSet, Finset.card_filter]
  have hf : (fullPairs C).card = ∑ i : Fin m, if evenV i ∈ C ∧ oddV i ∈ C then 1 else 0 := by
    simp only [fullPairs, Finset.card_filter]
  rw [hs, hf, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : evenV i ∈ C <;> by_cases h2 : oddV i ∈ C <;> simp [h1, h2]

private lemma good_preserves_pair_card {m : Nat} (U : Finset (Fin (2 * m)))
    (π : Equiv.Perm (Fin (2 * m))) (hπ : goodG π) (i : Fin m) :
    (if evenV i ∈ U.image (fun x => π x) then 1 else 0) +
      (if oddV i ∈ U.image (fun x => π x) then 1 else 0) =
    (if evenV i ∈ U then 1 else 0) + (if oddV i ∈ U then 1 else 0) := by
  have hbi : ∀ x : Fin (2 * m), π x = evenV i ∨ π x = oddV i ↔ x = evenV i ∨ x = oddV i := by
    intro x
    have hp := hπ x
    constructor
    · rintro (h | h)
      · have hv := congrArg Fin.val h; dsimp [evenV] at hv
        by_cases hx : x.val % 2 = 0
        · left; exact Fin.ext (by dsimp [evenV]; omega)
        · right; exact Fin.ext (by dsimp [oddV]; omega)
      · have hv := congrArg Fin.val h; dsimp [oddV] at hv
        by_cases hx : x.val % 2 = 0
        · left; exact Fin.ext (by dsimp [evenV]; omega)
        · right; exact Fin.ext (by dsimp [oddV]; omega)
    · rintro (rfl | rfl)
      · have hdiv : (evenV i).val / 2 = i.val := by dsimp [evenV]; omega
        rw [hdiv] at hp
        by_cases hpx : (π (evenV i)).val % 2 = 0
        · left; apply Fin.ext; change (π (evenV i)).val = 2 * i.val; omega
        · right; apply Fin.ext; change (π (evenV i)).val = 2 * i.val + 1; omega
      · have hdiv : (oddV i).val / 2 = i.val := by dsimp [oddV]; omega
        rw [hdiv] at hp
        by_cases hpx : (π (oddV i)).val % 2 = 0
        · left; apply Fin.ext; change (π (oddV i)).val = 2 * i.val; omega
        · right; apply Fin.ext; change (π (oddV i)).val = 2 * i.val + 1; omega
  have h1 : π (evenV i) = evenV i ∨ π (evenV i) = oddV i := (hbi (evenV i)).mpr (Or.inl rfl)
  have h2 : π (oddV i) = evenV i ∨ π (oddV i) = oddV i := (hbi (oddV i)).mpr (Or.inr rfl)
  have hne : evenV i ≠ oddV i := fun h => by have := congrArg Fin.val h; dsimp [evenV, oddV] at this; omega
  have hne_im : π (evenV i) ≠ π (oddV i) := fun h => hne (π.injective h)
  have hmem : ∀ y : Fin (2 * m), y ∈ U.image (fun x => π x) ↔ π.symm y ∈ U := fun y => by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hxU, hxy⟩
      have hx : x = π.symm y := by rw [← hxy, Equiv.symm_apply_apply]
      rwa [← hx]
    · intro hy
      exact ⟨π.symm y, hy, Equiv.apply_symm_apply π y⟩
  simp only [hmem]
  rcases h1 with he | he <;> rcases h2 with ho | ho
  · exact False.elim (hne_im (he.trans ho.symm))
  · have s1 : π.symm (evenV i) = evenV i := by conv_lhs => rw [← he]; exact Equiv.symm_apply_apply π (evenV i)
    have s2 : π.symm (oddV i) = oddV i := by conv_lhs => rw [← ho]; exact Equiv.symm_apply_apply π (oddV i)
    rw [s1, s2]
  · have s1 : π.symm (evenV i) = oddV i := by conv_lhs => rw [← ho]; exact Equiv.symm_apply_apply π (oddV i)
    have s2 : π.symm (oddV i) = evenV i := by conv_lhs => rw [← he]; exact Equiv.symm_apply_apply π (evenV i)
    rw [s1, s2, add_comm]
  · exact False.elim (hne_im (he.trans ho.symm))

private lemma worksG_iff_splitCutWorks (m k h : Nat) (P : Fin h → Finset (Fin (2 * m))) :
    worksG m k h P ↔ splitCutWorks m k h P := by
  constructor
  · rintro ⟨harc, hgood⟩
    refine ⟨harc, fun S hSne => ?_⟩
    let U : Finset (Fin (2 * m)) := S.image evenV
    let π : Equiv.Perm (Fin (2 * m)) := Equiv.refl _
    let ρFun : Fin (2 * m) → Fin (2 * m) := fun x =>
      if pairOf x ∈ S then
        if h : x.val % 2 = 0 then ⟨x.val + 1, by have := x.isLt; omega⟩
        else ⟨x.val - 1, by have := x.isLt; omega⟩
      else x
    have hρ_div : ∀ x : Fin (2 * m), (ρFun x).val / 2 = x.val / 2 := by
      intro x; dsimp only [ρFun]; split_ifs <;> dsimp <;> omega
    have hρ_inv : Function.LeftInverse ρFun ρFun := by
      intro x
      have hp : pairOf (ρFun x) = pairOf x := Fin.ext (hρ_div x)
      apply Fin.ext
      by_cases hxS : pairOf x ∈ S
      · dsimp only [ρFun]
        simp only [hxS, ↓reduceIte]
        by_cases hmod : x.val % 2 = 0
        · simp only [hmod, ↓reduceDIte]
          have hpair2 : pairOf (⟨x.val + 1, by have := x.isLt; omega⟩ : Fin (2 * m)) ∈ S := by
            have : pairOf (⟨x.val + 1, by have := x.isLt; omega⟩ : Fin (2 * m)) = pairOf x :=
              Fin.ext (by dsimp [pairOf]; omega)
            rwa [this]
          have hmod2 : ¬ (x.val + 1) % 2 = 0 := by omega
          simp only [hpair2, hmod2, ↓reduceIte, ↓reduceDIte]; omega
        · simp only [hmod, ↓reduceDIte]
          have hpair2 : pairOf (⟨x.val - 1, by have := x.isLt; omega⟩ : Fin (2 * m)) ∈ S := by
            have : pairOf (⟨x.val - 1, by have := x.isLt; omega⟩ : Fin (2 * m)) = pairOf x :=
              Fin.ext (by dsimp [pairOf]; omega)
            rwa [this]
          have hmod2 : (x.val - 1) % 2 = 0 := by omega
          simp only [hpair2, hmod2, ↓reduceIte, ↓reduceDIte]; omega
      · dsimp only [ρFun]; simp [hxS]
    let ρ : Equiv.Perm (Fin (2 * m)) := ⟨ρFun, ρFun, hρ_inv, hρ_inv⟩
    have hπ_good : goodG π := fun _ => rfl
    have hρ_good : goodG ρ := fun x => hρ_div x
    let A := U.image (fun x => π x)
    let B := U.image (fun x => ρ x)
    have hA_eq : A = S.image evenV := by
      ext x; simp [A, U, π]
    have hB_eq : B = S.image oddV := by
      ext x
      simp only [B, U, Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨i, hiS, rfl⟩, rfl⟩
        refine ⟨i, hiS, ?_⟩
        apply Fin.ext; dsimp only [ρ, Equiv.coe_fn_mk, ρFun]
        have hp : pairOf (evenV i) = i := Fin.ext (by dsimp [pairOf, evenV]; omega)
        have hmem : pairOf (evenV i) ∈ S := by rwa [hp]
        have hmod : (evenV i).val % 2 = 0 := by dsimp [evenV]; omega
        simp only [hmem, hmod, ↓reduceIte, ↓reduceDIte]
        rfl
      · rintro ⟨i, hiS, rfl⟩
        refine ⟨evenV i, ⟨i, hiS, rfl⟩, ?_⟩
        apply Fin.ext; dsimp only [ρ, Equiv.coe_fn_mk, ρFun]
        have hp : pairOf (evenV i) = i := Fin.ext (by dsimp [pairOf, evenV]; omega)
        have hmem : pairOf (evenV i) ∈ S := by rwa [hp]
        have hmod : (evenV i).val % 2 = 0 := by dsimp [evenV]; omega
        simp only [hmem, hmod, ↓reduceIte, ↓reduceDIte]
        rfl
    have hAB_ne : A ≠ B := by
      rcases hSne with ⟨i0, hi0⟩
      intro heq
      have hmemA : evenV i0 ∈ A := by rw [hA_eq]; exact Finset.mem_image.mpr ⟨i0, hi0, rfl⟩
      rw [heq, hB_eq] at hmemA
      rcases Finset.mem_image.mp hmemA with ⟨i1, _, h10⟩
      have hv := congrArg Fin.val h10; dsimp [evenV, oddV] at hv; omega
    have hcut := hgood U π ρ hπ_good hρ_good hAB_ne
    have hfilt_eq : (Finset.univ.filter fun j : Fin h => (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2) =
        Finset.univ.filter fun j : Fin h => (S ∩ splitSet (P j)).card % 2 = 1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hAC : (A ∩ P j).card = ∑ i ∈ S, if evenV i ∈ P j then 1 else 0 := by
        rw [hA_eq, ← Finset.card_filter]
        have heven_inj : Function.Injective (@evenV m) := fun a b hab =>
          Fin.ext (by have := congrArg Fin.val hab; dsimp [evenV] at this; omega)
        have him : (S.filter fun i => evenV i ∈ P j).image evenV = S.image evenV ∩ P j := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
          constructor
          · rintro ⟨i, ⟨hiS, hiP⟩, rfl⟩; exact ⟨⟨i, hiS, rfl⟩, hiP⟩
          · rintro ⟨⟨i, hiS, rfl⟩, hiP⟩; exact ⟨i, ⟨hiS, hiP⟩, rfl⟩
        rw [← him, Finset.card_image_of_injective _ heven_inj]
      have hBC : (B ∩ P j).card = ∑ i ∈ S, if oddV i ∈ P j then 1 else 0 := by
        rw [hB_eq, ← Finset.card_filter]
        have hodd_inj : Function.Injective (@oddV m) := fun a b hab =>
          Fin.ext (by have := congrArg Fin.val hab; dsimp [oddV] at this; omega)
        have him : (S.filter fun i => oddV i ∈ P j).image oddV = S.image oddV ∩ P j := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
          constructor
          · rintro ⟨i, ⟨hiS, hiP⟩, rfl⟩; exact ⟨⟨i, hiS, rfl⟩, hiP⟩
          · rintro ⟨⟨i, hiS, rfl⟩, hiP⟩; exact ⟨i, ⟨hiS, hiP⟩, rfl⟩
        rw [← him, Finset.card_image_of_injective _ hodd_inj]
      have hSC : (S ∩ splitSet (P j)).card =
          ∑ i ∈ S, if (evenV i ∈ P j) ≠ (oddV i ∈ P j) then 1 else 0 := by
        rw [← Finset.card_filter]
        congr 1; ext i; simp [splitSet]
      have hmod : ((A ∩ P j).card + (B ∩ P j).card) % 2 = (S ∩ splitSet (P j)).card % 2 := by
        rw [hAC, hBC, hSC, ← Finset.sum_add_distrib]
        refine sum_mod_two_congr S _ _ fun i _ => ?_
        by_cases h1 : evenV i ∈ P j <;> by_cases h2 : oddV i ∈ P j <;> simp [h1, h2]
      omega
    rwa [← hfilt_eq]
  · rintro ⟨harc, hcut⟩
    refine ⟨harc, fun U π ρ hπ hρ hAB => ?_⟩
    let A := U.image (fun x => π x)
    let B := U.image (fun x => ρ x)
    have hpair_eq : ∀ i : Fin m,
        (if evenV i ∈ A then 1 else 0) + (if oddV i ∈ A then 1 else 0) =
        (if evenV i ∈ B then 1 else 0) + (if oddV i ∈ B then 1 else 0) := fun i =>
      (good_preserves_pair_card U π hπ i).trans (good_preserves_pair_card U ρ hρ i).symm
    let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m => (evenV i ∈ A) ≠ (evenV i ∈ B)
    have hSne : S.Nonempty := by
      by_contra hno
      have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hno
      apply hAB
      ext x
      let i := pairOf x
      have hi : i ∉ S := by rw [hemp]; exact Finset.notMem_empty i
      have heven_iff : evenV i ∈ A ↔ evenV i ∈ B := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (iff_of_eq h)⟩)
      have hodd_iff : oddV i ∈ A ↔ oddV i ∈ B := by
        have hp := hpair_eq i
        by_cases h1 : evenV i ∈ A <;> by_cases h2 : evenV i ∈ B <;>
          by_cases h3 : oddV i ∈ A <;> by_cases h4 : oddV i ∈ B <;> simp_all
      by_cases hx : x.val % 2 = 0
      · have : x = evenV i := Fin.ext (by dsimp [evenV, i, pairOf]; omega)
        rwa [this]
      · have : x = oddV i := Fin.ext (by dsimp [oddV, i, pairOf]; omega)
        rwa [this]
    have hS_cut := hcut S hSne
    have hfilt_eq : (Finset.univ.filter fun j : Fin h => (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2) =
        Finset.univ.filter fun j : Fin h => (S ∩ splitSet (P j)).card % 2 = 1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hAC := card_fin2m_eq_sum_pairs (A ∩ P j)
      have hBC := card_fin2m_eq_sum_pairs (B ∩ P j)
      have hSC : (S ∩ splitSet (P j)).card =
          ∑ i : Fin m, if i ∈ S ∧ (evenV i ∈ P j) ≠ (oddV i ∈ P j) then 1 else 0 := by
        rw [← Finset.card_filter]
        congr 1; ext i; simp [splitSet]
      have hmod : ((A ∩ P j).card + (B ∩ P j).card) % 2 = (S ∩ splitSet (P j)).card % 2 := by
        rw [hAC, hBC, hSC, ← Finset.sum_add_distrib]
        refine sum_mod_two_congr Finset.univ _ _ fun i _ => ?_
        have hp := hpair_eq i
        simp only [S, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ha1 : evenV i ∈ A <;> by_cases hb1 : evenV i ∈ B
        · have ho : (oddV i ∈ A) ↔ (oddV i ∈ B) := by
            by_cases ha2 : oddV i ∈ A <;> by_cases hb2 : oddV i ∈ B <;> simp_all
          simp only [ha1, hb1, ho, true_and, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
          omega
        · have ha2 : oddV i ∉ A := by
            intro h; simp only [ha1, hb1, h, ↓reduceIte] at hp; split_ifs at hp <;> omega
          have hb2 : oddV i ∈ B := by
            by_contra h; simp only [ha1, hb1, ha2, h, ↓reduceIte] at hp; omega
          by_cases hc1 : evenV i ∈ P j <;> by_cases hc2 : oddV i ∈ P j <;>
            simp [ha1, hb1, ha2, hb2, hc1, hc2]
        · have ha2 : oddV i ∈ A := by
            by_contra h; simp only [ha1, hb1, h, ↓reduceIte] at hp; split_ifs at hp <;> omega
          have hb2 : oddV i ∉ B := by
            intro h; simp only [ha1, hb1, ha2, h, ↓reduceIte] at hp; omega
          by_cases hc1 : evenV i ∈ P j <;> by_cases hc2 : oddV i ∈ P j <;>
            simp [ha1, hb1, ha2, hb2, hc1, hc2]
        · have ho : (oddV i ∈ A) ↔ (oddV i ∈ B) := by
            by_cases ha2 : oddV i ∈ A <;> by_cases hb2 : oddV i ∈ B <;> simp_all
          simp only [ha1, hb1, ho, false_and, ne_eq, not_true_eq_false, ↓reduceIte]
          omega
      omega
    rwa [hfilt_eq]

private lemma splitSet_card_le_two {m : Nat} (hm : 0 < m) (C : Finset (Fin (2 * m)))
    (harc : (C \ shiftG C).card ≤ 1) : (splitSet C).card ≤ 2 := by
  have hn : 0 < 2 * m := by omega
  let S1 : Finset (Fin m) := Finset.univ.filter fun i => evenV i ∉ C ∧ oddV i ∈ C
  let S2 : Finset (Fin m) := Finset.univ.filter fun i => evenV i ∈ C ∧ oddV i ∉ C
  have hd : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hu : splitSet C = S1 ∪ S2 := by
    ext i; simp only [splitSet, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : evenV i ∈ C <;> by_cases h2 : oddV i ∈ C <;> simp [h1, h2]
  have hS1_le : S1.card ≤ (C \ shiftG C).card := by
    have hodd_inj : Function.Injective (@oddV m) := fun a b hab =>
      Fin.ext (by have := congrArg Fin.val hab; dsimp [oddV] at this; omega)
    have hsub : S1.image oddV ⊆ C \ shiftG C := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases (Finset.mem_filter.mp hi).2 with ⟨hev, hod⟩
      rw [Finset.mem_sdiff, mem_shiftG_iff hn]
      have hp : cycPrev hn (oddV i) = evenV i := by
        apply Fin.ext; dsimp [cycPrev, oddV, evenV]
        have hiL := i.isLt
        have h1 : 2 * i.val + 1 + 2 * m - 1 = 2 * i.val + 2 * m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hp]
      exact ⟨hod, hev⟩
    rw [← Finset.card_image_of_injective S1 hodd_inj]
    exact Finset.card_le_card hsub
  have hS2_le : S2.card ≤ (shiftG C \ C).card := by
    have hodd_inj : Function.Injective (@oddV m) := fun a b hab =>
      Fin.ext (by have := congrArg Fin.val hab; dsimp [oddV] at this; omega)
    have hsub : S2.image oddV ⊆ shiftG C \ C := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases (Finset.mem_filter.mp hi).2 with ⟨hev, hod⟩
      rw [Finset.mem_sdiff, mem_shiftG_iff hn]
      have hp : cycPrev hn (oddV i) = evenV i := by
        apply Fin.ext; dsimp [cycPrev, oddV, evenV]
        have hiL := i.isLt
        have h1 : 2 * i.val + 1 + 2 * m - 1 = 2 * i.val + 2 * m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hp]
      exact ⟨hev, hod⟩
    rw [← Finset.card_image_of_injective S2 hodd_inj]
    exact Finset.card_le_card hsub
  have hsd := card_sdiff_shiftG_eq hn C
  rw [hu, Finset.card_union_of_disjoint hd]
  omega

private lemma rimGaps_and_diff_bounds {m : Nat} (hm : 0 < m) (C : Finset (Fin (2 * m)))
    (harc : (C \ shiftG C).card ≤ 1) :
    (rimGaps hm C).card ≤ (fullPairs C).card + (if (splitSet C).card = 2 then 1 else 0) ∧
    (splitSet C).card + 2 * (fullPairs C).card ≤ 2 * (rimGaps hm C).card + (2 - (splitSet C).card) := by
  have hn : 0 < 2 * m := by omega
  let A_odd : Finset (Fin m) := Finset.univ.filter fun i => oddV i ∈ C
  let startOdd : Finset (Fin m) := Finset.univ.filter fun i => evenV i ∉ C ∧ oddV i ∈ C
  let endOdd : Finset (Fin m) := Finset.univ.filter fun i => oddV i ∈ C ∧ evenV (cycNext hm i) ∉ C
  let endEven : Finset (Fin m) := Finset.univ.filter fun i => evenV i ∈ C ∧ oddV i ∉ C
  have h1 : A_odd.card = (fullPairs C).card + startOdd.card := by
    have hd : Disjoint (fullPairs C) startOdd := by
      rw [Finset.disjoint_left]; intro i a b
      exact (Finset.mem_filter.mp b).2.1 (Finset.mem_filter.mp a).2.1
    have hu : A_odd = fullPairs C ∪ startOdd := by
      ext i; simp only [A_odd, fullPairs, startOdd, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases h1 : evenV i ∈ C <;> by_cases h2 : oddV i ∈ C <;> simp [h1, h2]
    rw [hu, Finset.card_union_of_disjoint hd]
  have h2 : A_odd.card = (rimGaps hm C).card + endOdd.card := by
    have hd : Disjoint (rimGaps hm C) endOdd := by
      rw [Finset.disjoint_left]; intro i a b
      exact (Finset.mem_filter.mp b).2.2 (Finset.mem_filter.mp a).2.2
    have hu : A_odd = rimGaps hm C ∪ endOdd := by
      ext i; simp only [A_odd, rimGaps, endOdd, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases h1 : oddV i ∈ C <;> by_cases h2 : evenV (cycNext hm i) ∈ C <;> simp [h1, h2]
    rw [hu, Finset.card_union_of_disjoint hd]
  have hsplit : (splitSet C).card = startOdd.card + endEven.card := by
    have hd : Disjoint startOdd endEven := by
      rw [Finset.disjoint_left]; intro i a b
      exact (Finset.mem_filter.mp a).2.1 (Finset.mem_filter.mp b).2.1
    have hu : splitSet C = startOdd ∪ endEven := by
      ext i; simp only [splitSet, startOdd, endEven, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases h1 : evenV i ∈ C <;> by_cases h2 : oddV i ∈ C <;> simp [h1, h2]
    rw [hu, Finset.card_union_of_disjoint hd]
  have hodd_inj : Function.Injective (@oddV m) := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val hab; dsimp [oddV] at this; omega)
  have heven_inj : Function.Injective (@evenV m) := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val hab; dsimp [evenV] at this; omega)
  have hso_le : startOdd.card ≤ (C \ shiftG C).card := by
    have hsub : startOdd.image oddV ⊆ C \ shiftG C := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases (Finset.mem_filter.mp hi).2 with ⟨hev, hod⟩
      rw [Finset.mem_sdiff, mem_shiftG_iff hn]
      have hp : cycPrev hn (oddV i) = evenV i := by
        apply Fin.ext; dsimp [cycPrev, oddV, evenV]; have := i.isLt
        have he : 2 * i.val + 1 + 2 * m - 1 = 2 * i.val + 2 * m := by omega
        rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hp]; exact ⟨hod, hev⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hodd_inj] at this
  have heo_add_ee : endOdd.card + endEven.card = (shiftG C \ C).card := by
    let T1 := endOdd.image fun i => evenV (cycNext hm i)
    let T2 := endEven.image oddV
    have hinj1 : Function.Injective (fun i => evenV (cycNext hm i)) :=
      heven_inj.comp (cycNext_injective hm)
    have hd : Disjoint T1 T2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨i2, _, heq⟩
      have hv := congrArg Fin.val heq; dsimp [evenV, oddV] at hv; omega
    have hprev_ev : ∀ i : Fin m, cycPrev hn (evenV (cycNext hm i)) = oddV i := fun i => by
      apply Fin.ext; dsimp [cycPrev, evenV, cycNext, oddV]; have hiL := i.isLt
      by_cases hlast : i.val + 1 = m
      · rw [hlast, Nat.mod_self, mul_zero, zero_add]
        have hlt : 2 * m - 1 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      · have hm1 : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1]
        have he : 2 * (i.val + 1) + 2 * m - 1 = (2 * i.val + 1) + 2 * m := by omega
        rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hprev_od : ∀ i : Fin m, cycPrev hn (oddV i) = evenV i := fun i => by
      apply Fin.ext; dsimp [cycPrev, oddV, evenV]; have := i.isLt
      have he : 2 * i.val + 1 + 2 * m - 1 = 2 * i.val + 2 * m := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have heq : T1 ∪ T2 = shiftG C \ C := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with h1' | h2'
        · rcases Finset.mem_image.mp h1' with ⟨i, hi, rfl⟩
          rcases (Finset.mem_filter.mp hi).2 with ⟨hod, hev⟩
          rw [Finset.mem_sdiff, mem_shiftG_iff hn, hprev_ev i]
          exact ⟨hod, hev⟩
        · rcases Finset.mem_image.mp h2' with ⟨i, hi, rfl⟩
          rcases (Finset.mem_filter.mp hi).2 with ⟨hev, hod⟩
          rw [Finset.mem_sdiff, mem_shiftG_iff hn, hprev_od i]
          exact ⟨hev, hod⟩
      · intro hx
        rw [Finset.mem_sdiff, mem_shiftG_iff hn] at hx
        rcases hx with ⟨hprev, hxNot⟩
        let i := pairOf x
        by_cases hmod : x.val % 2 = 0
        · have hx_eq : x = evenV i := Fin.ext (by dsimp [evenV, i, pairOf]; omega)
          let j := cycPrev hm i
          have hx_eq' : x = evenV (cycNext hm j) := by rw [cycNext_cycPrev]; exact hx_eq
          rw [hx_eq', hprev_ev j] at hprev
          rw [hx_eq'] at hxNot
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, ?_, hx_eq'.symm⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev, hxNot⟩
        · have hx_eq : x = oddV i := Fin.ext (by dsimp [oddV, i, pairOf]; omega)
          rw [hx_eq, hprev_od i] at hprev
          rw [hx_eq] at hxNot
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, ?_, hx_eq.symm⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev, hxNot⟩
    have hc := congrArg Finset.card heq
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hinj1,
      Finset.card_image_of_injective _ hodd_inj] at hc
    exact hc
  have hsd := card_sdiff_shiftG_eq hn C
  split_ifs <;> omega

private lemma chord_crosses_arc_gap {m : Nat} (hm : 0 < m) (C : Finset (Fin (2 * m)))
    (harc : (C \ shiftG C).card ≤ 1)
    (g1 g2 : Fin m) (hgne : g1 ≠ g2)
    (S : Finset (Fin m))
    (hS_def : ∀ i : Fin m, i ∈ S ↔ (i.val + m - (cycNext hm g1).val) % m ≤
      (g2.val + m - (cycNext hm g1).val) % m)
    (hsp2 : (splitSet C).card = 2)
    (hcross : (S ∩ splitSet C).card % 2 = 1) :
    g1 ∈ rimGaps hm C ∨ g2 ∈ rimGaps hm C := by
  have hn : 0 < 2 * m := by omega
  have hg1_not : g1 ∉ S := by
    rw [hS_def]
    have hg1L := g1.isLt; have hg2L := g2.isLt
    have hneq : g1.val ≠ g2.val := fun h => hgne (Fin.ext h)
    have h1 : (g1.val + m - (cycNext hm g1).val) % m = m - 1 := by
      dsimp [cycNext]
      by_cases hlast : g1.val + 1 = m
      · rw [hlast, Nat.mod_self, Nat.sub_zero]
        have he : g1.val + m = g1.val + m := rfl
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hg1L]; omega
      · have hm1 : (g1.val + 1) % m = g1.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1]
        have he : g1.val + m - (g1.val + 1) = m - 1 := by omega
        rw [he, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have hlt : (g2.val + m - (cycNext hm g1).val) % m < m - 1 := by
      have h2 := Nat.mod_lt (g2.val + m - (cycNext hm g1).val) hm
      by_contra hge
      have heq : (g2.val + m - (cycNext hm g1).val) % m = m - 1 := by omega
      have hback1 := add_mod_sub_cancel g1.val (cycNext hm g1).val hg1L (cycNext hm g1).isLt
      have hback2 := add_mod_sub_cancel g2.val (cycNext hm g1).val hg2L (cycNext hm g1).isLt
      rw [h1] at hback1; rw [heq] at hback2
      omega
    omega
  have hg2_in : g2 ∈ S := by rw [hS_def]
  have hS_step : ∀ i : Fin m, i ∈ S → i ≠ g2 → cycNext hm i ∈ S := by
    intro i hiS hine
    rw [hS_def] at hiS ⊢
    let s0 := (cycNext hm g1).val
    change (i.val + m - s0) % m ≤ (g2.val + m - s0) % m at hiS
    change ((cycNext hm i).val + m - s0) % m ≤ (g2.val + m - s0) % m
    have hs0L : s0 < m := (cycNext hm g1).isLt
    have hiL := i.isLt; have hg2L := g2.isLt
    have hd_lt : (i.val + m - s0) % m < (g2.val + m - s0) % m := by
      have hneq : (i.val + m - s0) % m ≠ (g2.val + m - s0) % m := by
        intro heq
        have b1 := add_mod_sub_cancel i.val s0 hiL hs0L
        have b2 := add_mod_sub_cancel g2.val s0 hg2L hs0L
        rw [heq] at b1
        exact hine (Fin.ext (b1.symm.trans b2))
      omega
    have hstep : ((cycNext hm i).val + m - s0) % m = (i.val + m - s0) % m + 1 := by
      dsimp [cycNext]
      have hdg : (i.val + m - s0) % m + 1 < m := by
        have := Nat.mod_lt (g2.val + m - s0) hm; omega
      have hb := add_mod_sub_cancel i.val s0 hiL hs0L
      have hnext : (i.val + 1) % m = (s0 + ((i.val + m - s0) % m + 1)) % m := by
        conv_lhs => rw [← hb]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hnext]
      exact sub_mod_add_cancel ((i.val + m - s0) % m + 1) s0 hdg hs0L
    rw [hstep]; omega
  have hS_step_out : ∀ i : Fin m, i ∉ S → i ≠ g1 → cycNext hm i ∉ S := by
    intro i hiNot hine hnx
    rw [hS_def] at hiNot hnx
    let s0 := (cycNext hm g1).val
    change ¬ (i.val + m - s0) % m ≤ (g2.val + m - s0) % m at hiNot
    change ((cycNext hm i).val + m - s0) % m ≤ (g2.val + m - s0) % m at hnx
    have hs0L : s0 < m := (cycNext hm g1).isLt
    have hiL := i.isLt; have hg2L := g2.isLt
    have hne_last : (i.val + m - s0) % m ≠ m - 1 := by
      intro heq
      have h1 : (g1.val + m - s0) % m = m - 1 := by
        dsimp [s0, cycNext]; have hg1L := g1.isLt
        by_cases hlast : g1.val + 1 = m
        · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hg1L]; omega
        · have hm1 : (g1.val + 1) % m = g1.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1]
          have : g1.val + m - (g1.val + 1) = m - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
      have b1 := add_mod_sub_cancel i.val s0 hiL hs0L
      have b2 := add_mod_sub_cancel g1.val s0 g1.isLt hs0L
      rw [heq] at b1; rw [h1] at b2
      exact hine (Fin.ext (b1.symm.trans b2))
    have hdg : (i.val + m - s0) % m + 1 < m := by
      have := Nat.mod_lt (i.val + m - s0) hm; omega
    have hb := add_mod_sub_cancel i.val s0 hiL hs0L
    have hstep : ((cycNext hm i).val + m - s0) % m = (i.val + m - s0) % m + 1 := by
      dsimp [cycNext]
      have hnext : (i.val + 1) % m = (s0 + ((i.val + m - s0) % m + 1)) % m := by
        conv_lhs => rw [← hb]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hnext]
      exact sub_mod_add_cancel ((i.val + m - s0) % m + 1) s0 hdg hs0L
    rw [hstep] at hnx
    omega
  let S1 : Finset (Fin m) := Finset.univ.filter fun i => evenV i ∉ C ∧ oddV i ∈ C
  let S2 : Finset (Fin m) := Finset.univ.filter fun i => evenV i ∈ C ∧ oddV i ∉ C
  have hd : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro i a b
    exact (Finset.mem_filter.mp a).2.1 (Finset.mem_filter.mp b).2.1
  have hu : splitSet C = S1 ∪ S2 := by
    ext i; simp only [splitSet, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : evenV i ∈ C <;> by_cases h2 : oddV i ∈ C <;> simp [h1, h2]
  have hodd_inj : Function.Injective (@oddV m) := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val hab; dsimp [oddV] at this; omega)
  have hS1_sub : S1.image oddV ⊆ C \ shiftG C := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases (Finset.mem_filter.mp hi).2 with ⟨hev, hod⟩
    rw [Finset.mem_sdiff, mem_shiftG_iff hn]
    have hp : cycPrev hn (oddV i) = evenV i := by
      apply Fin.ext; dsimp [cycPrev, oddV, evenV]; have := i.isLt
      have he : 2 * i.val + 1 + 2 * m - 1 = 2 * i.val + 2 * m := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hp]; exact ⟨hod, hev⟩
  have hS2_sub : S2.image oddV ⊆ shiftG C \ C := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases (Finset.mem_filter.mp hi).2 with ⟨hev, hod⟩
    rw [Finset.mem_sdiff, mem_shiftG_iff hn]
    have hp : cycPrev hn (oddV i) = evenV i := by
      apply Fin.ext; dsimp [cycPrev, oddV, evenV]; have := i.isLt
      have he : 2 * i.val + 1 + 2 * m - 1 = 2 * i.val + 2 * m := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hp]; exact ⟨hev, hod⟩
  have hS1_le : S1.card ≤ 1 := by
    have := Finset.card_le_card hS1_sub; rw [Finset.card_image_of_injective _ hodd_inj] at this; omega
  have hS2_le : S2.card ≤ 1 := by
    have := Finset.card_le_card hS2_sub
    rw [Finset.card_image_of_injective _ hodd_inj, card_sdiff_shiftG_eq hn] at this; omega
  rw [hu, Finset.card_union_of_disjoint hd] at hsp2
  have hS1_1 : S1.card = 1 := by omega
  have hS2_1 : S2.card = 1 := by omega
  rcases Finset.card_eq_one.mp hS1_1 with ⟨a, ha_eq⟩
  rcases Finset.card_eq_one.mp hS2_1 with ⟨b, hb_eq⟩
  have haS1 : a ∈ S1 := by rw [ha_eq]; exact Finset.mem_singleton_self a
  have hbS2 : b ∈ S2 := by rw [hb_eq]; exact Finset.mem_singleton_self b
  have ha_mem : evenV a ∉ C ∧ oddV a ∈ C := (Finset.mem_filter.mp haS1).2
  have hb_mem : evenV b ∈ C ∧ oddV b ∉ C := (Finset.mem_filter.mp hbS2).2
  have hCsdiff : C \ shiftG C = {oddV a} := by
    have hsub' : ({oddV a} : Finset (Fin (2 * m))) ⊆ C \ shiftG C := by
      have : S1.image oddV = {oddV a} := by rw [ha_eq, Finset.image_singleton]
      rwa [← this]
    exact (Finset.eq_of_subset_of_card_le hsub' (by simpa using harc)).symm
  have hSsdiff : shiftG C \ C = {oddV b} := by
    have hsub' : ({oddV b} : Finset (Fin (2 * m))) ⊆ shiftG C \ C := by
      have : S2.image oddV = {oddV b} := by rw [hb_eq, Finset.image_singleton]
      rwa [← this]
    exact (Finset.eq_of_subset_of_card_le hsub' (by rw [card_sdiff_shiftG_eq hn]; simpa using harc)).symm
  have hgap_keep : ∀ i : Fin m, oddV i ∈ C → evenV (cycNext hm i) ∈ C := by
    intro i hiC
    by_contra hnot
    have hmem : evenV (cycNext hm i) ∈ shiftG C \ C := by
      rw [Finset.mem_sdiff, mem_shiftG_iff hn]
      have hp : cycPrev hn (evenV (cycNext hm i)) = oddV i := by
        apply Fin.ext; dsimp [cycPrev, evenV, cycNext, oddV]; have hiL := i.isLt
        by_cases hlast : i.val + 1 = m
        · rw [hlast, Nat.mod_self, mul_zero, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · have hm1 : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1]
          have he : 2 * (i.val + 1) + 2 * m - 1 = (2 * i.val + 1) + 2 * m := by omega
          rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hp]; exact ⟨hiC, hnot⟩
    rw [hSsdiff, Finset.mem_singleton] at hmem
    have hv := congrArg Fin.val hmem; dsimp [evenV, oddV] at hv; omega
  have hpair_keep : ∀ i : Fin m, i ≠ b → evenV i ∈ C → oddV i ∈ C := by
    intro i hib hev
    by_contra hnot
    have hmem : oddV i ∈ shiftG C \ C := by
      rw [Finset.mem_sdiff, mem_shiftG_iff hn]
      have hp : cycPrev hn (oddV i) = evenV i := by
        apply Fin.ext; dsimp [cycPrev, oddV, evenV]; have := i.isLt
        have he : 2 * i.val + 1 + 2 * m - 1 = 2 * i.val + 2 * m := by omega
        rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hp]; exact ⟨hev, hnot⟩
    rw [hSsdiff, Finset.mem_singleton] at hmem
    exact hib (hodd_inj hmem)
  have hstep_C : ∀ i : Fin m, oddV i ∈ C → cycNext hm i ≠ b → oddV (cycNext hm i) ∈ C :=
    fun i hi hnb => hpair_keep (cycNext hm i) hnb (hgap_keep i hi)
  have hsp_eq : splitSet C = {a, b} := by
    rw [hu, ha_eq, hb_eq]; ext z; simp
  have hab_ne : a ≠ b := fun h => hb_mem.2 (h ▸ ha_mem.2)
  have hab_diff : (a ∈ S) ≠ (b ∈ S) := by
    rw [hsp_eq] at hcross
    by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
    · have : S ∩ {a, b} = {a, b} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨And.right, by rintro (rfl | rfl) <;> simp [haS, hbS]⟩
      rw [this, Finset.card_pair hab_ne] at hcross; omega
    · simp [haS, hbS]
    · simp [haS, hbS]
    · have : S ∩ {a, b} = ∅ := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro hz (rfl | rfl); exact haS hz; exact hbS hz
      rw [this, Finset.card_empty] at hcross; omega
  let walk : Nat → Fin m := fun t => ⟨(a.val + t) % m, Nat.mod_lt _ hm⟩
  have hwalk_0 : walk 0 = a := Fin.ext (by dsimp [walk]; rw [Nat.mod_eq_of_lt a.isLt])
  have hwalk_step : ∀ t : Nat, walk (t + 1) = cycNext hm (walk t) := fun t => by
    apply Fin.ext; dsimp [walk, cycNext]; rw [Nat.mod_add_mod, Nat.add_assoc]
  let distB := (b.val + m - a.val) % m
  have hdistB_pos : 0 < distB := by
    dsimp [distB]; have haL := a.isLt; have hbL := b.isLt
    have hne : a.val ≠ b.val := fun h => hab_ne (Fin.ext h)
    by_cases hle : a.val ≤ b.val
    · have he : b.val + m - a.val = (b.val - a.val) + m := by omega
      conv_rhs => rw [he]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hdistB_lt : distB < m := Nat.mod_lt _ hm
  have hwalk_B : walk distB = b := Fin.ext (add_mod_sub_cancel b.val a.val b.isLt a.isLt)
  have hwalk_odd : ∀ t : Nat, t < distB → oddV (walk t) ∈ C := by
    intro t
    induction t with
    | zero => intro _; rw [hwalk_0]; exact ha_mem.2
    | succ t ih =>
      intro ht
      rw [hwalk_step]
      have hnb : cycNext hm (walk t) ≠ b := by
        intro heq
        rw [← hwalk_step] at heq
        have h1 := sub_mod_add_cancel (t + 1) a.val (by omega) a.isLt
        have h2 : (walk (t + 1)).val = b.val := congrArg Fin.val heq
        dsimp [walk] at h2
        rw [h2] at h1
        change distB = t + 1 at h1
        omega
      exact hstep_C (walk t) (ih (by omega)) hnb
  have hreach_g : ∀ target : Fin m, (∀ t, t < distB → walk t ≠ target) →
      (a ∈ S → target = g2 → b ∈ S) ∧ (a ∉ S → target = g1 → b ∉ S) := by
    intro target havoid
    constructor
    · intro haS htg
      subst htg
      have hall : ∀ t, t ≤ distB → walk t ∈ S := by
        intro t
        induction t with
        | zero => intro _; rw [hwalk_0]; exact haS
        | succ t ih =>
          intro ht
          rw [hwalk_step]
          exact hS_step (walk t) (ih (by omega)) (havoid t (by omega))
      rw [← hwalk_B]; exact hall distB le_rfl
    · intro haNot htg
      subst htg
      have hall : ∀ t, t ≤ distB → walk t ∉ S := by
        intro t
        induction t with
        | zero => intro _; rw [hwalk_0]; exact haNot
        | succ t ih =>
          intro ht
          rw [hwalk_step]
          exact hS_step_out (walk t) (ih (by omega)) (havoid t (by omega))
      rw [← hwalk_B]; exact hall distB le_rfl
  by_cases haS : a ∈ S
  · right
    have hbNot : b ∉ S := fun hbS => hab_diff (by simp [haS, hbS])
    have hex : ∃ t, t < distB ∧ walk t = g2 := by
      by_contra hno; push Not at hno
      exact hbNot ((hreach_g g2 hno).1 haS rfl)
    rcases hex with ⟨t, ht, htg⟩
    have hod : oddV g2 ∈ C := htg ▸ hwalk_odd t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hod, hgap_keep g2 hod⟩
  · left
    have hbS : b ∈ S := by by_contra hnb; exact hab_diff (by simp [haS, hnb])
    have hex : ∃ t, t < distB ∧ walk t = g1 := by
      by_contra hno; push Not at hno
      exact (hreach_g g1 hno).2 haS rfl hbS
    rcases hex with ⟨t, ht, htg⟩
    have hod : oddV g1 ∈ C := htg ▸ hwalk_odd t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hod, hgap_keep g1 hod⟩

private lemma lower_bounds {m k h : Nat} (hm : 0 < m) (hk : 0 < k)
    (P : Fin h → Finset (Fin (2 * m))) (hw : splitCutWorks m k h P) :
    (2 * k + 1) * (m + 1) ≤ 2 * h ∧
    (2 * k + 1) * m + 2 * (((k + 1) * m - h) + (3 * ((k + 1) * m - h) - m)) ≤ ∑ j : Fin h, (P j).card := by
  let r := 2 * k + 1
  let base := (k + 1) * m
  let q := base - h
  rcases hw with ⟨harc, hcut⟩
  let degG : Fin m → Nat := fun i => (Finset.univ.filter fun j : Fin h => i ∈ splitSet (P j)).card
  let spokes : Finset (Fin h) := Finset.univ.filter fun j => (splitSet (P j)).card = 1
  let chords : Finset (Fin h) := Finset.univ.filter fun j => (splitSet (P j)).card = 2
  let trivs : Finset (Fin h) := Finset.univ.filter fun j => (splitSet (P j)).card = 0
  let s := spokes.card
  let E2 := chords.card
  let z := trivs.card
  have hpart_h : E2 + s + z = h := by
    have hd1 : Disjoint chords spokes := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (chords ∪ spokes) trivs := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have c := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1' | h1'
      · have a := (Finset.mem_filter.mp h1').2; omega
      · have b := (Finset.mem_filter.mp h1').2; omega
    have hu : chords ∪ spokes ∪ trivs = Finset.univ := by
      ext j; simp only [chords, spokes, trivs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      have := splitSet_card_le_two hm (P j) (harc j)
      omega
    have hc : (chords ∪ spokes ∪ trivs).card = h := by rw [hu, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc
    exact hc
  have hdeg_ge : ∀ i : Fin m, r ≤ degG i := by
    intro i
    have h1 := hcut {i} (Finset.singleton_nonempty i)
    have h2 : (Finset.univ.filter fun j : Fin h => ({i} ∩ splitSet (P j)).card % 2 = 1) =
        Finset.univ.filter fun j : Fin h => i ∈ splitSet (P j) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ splitSet (P j) <;> simp [hi]
    rw [h2] at h1
    exact h1
  have hs_ge : r ≤ s := by
    have h1 := hcut Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have h2 : (Finset.univ.filter fun j : Fin h => (Finset.univ ∩ splitSet (P j)).card % 2 = 1) = spokes := by
      ext j; simp only [spokes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.univ_inter]
      have := splitSet_card_le_two hm (P j) (harc j)
      omega
    rw [h2] at h1
    exact h1
  have hsum_deg : ∑ i : Fin m, degG i = 2 * E2 + s := by
    have h1 : ∑ i : Fin m, degG i = ∑ j : Fin h, (splitSet (P j)).card := by
      simp only [degG, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1]
    have h2 : ∑ j : Fin h, (splitSet (P j)).card =
        (∑ j ∈ chords, (splitSet (P j)).card) + (∑ j ∈ spokes, (splitSet (P j)).card) +
        (∑ j ∈ trivs, (splitSet (P j)).card) := by
      have hd1 : Disjoint chords spokes := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
      have hd2 : Disjoint (chords ∪ spokes) trivs := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have c := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h1' | h1'
        · have a := (Finset.mem_filter.mp h1').2; omega
        · have b := (Finset.mem_filter.mp h1').2; omega
      have hu : chords ∪ spokes ∪ trivs = Finset.univ := by
        ext j; simp only [chords, spokes, trivs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        have := splitSet_card_le_two hm (P j) (harc j); omega
      rw [← hu, Finset.sum_union hd2, Finset.sum_union hd1]
    rw [h2]
    have hc1 : ∑ j ∈ chords, (splitSet (P j)).card = 2 * E2 := by
      calc ∑ j ∈ chords, (splitSet (P j)).card
          = ∑ _j ∈ chords, 2 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
        _ = 2 * E2 := by simp only [Finset.sum_const, smul_eq_mul, E2]; omega
    have hc2 : ∑ j ∈ spokes, (splitSet (P j)).card = s := by
      calc ∑ j ∈ spokes, (splitSet (P j)).card
          = ∑ _j ∈ spokes, 1 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
        _ = s := by simp only [Finset.sum_const, smul_eq_mul, mul_one, s]
    have hc3 : ∑ j ∈ trivs, (splitSet (P j)).card = 0 :=
      Finset.sum_eq_zero fun j hj => (Finset.mem_filter.mp hj).2
    rw [hc1, hc2, hc3, add_zero]
  have hsum_deg_ge : r * m ≤ 2 * E2 + s := by
    rw [← hsum_deg]
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hdeg_ge i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    rw [mul_comm] at h1
    exact h1
  have h2h_ge : r * (m + 1) ≤ 2 * h := by
    have : r * (m + 1) = r * m + r := by ring
    omega
  refine ⟨h2h_ge, ?_⟩
  let D : Nat := ∑ j : Fin h, (fullPairs (P j)).card
  have hcost_eq : ∑ j : Fin h, (P j).card = (2 * E2 + s) + 2 * D := by
    have h1 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => card_eq_split_add_two_full (P j)
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ j : Fin h, (splitSet (P j)).card = 2 * E2 + s := by
      rw [← hsum_deg]
      simp only [degG, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h2]
  by_cases hq0 : base ≤ h
  · have hqz : q = 0 := by dsimp [q]; omega
    change r * m + 2 * (q + (3 * q - m)) ≤ ∑ j : Fin h, (P j).card
    rw [hqz, hcost_eq]
    omega
  · have hq_pos : 0 < q := by dsimp [q]; omega
    have hbase_eq : base = h + q := by dsimp [q]; omega
    let Delta := (2 * E2 + s) - r * m
    have hDelta_eq : 2 * E2 + s = r * m + Delta := by omega
    have hs_eq : s + Delta + 2 * z = m - 2 * q := by
      have h2b : 2 * base = r * m + m := by dsimp [base, r]; ring
      omega
    have hm_ge2 : 2 ≤ m := by omega
    let w : Fin m → Nat := fun g => (Finset.univ.filter fun j : Fin h => g ∈ rimGaps hm (P j)).card
    have hsum_w : ∑ g : Fin m, w g ≤ D + E2 := by
      have h1 : ∑ g : Fin m, w g = ∑ j : Fin h, (rimGaps hm (P j)).card := by
        simp only [w, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1]
      have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
        (rimGaps_and_diff_bounds hm (P j) (harc j)).1
      rw [Finset.sum_add_distrib] at h2
      have hE2 : (∑ j : Fin h, if (splitSet (P j)).card = 2 then 1 else 0) = E2 := by
        simp only [E2, chords, Finset.card_filter]
      rw [hE2] at h2
      exact h2
    let N : Nat := ∑ g : Fin m, (k + 1 - w g)
    let Exc : Nat := ∑ g : Fin m, (w g - (k + 1))
    have hw_bal : (∑ g : Fin m, w g) + N = base + Exc := by
      have h1 : ∑ g : Fin m, (w g + (k + 1 - w g)) = ∑ g : Fin m, ((k + 1) + (w g - (k + 1))) :=
        Finset.sum_congr rfl fun g _ => by omega
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm m (k + 1)] at h1
      exact h1
    let L : Finset (Fin m) := Finset.univ.filter fun g => w g ≤ k
    have hN_L : N = ∑ g ∈ L, (k + 1 - w g) := by
      dsimp only [N]
      symm
      refine Finset.sum_subset (Finset.subset_univ L) fun g _ hg => ?_
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hg
      omega
    have hN_le_s : N ≤ s := by
      by_cases hL0 : L.card = 0
      · have hLe : L = ∅ := Finset.card_eq_zero.mp hL0
        rw [hN_L, hLe, Finset.sum_empty]; exact Nat.zero_le s
      · by_cases hL1 : L.card = 1
        · rcases Finset.card_eq_one.mp hL1 with ⟨g0, hg0⟩
          rw [hN_L, hg0, Finset.sum_singleton]
          dsimp [r] at hs_ge
          omega
        · have hL2 : 2 ≤ L.card := by omega
          let t := L.card
          let emb : Fin t ↪o Fin m := L.orderEmbOfFin rfl
          let spOf : Fin m → Nat := fun i =>
            (spokes.filter fun j => i ∈ splitSet (P j)).card
          have hsum_spOf : ∑ i : Fin m, spOf i = s := by
            simp only [spOf, Finset.card_filter]
            rw [Finset.sum_comm]
            have h1 : ∀ j ∈ spokes, (∑ i : Fin m, if i ∈ splitSet (P j) then 1 else 0) = 1 := fun j hj => by
              rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              exact (Finset.mem_filter.mp hj).2
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
          let gOrd : Fin t → Fin m := fun a => emb a
          have hg_inj : Function.Injective gOrd := emb.injective
          have hL_im : Finset.univ.image gOrd = L := by
            ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, gOrd]
            constructor
            · rintro ⟨a, rfl⟩; exact Finset.orderEmbOfFin_mem L rfl a
            · intro hx
              have hx' : x ∈ Set.range (L.orderEmbOfFin rfl) := by
                rw [Finset.range_orderEmbOfFin L rfl]; exact hx
              exact Set.mem_range.mp hx'
          let nextA : Fin t → Fin t := fun a => ⟨(a.val + 1) % t, Nat.mod_lt _ (by omega)⟩
          let arcS : Fin t → Finset (Fin m) := fun a =>
            let g1 := gOrd a
            let g2 := gOrd (nextA a)
            Finset.univ.filter fun i : Fin m =>
              (i.val + m - (cycNext hm g1).val) % m ≤ (g2.val + m - (cycNext hm g1).val) % m
          have harc_cut : ∀ a : Fin t,
              r ≤ (∑ i ∈ arcS a, spOf i) + w (gOrd a) + w (gOrd (nextA a)) := by
            intro a
            let g1 := gOrd a
            let g2 := gOrd (nextA a)
            have hgne : g1 ≠ g2 := by
              intro heq
              have := hg_inj heq
              have hv := congrArg Fin.val this; dsimp [nextA] at hv
              have haL := a.isLt
              by_cases hlast : a.val + 1 = t
              · rw [hlast, Nat.mod_self] at hv; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
            have hSne : (arcS a).Nonempty := ⟨g2, by simp [arcS, g2]⟩
            have h1 := hcut (arcS a) hSne
            let SpA := spokes.filter fun j => ∃ i ∈ arcS a, i ∈ splitSet (P j)
            let W1 := Finset.univ.filter fun j : Fin h => g1 ∈ rimGaps hm (P j)
            let W2 := Finset.univ.filter fun j : Fin h => g2 ∈ rimGaps hm (P j)
            have hsub : (Finset.univ.filter fun j : Fin h => (arcS a ∩ splitSet (P j)).card % 2 = 1) ⊆
                SpA ∪ W1 ∪ W2 := by
              intro j hj
              have hodd := (Finset.mem_filter.mp hj).2
              have hle2 := splitSet_card_le_two hm (P j) (harc j)
              by_cases h0 : (splitSet (P j)).card = 0
              · have he : splitSet (P j) = ∅ := Finset.card_eq_zero.mp h0
                rw [he, Finset.inter_empty] at hodd; simp at hodd
              · by_cases hsp1 : (splitSet (P j)).card = 1
                · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
                  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp1⟩, ?_⟩
                  have hne_i : (arcS a ∩ splitSet (P j)).Nonempty :=
                    Finset.card_pos.mp (by omega)
                  rcases hne_i with ⟨i, hi⟩
                  exact ⟨i, (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hi).2⟩
                · have hsp2 : (splitSet (P j)).card = 2 := by omega
                  have hcr := chord_crosses_arc_gap hm (P j) (harc j) g1 g2 hgne (arcS a)
                    (fun i => by simp [arcS, g1, g2]) hsp2 hodd
                  rcases hcr with h1' | h2'
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩))
                  · exact Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'⟩)
            have hSpA_le : SpA.card ≤ ∑ i ∈ arcS a, spOf i := by
              have hsub2 : SpA ⊆ (arcS a).biUnion fun i => spokes.filter fun j => i ∈ splitSet (P j) := by
                intro j hj
                rcases Finset.mem_filter.mp hj with ⟨hjS, i, hiA, hiP⟩
                exact Finset.mem_biUnion.mpr ⟨i, hiA, Finset.mem_filter.mpr ⟨hjS, hiP⟩⟩
              exact le_trans (Finset.card_le_card hsub2) Finset.card_biUnion_le
            have hc1 := Finset.card_le_card hsub
            have hc2 := Finset.card_union_le (SpA ∪ W1) W2
            have hc3 := Finset.card_union_le SpA W1
            have hw1 : W1.card = w (gOrd a) := rfl
            have hw2 : W2.card = w (gOrd (nextA a)) := rfl
            omega
          have harc_disj : ∀ a b : Fin t, a ≠ b → Disjoint (arcS a) (arcS b) := by
            intro a b hab
            rw [Finset.disjoint_left]
            intro i hia hib
            have hmem_iff : ∀ c : Fin t, i ∈ arcS c ↔
                (c.val + 1 < t ∧ (gOrd c).val < i.val ∧ i.val ≤ (gOrd (nextA c)).val) ∨
                (c.val + 1 = t ∧ ((gOrd c).val < i.val ∨ i.val ≤ (gOrd (nextA c)).val)) := by
              intro c
              simp only [arcS, Finset.mem_filter, Finset.mem_univ, true_and]
              have hcL := c.isLt
              by_cases hlast : c.val + 1 = t
              · have hnx : nextA c = ⟨0, by omega⟩ := Fin.ext (by dsimp [nextA]; rw [hlast, Nat.mod_self])
                have hlt_ord : (gOrd (nextA c)).val < (gOrd c).val := by
                  rw [hnx]; exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
                have hg1L := (gOrd c).isLt; have hg2L := (gOrd (nextA c)).isLt; have hiL := i.isLt
                have hgt_iff : ((i.val + m - (cycNext hm (gOrd c)).val) % m ≤
                    ((gOrd (nextA c)).val + m - (cycNext hm (gOrd c)).val) % m) ↔
                    ((gOrd c).val < i.val ∨ i.val ≤ (gOrd (nextA c)).val) := by
                  dsimp [cycNext]
                  by_cases hgm : (gOrd c).val + 1 = m
                  · rw [hgm, Nat.mod_self, Nat.sub_zero, Nat.sub_zero,
                      Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hiL, Nat.mod_eq_of_lt hg2L]
                    omega
                  · have hm1 : ((gOrd c).val + 1) % m = (gOrd c).val + 1 := Nat.mod_eq_of_lt (by omega)
                    rw [hm1]
                    have h2 : ((gOrd (nextA c)).val + m - ((gOrd c).val + 1)) % m =
                        (gOrd (nextA c)).val + m - ((gOrd c).val + 1) := Nat.mod_eq_of_lt (by omega)
                    rw [h2]
                    by_cases hge : (gOrd c).val + 1 ≤ i.val
                    · have h1 : (i.val + m - ((gOrd c).val + 1)) % m = i.val - ((gOrd c).val + 1) := by
                        have he : i.val + m - ((gOrd c).val + 1) = (i.val - ((gOrd c).val + 1)) + m := by omega
                        conv_lhs => rw [he]
                        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                      rw [h1]; omega
                    · rw [Nat.mod_eq_of_lt (by omega)]; omega
                rw [hgt_iff]; simp [hlast]
              · have hlt_c : c.val + 1 < t := by omega
                have hnx : nextA c = ⟨c.val + 1, hlt_c⟩ := Fin.ext (by dsimp [nextA]; rw [Nat.mod_eq_of_lt hlt_c])
                have hlt_ord : (gOrd c).val < (gOrd (nextA c)).val := by
                  rw [hnx]; exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
                have hg1L := (gOrd c).isLt; have hg2L := (gOrd (nextA c)).isLt; have hiL := i.isLt
                have hlt_iff : ((i.val + m - (cycNext hm (gOrd c)).val) % m ≤
                    ((gOrd (nextA c)).val + m - (cycNext hm (gOrd c)).val) % m) ↔
                    ((gOrd c).val < i.val ∧ i.val ≤ (gOrd (nextA c)).val) := by
                  dsimp [cycNext]
                  have hm1 : ((gOrd c).val + 1) % m = (gOrd c).val + 1 := Nat.mod_eq_of_lt (by omega)
                  rw [hm1]
                  have h2 : ((gOrd (nextA c)).val + m - ((gOrd c).val + 1)) % m =
                      (gOrd (nextA c)).val - ((gOrd c).val + 1) := by
                    have he : (gOrd (nextA c)).val + m - ((gOrd c).val + 1) =
                        ((gOrd (nextA c)).val - ((gOrd c).val + 1)) + m := by omega
                    conv_lhs => rw [he]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [h2]
                  by_cases hge : (gOrd c).val + 1 ≤ i.val
                  · have h1 : (i.val + m - ((gOrd c).val + 1)) % m = i.val - ((gOrd c).val + 1) := by
                      have he : i.val + m - ((gOrd c).val + 1) = (i.val - ((gOrd c).val + 1)) + m := by omega
                      conv_lhs => rw [he]
                      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    rw [h1]; omega
                  · rw [Nat.mod_eq_of_lt (by omega)]; omega
                rw [hlt_iff]; simp [hlast, hlt_c]
            rw [hmem_iff a] at hia
            rw [hmem_iff b] at hib
            have hne_v : a.val ≠ b.val := fun h => hab (Fin.ext h)
            rcases hia with ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2⟩ <;> rcases hib with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2⟩
            · by_cases hlt : a.val < b.val
              · have hle : (nextA a).val ≤ b.val := by
                  dsimp [nextA]; rw [Nat.mod_eq_of_lt ha1]; omega
                have hord : (gOrd (nextA a)).val ≤ (gOrd b).val := emb.monotone hle
                omega
              · have hle : (nextA b).val ≤ a.val := by
                  dsimp [nextA]; rw [Nat.mod_eq_of_lt hb1]; omega
                have hord : (gOrd (nextA b)).val ≤ (gOrd a).val := emb.monotone hle
                omega
            · have hnx : nextA b = ⟨0, by omega⟩ := Fin.ext (by dsimp [nextA]; rw [hb1, Nat.mod_self])
              have hord1 : (gOrd (nextA b)).val ≤ (gOrd a).val := by
                rw [hnx]; exact emb.monotone (by change 0 ≤ a.val; omega)
              have hord2 : (gOrd (nextA a)).val ≤ (gOrd b).val := by
                have : (nextA a).val ≤ b.val := by dsimp [nextA]; rw [Nat.mod_eq_of_lt ha1]; omega
                exact emb.monotone this
              omega
            · have hnx : nextA a = ⟨0, by omega⟩ := Fin.ext (by dsimp [nextA]; rw [ha1, Nat.mod_self])
              have hord1 : (gOrd (nextA a)).val ≤ (gOrd b).val := by
                rw [hnx]; exact emb.monotone (by change 0 ≤ b.val; omega)
              have hord2 : (gOrd (nextA b)).val ≤ (gOrd a).val := by
                have : (nextA b).val ≤ a.val := by dsimp [nextA]; rw [Nat.mod_eq_of_lt hb1]; omega
                exact emb.monotone this
              omega
            · omega
          have hsum_cuts := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => harc_cut a
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            Finset.sum_add_distrib] at hsum_cuts
          have hsum_sp_le : (∑ a : Fin t, ∑ i ∈ arcS a, spOf i) ≤ s := by
            rw [← Finset.sum_biUnion fun a _ b _ hab => harc_disj a b hab, ← hsum_spOf]
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          have hsum_w1 : (∑ a : Fin t, w (gOrd a)) = ∑ g ∈ L, w g := by
            rw [← hL_im, Finset.sum_image fun a _ b _ hab => hg_inj hab]
          have hnextA_bij : Function.Bijective nextA := by
            refine ⟨fun a b hab => ?_, fun b => ?_⟩
            · have hv := congrArg Fin.val hab; dsimp [nextA] at hv
              have ha := a.isLt; have hb := b.isLt
              apply Fin.ext
              by_cases h1 : a.val + 1 = t <;> by_cases h2 : b.val + 1 = t
              · omega
              · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
              · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
              · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
            · refine ⟨⟨(b.val + t - 1) % t, Nat.mod_lt _ (by omega)⟩, ?_⟩
              apply Fin.ext; dsimp [nextA]; have hb := b.isLt
              by_cases hb0 : b.val = 0
              · have h1 : (t - 1) % t = t - 1 := Nat.mod_eq_of_lt (by omega)
                rw [hb0, zero_add, h1]
                have he : t - 1 + 1 = t := by omega
                rw [he, Nat.mod_self]
              · have h1 : (b.val + t - 1) % t = b.val - 1 := by
                  have he : b.val + t - 1 = (b.val - 1) + t := by omega
                  conv_lhs => rw [he]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1]
                have he : b.val - 1 + 1 = b.val := by omega
                rw [he, Nat.mod_eq_of_lt hb]
          have hsum_w2 : (∑ a : Fin t, w (gOrd (nextA a))) = ∑ g ∈ L, w g := by
            rw [← hsum_w1]
            exact Fintype.sum_bijective nextA hnextA_bij _ _ fun _ => rfl
          rw [hsum_w1, hsum_w2] at hsum_cuts
          have hN_add : (∑ g ∈ L, w g) + N = t * (k + 1) := by
            rw [hN_L, ← Finset.sum_add_distrib]
            have h1 : ∀ g ∈ L, w g + (k + 1 - w g) = k + 1 := fun g hg => by
              have := (Finset.mem_filter.mp hg).2; omega
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
          have hN_ge_t : t ≤ N := by
            rw [hN_L]
            have h1 : ∀ g ∈ L, 1 ≤ k + 1 - w g := fun g hg => by
              have := (Finset.mem_filter.mp hg).2; omega
            have h2 := Finset.sum_le_sum h1
            simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
            exact h2
          have htr : t * r = 2 * (t * (k + 1)) - t := by
            have h1 : t * r + t = 2 * (t * (k + 1)) := by dsimp [r]; ring
            omega
          omega
    have hD_ge_q : q + Exc + z ≤ D := by omega
    let Di : Fin m → Nat := fun i => (Finset.univ.filter fun j : Fin h => i ∈ fullPairs (P j)).card
    have hsum_Di : ∑ i : Fin m, Di i = D := by
      simp only [Di, D, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    let diffJI : Fin h → Fin m → Nat := fun j i =>
      ((if i ∈ splitSet (P j) then 1 else 0) + 2 * (if i ∈ fullPairs (P j) then 1 else 0)) -
      ((if cycPrev hm i ∈ rimGaps hm (P j) then 1 else 0) + (if i ∈ rimGaps hm (P j) then 1 else 0))
    have hdiff_ge : ∀ (j : Fin h) (i : Fin m),
        (if cycPrev hm i ∈ rimGaps hm (P j) then 1 else 0) + (if i ∈ rimGaps hm (P j) then 1 else 0) ≤
        (if i ∈ splitSet (P j) then 1 else 0) + 2 * (if i ∈ fullPairs (P j) then 1 else 0) := by
      intro j i
      simp only [splitSet, fullPairs, rimGaps, Finset.mem_filter, Finset.mem_univ, true_and, cycNext_cycPrev]
      by_cases h1 : evenV i ∈ P j <;> by_cases h2 : oddV i ∈ P j <;>
        by_cases h3 : oddV (cycPrev hm i) ∈ P j <;> by_cases h4 : evenV (cycNext hm i) ∈ P j <;>
        simp [h1, h2, h3, h4]
    let ei : Fin m → Nat := fun i => ∑ j : Fin h, diffJI j i
    have hterm_eq : ∀ i : Fin m, degG i + 2 * Di i = w (cycPrev hm i) + w i + ei i := by
      intro i
      have h1 : degG i + 2 * Di i = ∑ j : Fin h,
          ((if i ∈ splitSet (P j) then 1 else 0) + 2 * (if i ∈ fullPairs (P j) then 1 else 0)) := by
        simp only [degG, Di, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      have h2 : w (cycPrev hm i) + w i = ∑ j : Fin h,
          ((if cycPrev hm i ∈ rimGaps hm (P j) then 1 else 0) + (if i ∈ rimGaps hm (P j) then 1 else 0)) := by
        simp only [w, Finset.card_filter, ← Finset.sum_add_distrib]
      rw [h1, h2]
      dsimp only [ei]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hdiff_ge j i
      dsimp only [diffJI]
      omega
    have hsum_ei : ∑ i : Fin m, ei i ≤ s + 2 * z := by
      have h1 : ∑ i : Fin m, ei i = ∑ j : Fin h, ∑ i : Fin m, diffJI j i := by
        dsimp only [ei]; exact Finset.sum_comm
      rw [h1]
      have hper_j : ∀ j : Fin h, (∑ i : Fin m, diffJI j i) ≤ 2 - (splitSet (P j)).card := by
        intro j
        have hadd : (∑ i : Fin m, diffJI j i) +
            (∑ i : Fin m, ((if cycPrev hm i ∈ rimGaps hm (P j) then 1 else 0) +
              (if i ∈ rimGaps hm (P j) then 1 else 0))) =
            ∑ i : Fin m, ((if i ∈ splitSet (P j) then 1 else 0) +
              2 * (if i ∈ fullPairs (P j) then 1 else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have := hdiff_ge j i; dsimp only [diffJI]; omega
        have hprev_bij : Function.Bijective (cycPrev hm) :=
          ⟨fun a b hab => by have := congrArg (cycNext hm) hab; rwa [cycNext_cycPrev, cycNext_cycPrev] at this,
           fun b => ⟨cycNext hm b, cycPrev_cycNext hm b⟩⟩
        have hl : ∑ i : Fin m, ((if cycPrev hm i ∈ rimGaps hm (P j) then 1 else 0) +
            (if i ∈ rimGaps hm (P j) then 1 else 0)) = 2 * (rimGaps hm (P j)).card := by
          rw [Finset.sum_add_distrib]
          have ha : ∑ i : Fin m, (if cycPrev hm i ∈ rimGaps hm (P j) then 1 else 0) =
              ∑ i : Fin m, (if i ∈ rimGaps hm (P j) then 1 else 0) :=
            Fintype.sum_bijective (cycPrev hm) hprev_bij _ _ fun _ => rfl
          rw [ha, ← two_mul, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hr : ∑ i : Fin m, ((if i ∈ splitSet (P j) then 1 else 0) +
            2 * (if i ∈ fullPairs (P j) then 1 else 0)) =
            (splitSet (P j)).card + 2 * (fullPairs (P j)).card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter,
            Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.univ_inter]
        rw [hl, hr] at hadd
        have hbd := (rimGaps_and_diff_bounds hm (P j) (harc j)).2
        omega
      have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hper_j j
      have hrhs : ∑ j : Fin h, (2 - (splitSet (P j)).card) = s + 2 * z := by
        have hd1 : Disjoint chords spokes := by
          rw [Finset.disjoint_left]; intro j h1 h2
          have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
        have hd2 : Disjoint (chords ∪ spokes) trivs := by
          rw [Finset.disjoint_left]; intro j h1 h2
          have c := (Finset.mem_filter.mp h2).2
          rcases Finset.mem_union.mp h1 with h1' | h1'
          · have a := (Finset.mem_filter.mp h1').2; omega
          · have b := (Finset.mem_filter.mp h1').2; omega
        have hu : chords ∪ spokes ∪ trivs = Finset.univ := by
          ext j; simp only [chords, spokes, trivs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          have := splitSet_card_le_two hm (P j) (harc j); omega
        rw [← hu, Finset.sum_union hd2, Finset.sum_union hd1]
        have hc1 : ∑ j ∈ chords, (2 - (splitSet (P j)).card) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [(Finset.mem_filter.mp hj).2]; rfl
        have hc2 : ∑ j ∈ spokes, (2 - (splitSet (P j)).card) = s := by
          rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]]
          simp [s]
        have hc3 : ∑ j ∈ trivs, (2 - (splitSet (P j)).card) = 2 * z := by
          rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]]
          simp [z, mul_comm]
        rw [hc1, hc2, hc3, zero_add]
      omega
    have hDi_le : ∀ i : Fin m, Di i ≤ (w (cycPrev hm i) - (k + 1)) + (w i - (k + 1)) + ei i := by
      intro i
      have h1 := hterm_eq i
      have h2 := hdeg_ge i
      dsimp [r] at h2
      omega
    have hD_le : D ≤ 2 * Exc + s + 2 * z := by
      rw [← hsum_Di]
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hDi_le i
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
      have hprev_bij : Function.Bijective (cycPrev hm) :=
        ⟨fun a b hab => by have := congrArg (cycNext hm) hab; rwa [cycNext_cycPrev, cycNext_cycPrev] at this,
         fun b => ⟨cycNext hm b, cycPrev_cycNext hm b⟩⟩
      have hshift : (∑ i : Fin m, (w (cycPrev hm i) - (k + 1))) = Exc :=
        Fintype.sum_bijective (cycPrev hm) hprev_bij _ _ fun _ => rfl
      rw [hshift] at h1
      dsimp only [Exc] at h1 ⊢
      omega
    change r * m + 2 * (q + (3 * q - m)) ≤ ∑ j : Fin h, (P j).card
    rw [hcost_eq, hDelta_eq]
    omega

private lemma card_filter_fin_getElem_eq_countP {α : Type*} (L : List α) (p : α → Prop)
    [DecidablePred p] :
    (Finset.univ.filter fun j : Fin L.length => p L[j.val]).card = L.countP (fun a => decide (p a)) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hsplit : (Finset.univ.filter fun j : Fin (a :: t).length => p (a :: t)[j.val]).card =
        (if p a then 1 else 0) + (Finset.univ.filter fun j : Fin t.length => p t[j.val]).card := by
      let S0 := (Finset.univ.filter fun j : Fin (t.length + 1) => p (a :: t)[j.val]).filter fun j => j.val = 0
      let S1 := (Finset.univ.filter fun j : Fin (t.length + 1) => p (a :: t)[j.val]).filter fun j => 0 < j.val
      have hd : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have b1 := (Finset.mem_filter.mp h2).2; omega
      have hu : (Finset.univ.filter fun j : Fin (t.length + 1) => p (a :: t)[j.val]) = S0 ∪ S1 := by
        ext j; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hj : j.val = 0
        · simp [hj]
        · have hpos : 0 < j.val := by omega
          simp [hj, hpos]
      have hc0 : S0.card = if p a then 1 else 0 := by
        by_cases hpa : p a
        · simp only [hpa, ↓reduceIte]
          have heq : S0 = {⟨0, Nat.zero_lt_succ _⟩} := by
            ext j; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hj0⟩; exact Fin.ext hj0
            · rintro rfl; exact ⟨hpa, rfl⟩
          rw [heq, Finset.card_singleton]
        · simp only [hpa, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj hj0
          have hpj := (Finset.mem_filter.mp hj).2
          have : (a :: t)[j.val] = a := by simp [hj0]
          rw [this] at hpj; exact hpa hpj
      have hc1 : S1.card = (Finset.univ.filter fun j : Fin t.length => p t[j.val]).card := by
        refine Finset.card_bij (fun j hj => ⟨j.val - 1, by have := j.isLt; have := (Finset.mem_filter.mp hj).2; omega⟩)
          ?_ ?_ ?_
        · intro j hj
          have hpj := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          have hpos := (Finset.mem_filter.mp hj).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hidx : (a :: t)[j.val] = t[j.val - 1]'(by have := j.isLt; omega) := by
            obtain ⟨k, hk⟩ : ∃ k, j.val = k + 1 := ⟨j.val - 1, by omega⟩
            simp [hk]
          rwa [hidx] at hpj
        · intro j1 hj1 j2 hj2 heq
          have hv := congrArg Fin.val heq; dsimp at hv
          have h1 := (Finset.mem_filter.mp hj1).2; have h2 := (Finset.mem_filter.mp hj2).2
          exact Fin.ext (by omega)
        · intro k hk
          have hpk := (Finset.mem_filter.mp hk).2
          refine ⟨⟨k.val + 1, by have := k.isLt; omega⟩, ?_, Fin.ext (by simp)⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
          simpa using hpk
      change (Finset.univ.filter fun j : Fin (t.length + 1) => p (a :: t)[j.val]).card = _
      rw [hu, Finset.card_union_of_disjoint hd, hc0, hc1]
    rw [hsplit, ih, List.countP_cons]
    by_cases hpa : p a <;> simp [hpa, add_comm]

private lemma sum_fin_getElem_eq_list_sum {α : Type*} (L : List α) (f : α → Nat) :
    ∑ j : Fin L.length, f L[j.val] = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    change ∑ j : Fin (t.length + 1), f (a :: t)[j.val] = f a + ∑ j : Fin t.length, f t[j.val]
    rw [Fin.sum_univ_succ]
    simp

private def spokeScan {m : Nat} (i : Fin m) : Finset (Fin (2 * m)) :=
  {evenV i}

private def rim1Scan {m : Nat} (hm : 0 < m) (i : Fin m) : Finset (Fin (2 * m)) :=
  {oddV i, evenV (cycNext hm i)}

private def rim2Scan {m : Nat} (hm : 0 < m) (i : Fin m) : Finset (Fin (2 * m)) :=
  let i1 := cycNext hm i
  let i2 := cycNext hm i1
  {oddV i, evenV i1, oddV i1, evenV i2}

private lemma spokeScan_props {m : Nat} (i : Fin m) :
    (spokeScan i \ shiftG (spokeScan i)).card ≤ 1 ∧
    (spokeScan i).card = 1 ∧
    splitSet (spokeScan i) = {i} := by
  refine ⟨?_, Finset.card_singleton _, ?_⟩
  · have := Finset.card_le_card (Finset.sdiff_subset (s := spokeScan i) (t := shiftG (spokeScan i)))
    simpa [spokeScan] using this
  · ext x
    simp only [splitSet, spokeScan, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hno : oddV x ≠ evenV i := fun h => by have := congrArg Fin.val h; dsimp [oddV, evenV] at this; omega
    have hev : evenV x = evenV i ↔ x = i :=
      ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp [evenV] at this; omega), fun h => h ▸ rfl⟩
    simp [hno, hev]

private lemma rim1Scan_props {m : Nat} (hm : 2 ≤ m) (i : Fin m) :
    (rim1Scan (by omega : 0 < m) i \ shiftG (rim1Scan (by omega : 0 < m) i)).card ≤ 1 ∧
    (rim1Scan (by omega : 0 < m) i).card = 2 ∧
    splitSet (rim1Scan (by omega : 0 < m) i) = {i, cycNext (by omega : 0 < m) i} := by
  have hm0 : 0 < m := by omega
  have hn : 0 < 2 * m := by omega
  have hne_oe : ∀ a b : Fin m, oddV a ≠ evenV b := fun a b h => by
    have := congrArg Fin.val h; dsimp [oddV, evenV] at this; omega
  have hne_i : i ≠ cycNext hm0 i := by
    intro h; have hv := congrArg Fin.val h; dsimp [cycNext] at hv; have hi := i.isLt
    by_cases hlast : i.val + 1 = m
    · rw [hlast, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hnx_eq : cycNext hn (oddV i) = evenV (cycNext hm0 i) := by
    apply Fin.ext; dsimp [cycNext, oddV, evenV]; have hi := i.isLt
    by_cases hlast : i.val + 1 = m
    · rw [hlast, Nat.mod_self, mul_zero]
      have he : 2 * i.val + 1 + 1 = 2 * m := by omega
      rw [he, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨?_, Finset.card_pair (hne_oe i (cycNext hm0 i)), ?_⟩
  · have hsub : rim1Scan hm0 i \ shiftG (rim1Scan hm0 i) ⊆ {oddV i} := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxR, hxN⟩
      simp only [rim1Scan, Finset.mem_insert, Finset.mem_singleton] at hxR
      rcases hxR with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exfalso; apply hxN
        rw [mem_shiftG_iff hn, ← hnx_eq, cycPrev_cycNext]
        simp [rim1Scan]
    have := Finset.card_le_card hsub; simpa using this
  · ext x
    simp only [splitSet, rim1Scan, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    have he_inj : ∀ a b : Fin m, evenV a = evenV b ↔ a = b := fun a b =>
      ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp [evenV] at this; omega), fun h => h ▸ rfl⟩
    have ho_inj : ∀ a b : Fin m, oddV a = oddV b ↔ a = b := fun a b =>
      ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp [oddV] at this; omega), fun h => h ▸ rfl⟩
    simp only [(hne_oe i x).symm, hne_oe x (cycNext hm0 i), he_inj, ho_inj, false_or, or_false]
    by_cases h1 : x = i <;> by_cases h2 : x = cycNext hm0 i
    · exact False.elim (hne_i (h1.symm.trans h2))
    · simp [h1, hne_i]
    · simp [h2, hne_i.symm]
    · simp [h1, h2]

private lemma rim2Scan_props {m : Nat} (hm : 3 ≤ m) (i : Fin m) :
    (rim2Scan (by omega : 0 < m) i \ shiftG (rim2Scan (by omega : 0 < m) i)).card ≤ 1 ∧
    (rim2Scan (by omega : 0 < m) i).card = 4 ∧
    splitSet (rim2Scan (by omega : 0 < m) i) =
      {i, cycNext (by omega : 0 < m) (cycNext (by omega : 0 < m) i)} := by
  have hm0 : 0 < m := by omega
  have hn : 0 < 2 * m := by omega
  let i1 := cycNext hm0 i
  let i2 := cycNext hm0 i1
  have hne_oe : ∀ a b : Fin m, oddV a ≠ evenV b := fun a b h => by
    have := congrArg Fin.val h; dsimp [oddV, evenV] at this; omega
  have hne_01 : i ≠ i1 := by
    intro h; have hv := congrArg Fin.val h; dsimp [i1, cycNext] at hv; have hi := i.isLt
    by_cases hlast : i.val + 1 = m
    · rw [hlast, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hne_12 : i1 ≠ i2 := by
    intro h; have hv := congrArg Fin.val h; dsimp [i2, cycNext] at hv; have hi := i1.isLt
    by_cases hlast : i1.val + 1 = m
    · rw [hlast, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hne_02 : i ≠ i2 := by
    intro h
    have hv := congrArg Fin.val h
    have hi2_val : i2.val = (i.val + 2) % m := by
      dsimp [i2, i1, cycNext]; rw [Nat.mod_add_mod, Nat.add_assoc]
    rw [hi2_val] at hv
    have hi := i.isLt
    by_cases hlt : i.val + 2 < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have he : i.val + 2 = (i.val + 2 - m) + m := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hnx_o : ∀ a : Fin m, cycNext hn (oddV a) = evenV (cycNext hm0 a) := fun a => by
    apply Fin.ext; dsimp [cycNext, oddV, evenV]; have ha := a.isLt
    by_cases hlast : a.val + 1 = m
    · rw [hlast, Nat.mod_self, mul_zero]
      have he : 2 * a.val + 1 + 1 = 2 * m := by omega
      rw [he, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hnx_e : ∀ a : Fin m, cycNext hn (evenV a) = oddV a := fun a => by
    apply Fin.ext; dsimp [cycNext, evenV, oddV]; have ha := a.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
  have he_inj : ∀ a b : Fin m, evenV a = evenV b ↔ a = b := fun a b =>
    ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp [evenV] at this; omega), fun h => h ▸ rfl⟩
  have ho_inj : ∀ a b : Fin m, oddV a = oddV b ↔ a = b := fun a b =>
    ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp [oddV] at this; omega), fun h => h ▸ rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have hsub : rim2Scan hm0 i \ shiftG (rim2Scan hm0 i) ⊆ {oddV i} := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxR, hxN⟩
      simp only [rim2Scan, Finset.mem_insert, Finset.mem_singleton] at hxR
      rcases hxR with rfl | rfl | rfl | rfl
      · exact Finset.mem_singleton_self _
      · exfalso; apply hxN
        rw [mem_shiftG_iff hn, ← hnx_o i, cycPrev_cycNext]
        simp [rim2Scan]
      · exfalso; apply hxN
        rw [mem_shiftG_iff hn, ← hnx_e i1, cycPrev_cycNext]
        simp [rim2Scan, i1]
      · exfalso; apply hxN
        rw [mem_shiftG_iff hn, ← hnx_o i1, cycPrev_cycNext]
        simp [rim2Scan, i1]
    have := Finset.card_le_card hsub; simpa using this
  · have h1 : oddV i ≠ evenV i1 := hne_oe i i1
    have h2 : oddV i ≠ oddV i1 := fun h => hne_01 ((ho_inj i i1).mp h)
    have h3 : oddV i ≠ evenV i2 := hne_oe i i2
    have h4 : evenV i1 ≠ oddV i1 := (hne_oe i1 i1).symm
    have h5 : evenV i1 ≠ evenV i2 := fun h => hne_12 ((he_inj i1 i2).mp h)
    have h6 : oddV i1 ≠ evenV i2 := hne_oe i1 i2
    change ({oddV i, evenV i1, oddV i1, evenV i2} : Finset (Fin (2 * m))).card = 4
    simp [h1, h2, h3, h4, h5, h6]
  · ext x
    simp only [splitSet, rim2Scan, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    change ((evenV x = oddV i ∨ evenV x = evenV i1 ∨ evenV x = oddV i1 ∨ evenV x = evenV i2) ≠
      (oddV x = oddV i ∨ oddV x = evenV i1 ∨ oddV x = oddV i1 ∨ oddV x = evenV i2)) ↔
      (x = i ∨ x = i2)
    simp only [(hne_oe i x).symm, (hne_oe i1 x).symm, hne_oe x i1, hne_oe x i2,
      he_inj, ho_inj, false_or, or_false]
    by_cases h0 : x = i <;> by_cases h1 : x = i1 <;> by_cases h2 : x = i2
    · exact False.elim (hne_01 (h0.symm.trans h1))
    · exact False.elim (hne_01 (h0.symm.trans h1))
    · exact False.elim (hne_02 (h0.symm.trans h2))
    · simp [h0, hne_01, hne_02]
    · exact False.elim (hne_12 (h1.symm.trans h2))
    · simp [h1, hne_01.symm, hne_12]
    · simp [h2, hne_02.symm, hne_12.symm]
    · simp [h0, h1, h2]

private lemma split_cut_spoke {m : Nat} (S : Finset (Fin m)) (i : Fin m) :
    ((S ∩ splitSet (spokeScan i)).card % 2 = 1) ↔ i ∈ S := by
  rw [(spokeScan_props i).2.2]
  by_cases hi : i ∈ S <;> simp [hi]

private lemma split_cut_rim1 {m : Nat} (hm : 2 ≤ m) (S : Finset (Fin m)) (i : Fin m) :
    ((S ∩ splitSet (rim1Scan (by omega : 0 < m) i)).card % 2 = 1) ↔
      ((i ∈ S) ≠ (cycNext (by omega : 0 < m) i ∈ S)) := by
  have hm0 : 0 < m := by omega
  rw [(rim1Scan_props hm i).2.2]
  have hne : i ≠ cycNext hm0 i := by
    intro h; have hv := congrArg Fin.val h; dsimp [cycNext] at hv; have hi := i.isLt
    by_cases hlast : i.val + 1 = m
    · rw [hlast, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  by_cases h1 : i ∈ S <;> by_cases h2 : cycNext hm0 i ∈ S
  · have : S ∩ {i, cycNext hm0 i} = {i, cycNext hm0 i} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨And.right, by rintro (rfl | rfl) <;> simp [h1, h2]⟩
    rw [this, Finset.card_pair hne]; simp [h1, h2]
  · have : S ∩ {i, cycNext hm0 i} = {i} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨hz, rfl | rfl⟩; rfl; exact False.elim (h2 hz), by rintro rfl; exact ⟨h1, Or.inl rfl⟩⟩
    rw [this, Finset.card_singleton]; simp [h1, h2]
  · have : S ∩ {i, cycNext hm0 i} = {cycNext hm0 i} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨hz, rfl | rfl⟩; exact False.elim (h1 hz); rfl, by rintro rfl; exact ⟨h2, Or.inr rfl⟩⟩
    rw [this, Finset.card_singleton]; simp [h1, h2]
  · have : S ∩ {i, cycNext hm0 i} = ∅ := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro hz (rfl | rfl); exact h1 hz; exact h2 hz
    rw [this, Finset.card_empty]; simp [h1, h2]

private lemma split_cut_rim2 {m : Nat} (hm : 3 ≤ m) (S : Finset (Fin m)) (i : Fin m) :
    ((S ∩ splitSet (rim2Scan (by omega : 0 < m) i)).card % 2 = 1) ↔
      ((i ∈ S) ≠ (cycNext (by omega : 0 < m) (cycNext (by omega : 0 < m) i) ∈ S)) := by
  have hm0 : 0 < m := by omega
  let i2 := cycNext hm0 (cycNext hm0 i)
  change ((S ∩ splitSet (rim2Scan hm0 i)).card % 2 = 1) ↔ ((i ∈ S) ≠ (i2 ∈ S))
  rw [(rim2Scan_props hm i).2.2]
  have hne : i ≠ i2 := by
    intro h
    have hv := congrArg Fin.val h
    have hi2 : i2.val = (i.val + 2) % m := by
      dsimp [i2, cycNext]; rw [Nat.mod_add_mod, Nat.add_assoc]
    rw [hi2] at hv; have hi := i.isLt
    by_cases hlt : i.val + 2 < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have he : i.val + 2 = (i.val + 2 - m) + m := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
  by_cases h1 : i ∈ S <;> by_cases h2 : i2 ∈ S
  · have : S ∩ {i, i2} = {i, i2} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨And.right, by rintro (rfl | rfl) <;> simp [h1, h2]⟩
    rw [this, Finset.card_pair hne]; simp [h1, h2]
  · have : S ∩ {i, i2} = {i} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨hz, rfl | rfl⟩; rfl; exact False.elim (h2 hz), by rintro rfl; exact ⟨h1, Or.inl rfl⟩⟩
    rw [this, Finset.card_singleton]; simp [h1, h2]
  · have : S ∩ {i, i2} = {i2} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨hz, rfl | rfl⟩; exact False.elim (h1 hz); rfl, by rintro rfl; exact ⟨h2, Or.inr rfl⟩⟩
    rw [this, Finset.card_singleton]; simp [h1, h2]
  · have : S ∩ {i, i2} = ∅ := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro hz (rfl | rfl); exact h1 hz; exact h2 hz
    rw [this, Finset.card_empty]; simp [h1, h2]

private lemma list_to_works {m k h : Nat} (L : List (Finset (Fin (2 * m))))
    (hlen : L.length = h)
    (harc : ∀ C ∈ L, (C \ shiftG C).card ≤ 1)
    (hcard4 : ∀ C ∈ L, C.card ≤ 4)
    (hcost : (L.map Finset.card).sum = (2 * k + 1) * m + 2 * (((k + 1) * m - h) + (3 * ((k + 1) * m - h) - m)))
    (hcut : ∀ S : Finset (Fin m), S.Nonempty →
      2 * k + 1 ≤ L.countP (fun C => decide ((S ∩ splitSet C).card % 2 = 1))) :
    ∃ P : Fin h → Finset (Fin (2 * m)),
      splitCutWorks m k h P ∧
      (∑ j : Fin h, (P j).card) = (2 * k + 1) * m + 2 * (((k + 1) * m - h) + (3 * ((k + 1) * m - h) - m)) ∧
      ∀ j, (P j).card ≤ 4 := by
  subst hlen
  let P : Fin L.length → Finset (Fin (2 * m)) := fun j => L[j.val]
  refine ⟨P, ⟨fun j => harc L[j.val] (List.getElem_mem _), fun S hSne => ?_⟩, ?_,
    fun j => hcard4 L[j.val] (List.getElem_mem _)⟩
  · rw [card_filter_fin_getElem_eq_countP L (fun C => (S ∩ splitSet C).card % 2 = 1)]
    exact hcut S hSne
  · rw [sum_fin_getElem_eq_list_sum L Finset.card]
    exact hcost

private lemma list_countP_replicate {α : Type*} (n : Nat) (a : α) (p : α → Bool) :
    (List.replicate n a).countP p = if p a then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.countP_cons, ih]
    cases p a <;> simp

private lemma list_countP_flatten {α : Type*} (Ls : List (List α)) (p : α → Bool) :
    Ls.flatten.countP p = (Ls.map fun l => l.countP p).sum := by
  induction Ls with
  | nil => simp
  | cons a t ih =>
    rw [List.flatten_cons, List.countP_append, List.map_cons, List.sum_cons, ih]

private lemma list_countP_finRange {n : Nat} (f : Fin n → Bool) :
    (List.finRange n).countP f = (Finset.univ.filter fun i : Fin n => f i = true).card := by
  have h1 := card_filter_fin_getElem_eq_countP (List.finRange n) (fun i : Fin n => f i = true)
  have hlen : (List.finRange n).length = n := List.length_finRange
  have h2 : (List.finRange n).countP (fun i => decide (f i = true)) = (List.finRange n).countP f := by
    refine congrArg (fun g => (List.finRange n).countP g) (funext fun i => by cases f i <;> rfl)
  rw [← h2, ← h1]
  refine Finset.card_bij (fun j _ => (List.finRange n)[j.val]) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro j1 _ j2 _ heq
    have h1' : ((List.finRange n)[j1.val]).val = j1.val := by simp
    have h2' : ((List.finRange n)[j2.val]).val = j2.val := by simp
    have := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro i hi
    refine ⟨⟨i.val, by rw [hlen]; exact i.isLt⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq : (List.finRange n)[i.val]'(by rw [hlen]; exact i.isLt) = i := by
        apply Fin.ext; simp
      simpa [heq] using (Finset.mem_filter.mp hi).2
    · apply Fin.ext; simp

private lemma list_sum_map_finRange {n : Nat} (f : Fin n → Nat) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← sum_fin_getElem_eq_list_sum (List.finRange n) f]
  have hlen : (List.finRange n).length = n := List.length_finRange
  refine Finset.sum_bij (fun j _ => (List.finRange n)[j.val]) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j1 _ j2 _ heq
    have h1' : ((List.finRange n)[j1.val]).val = j1.val := by simp
    have h2' : ((List.finRange n)[j2.val]).val = j2.val := by simp
    have := congrArg Fin.val heq; exact Fin.ext (by omega)
  · intro i _
    refine ⟨⟨i.val, by rw [hlen]; exact i.isLt⟩, Finset.mem_univ _, Fin.ext (by simp)⟩
  · intro _ _; rfl

private lemma cycle_has_two_transitions {m : Nat} (hm : 2 ≤ m) (S : Finset (Fin m))
    (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ) :
    2 ≤ (Finset.univ.filter fun i : Fin m => (i ∈ S) ≠ (cycNext (by omega : 0 < m) i ∈ S)).card := by
  have hm0 : 0 < m := by omega
  let A1 := Finset.univ.filter fun i : Fin m => i ∈ S ∧ cycNext hm0 i ∉ S
  let A2 := Finset.univ.filter fun i : Fin m => i ∉ S ∧ cycNext hm0 i ∈ S
  have hd : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hsub : A1 ∪ A2 ⊆ Finset.univ.filter fun i : Fin m => (i ∈ S) ≠ (cycNext hm0 i ∈ S) := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hi with h1 | h2
    · rcases (Finset.mem_filter.mp h1).2 with ⟨ha, hb⟩; simp [ha, hb]
    · rcases (Finset.mem_filter.mp h2).2 with ⟨ha, hb⟩; simp [ha, hb]
  have hwalk : ∀ x y : Fin m, x ∈ S → y ∉ S →
      (∃ i : Fin m, i ∈ S ∧ cycNext hm0 i ∉ S) ∧ (∃ i : Fin m, i ∉ S ∧ cycNext hm0 i ∈ S) := by
    intro x y hx hy
    constructor
    · by_contra hno; push Not at hno
      have hall : ∀ d : Nat, (⟨(x.val + d) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ S := by
        intro d; induction d with
        | zero =>
          have : (⟨(x.val + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = x :=
            Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt x.isLt])
          rwa [this]
        | succ d ih =>
          have h1 := hno _ ih
          have heq : cycNext hm0 ⟨(x.val + d) % m, Nat.mod_lt _ hm0⟩ =
              ⟨(x.val + (d + 1)) % m, Nat.mod_lt _ hm0⟩ := by
            apply Fin.ext; dsimp [cycNext]; rw [Nat.mod_add_mod, Nat.add_assoc]
          rwa [heq] at h1
      have h1 := hall ((y.val + m - x.val) % m)
      have heq : (⟨(x.val + (y.val + m - x.val) % m) % m, Nat.mod_lt _ hm0⟩ : Fin m) = y :=
        Fin.ext (add_mod_sub_cancel y.val x.val y.isLt x.isLt)
      exact hy (heq ▸ h1)
    · by_contra hno; push Not at hno
      have hall : ∀ d : Nat, (⟨(y.val + d) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∉ S := by
        intro d; induction d with
        | zero =>
          have : (⟨(y.val + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = y :=
            Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt y.isLt])
          rwa [this]
        | succ d ih =>
          have h1 := hno _ ih
          have heq : cycNext hm0 ⟨(y.val + d) % m, Nat.mod_lt _ hm0⟩ =
              ⟨(y.val + (d + 1)) % m, Nat.mod_lt _ hm0⟩ := by
            apply Fin.ext; dsimp [cycNext]; rw [Nat.mod_add_mod, Nat.add_assoc]
          rwa [heq] at h1
      have h1 := hall ((x.val + m - y.val) % m)
      have heq : (⟨(y.val + (x.val + m - y.val) % m) % m, Nat.mod_lt _ hm0⟩ : Fin m) = x :=
        Fin.ext (add_mod_sub_cancel x.val y.val x.isLt y.isLt)
      exact h1 (heq.symm ▸ hx)
  rcases hSne with ⟨x, hx⟩
  have hex_out : ∃ y : Fin m, y ∉ S := by
    by_contra hno; push Not at hno
    exact hSnu (by ext z; simp [hno z])
  rcases hex_out with ⟨y, hy⟩
  rcases hwalk x y hx hy with ⟨⟨i1, hi1⟩, ⟨i2, hi2⟩⟩
  have hc1 : 1 ≤ A1.card := Finset.card_pos.mpr ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩⟩
  have hc2 : 1 ≤ A2.card := Finset.card_pos.mpr ⟨i2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hc
  omega

private lemma upper_bound_base_le_h {m k h : Nat} (hm : 0 < m) (hk : 0 < k)
    (h2h : (2 * k + 1) * (m + 1) ≤ 2 * h) (hbase : (k + 1) * m ≤ h) :
    ∃ P : Fin h → Finset (Fin (2 * m)),
      splitCutWorks m k h P ∧
      (∑ j : Fin h, (P j).card) = (2 * k + 1) * m + 2 * (((k + 1) * m - h) + (3 * ((k + 1) * m - h) - m)) ∧
      ∀ j, (P j).card ≤ 4 := by
  let r := 2 * k + 1
  have hqz : (k + 1) * m - h = 0 := by omega
  have hprice : (2 * k + 1) * m + 2 * (((k + 1) * m - h) + (3 * ((k + 1) * m - h) - m)) = r * m := by
    rw [hqz]; dsimp [r]; omega
  by_cases hm1 : m = 1
  · subst hm1
    have hrh : r ≤ h := by dsimp [r] at h2h ⊢; omega
    let L : List (Finset (Fin (2 * 1))) :=
      List.replicate r (spokeScan ⟨0, by omega⟩) ++ List.replicate (h - r) ∅
    refine list_to_works L ?_ ?_ ?_ ?_ ?_
    · simp [L]; omega
    · intro C hC
      rcases List.mem_append.mp hC with h1 | h2
      · rw [List.eq_of_mem_replicate h1]; exact (spokeScan_props _).1
      · rw [List.eq_of_mem_replicate h2]; simp
    · intro C hC
      rcases List.mem_append.mp hC with h1 | h2
      · rw [List.eq_of_mem_replicate h1, (spokeScan_props _).2.1]; omega
      · rw [List.eq_of_mem_replicate h2]; simp
    · rw [hprice]
      simp [L, (spokeScan_props _).2.1]
    · intro S hSne
      rcases hSne with ⟨i, hiS⟩
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
      subst hi0
      dsimp only [L]
      rw [List.countP_append, list_countP_replicate]
      have hcut0 : (S ∩ splitSet (spokeScan ⟨0, by omega⟩)).card % 2 = 1 :=
        (split_cut_spoke S ⟨0, by omega⟩).mpr hiS
      simp only [hcut0, decide_true, ↓reduceIte]
      dsimp [r]; omega
  · have hm2 : 2 ≤ m := by omega
    let s : Nat := max m (if (r * m - r) % 2 = 0 then r else r + 1)
    have hs_ge_m : m ≤ s := Nat.le_max_left _ _
    have hs_ge_r : r ≤ s := le_trans (by split_ifs <;> omega) (Nat.le_max_right _ _)
    have hs_le_rm : s ≤ r * m := by
      have h1 : r + 1 ≤ r * m := by
        have : r * 2 ≤ r * m := Nat.mul_le_mul_left r hm2
        dsimp [r] at this ⊢; omega
      have h2 : m ≤ r * m := by
        have : 1 * m ≤ r * m := Nat.mul_le_mul_right m (by dsimp [r]; omega)
        omega
      dsimp [s]; split_ifs <;> omega
    have hrm_sub_even : (r * m - s) % 2 = 0 := by
      dsimp [s]
      by_cases hmr : m ≤ (if (r * m - r) % 2 = 0 then r else r + 1)
      · rw [Nat.max_eq_right hmr]
        split_ifs with hev
        · exact hev
        · have : r + 1 ≤ r * m := by
            have : r * 2 ≤ r * m := Nat.mul_le_mul_left r hm2
            dsimp [r] at this ⊢; omega
          omega
      · rw [Nat.max_eq_left (by omega)]
        have hrm_eq : r * m = 2 * (k * m) + m := by dsimp [r]; ring
        have hsub_eq : r * m - m = 2 * (k * m) := by omega
        rw [hsub_eq]; omega
    let E2 : Nat := (r * m - s) / 2
    have h2E2 : 2 * E2 + s = r * m := by dsimp [E2]; omega
    have hE2_le_km : E2 ≤ k * m := by
      have hrm_eq : r * m = 2 * (k * m) + m := by dsimp [r]; ring
      omega
    have hE2s_le_h : E2 + s ≤ h := by
      change r * (m + 1) ≤ 2 * h at h2h
      dsimp [s] at h2E2 ⊢
      by_cases hmr : m ≤ (if (r * m - r) % 2 = 0 then r else r + 1)
      · rw [Nat.max_eq_right hmr] at h2E2 ⊢
        split_ifs at h2E2 ⊢ with hev
        · have : r * (m + 1) = r * m + r := by ring
          omega
        · have h1 : r * (m + 1) = r * m + r := by ring
          have hr_odd : r % 2 = 1 := by dsimp [r]; omega
          have hodd : (r * (m + 1)) % 2 = 1 := by omega
          omega
      · rw [Nat.max_eq_left (by omega)] at h2E2 ⊢
        have : r * m = 2 * (k * m) + m := by dsimp [r]; ring
        have : (k + 1) * m = k * m + m := by ring
        omega
    let b : Fin m → Nat := fun i => E2 / m + (if i.val < E2 % m then 1 else 0)
    have hsum_b : ∑ i : Fin m, b i = E2 := by
      dsimp only [b]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hrem : (∑ i : Fin m, if i.val < E2 % m then 1 else 0) = E2 % m := by
        rw [← Finset.card_filter]
        have hlt : E2 % m < m := Nat.mod_lt _ hm
        have hbij : (Finset.univ.filter fun i : Fin m => i.val < E2 % m).card =
            (Finset.univ : Finset (Fin (E2 % m))).card := by
          refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i1 _ i2 _ heq; have hv := congrArg Fin.val heq; exact Fin.ext hv
          · intro j _; exact ⟨⟨j.val, by have := j.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      rw [hrem, Nat.div_add_mod]
    have hb_le_k : ∀ i : Fin m, b i ≤ k := by
      intro i
      dsimp only [b]
      by_cases heq : E2 = k * m
      · rw [heq, Nat.mul_div_left k hm, Nat.mul_mod_left]; simp
      · have hlt : E2 < k * m := by omega
        have hq : E2 / m < k := Nat.div_lt_of_lt_mul (mul_comm k m ▸ hlt)
        split_ifs <;> omega
    let a : Fin m → Nat := fun i => r - b (cycPrev hm i) - b i
    have ha_pos : ∀ i : Fin m, 1 ≤ a i := fun i => by
      have h1 := hb_le_k (cycPrev hm i); have h2 := hb_le_k i
      dsimp [a, r]; omega
    have hsum_a : ∑ i : Fin m, a i = s := by
      have hprev_bij : Function.Bijective (cycPrev hm) :=
        ⟨fun x y hxy => by have := congrArg (cycNext hm) hxy; rwa [cycNext_cycPrev, cycNext_cycPrev] at this,
         fun y => ⟨cycNext hm y, cycPrev_cycNext hm y⟩⟩
      have hsp : ∑ i : Fin m, b (cycPrev hm i) = E2 := by
        rw [← hsum_b]; exact Fintype.sum_bijective (cycPrev hm) hprev_bij _ _ fun _ => rfl
      have hadd : (∑ i : Fin m, a i) + (∑ i : Fin m, b (cycPrev hm i)) + (∑ i : Fin m, b i) = r * m := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        have heq : ∀ i : Fin m, a i + b (cycPrev hm i) + b i = r := fun i => by
          have h1 := hb_le_k (cycPrev hm i); have h2 := hb_le_k i; dsimp [a, r]; omega
        rw [Finset.sum_congr rfl fun i _ => heq i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_comm]
      rw [hsp, hsum_b] at hadd
      omega
    let L_spokes : List (Finset (Fin (2 * m))) :=
      ((List.finRange m).map fun i => List.replicate (a i) (spokeScan i)).flatten
    let L_rim : List (Finset (Fin (2 * m))) :=
      ((List.finRange m).map fun i => List.replicate (b i) (rim1Scan hm i)).flatten
    let L : List (Finset (Fin (2 * m))) := L_spokes ++ L_rim ++ List.replicate (h - (E2 + s)) ∅
    have hlen_sp : L_spokes.length = s := by
      dsimp [L_spokes]
      rw [List.length_flatten, List.map_map]
      simp only [Function.comp_def, List.length_replicate]
      rw [list_sum_map_finRange, hsum_a]
    have hlen_rm : L_rim.length = E2 := by
      dsimp [L_rim]
      rw [List.length_flatten, List.map_map]
      simp only [Function.comp_def, List.length_replicate]
      rw [list_sum_map_finRange, hsum_b]
    refine list_to_works L ?_ ?_ ?_ ?_ ?_
    · dsimp [L]; rw [List.length_append, List.length_append, hlen_sp, hlen_rm, List.length_replicate]; omega
    · intro C hC
      rcases List.mem_append.mp hC with h1 | h2
      · rcases List.mem_append.mp h1 with hsp | hrm
        · rcases List.mem_flatten.mp hsp with ⟨l, hl, hCl⟩
          rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
          rw [List.eq_of_mem_replicate hCl]; exact (spokeScan_props i).1
        · rcases List.mem_flatten.mp hrm with ⟨l, hl, hCl⟩
          rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
          rw [List.eq_of_mem_replicate hCl]; exact (rim1Scan_props hm2 i).1
      · rw [List.eq_of_mem_replicate h2]; simp
    · intro C hC
      rcases List.mem_append.mp hC with h1 | h2
      · rcases List.mem_append.mp h1 with hsp | hrm
        · rcases List.mem_flatten.mp hsp with ⟨l, hl, hCl⟩
          rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
          rw [List.eq_of_mem_replicate hCl, (spokeScan_props i).2.1]; omega
        · rcases List.mem_flatten.mp hrm with ⟨l, hl, hCl⟩
          rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
          rw [List.eq_of_mem_replicate hCl, (rim1Scan_props hm2 i).2.1]; omega
      · rw [List.eq_of_mem_replicate h2]; simp
    · rw [hprice]
      have hcost_sp : (L_spokes.map Finset.card).sum = s := by
        dsimp [L_spokes]
        rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
        have heq : ((List.finRange m).map (fun i => ((List.replicate (a i) (spokeScan i)).map Finset.card).sum)) =
            (List.finRange m).map a := by
          refine List.map_congr_left fun i _ => ?_
          rw [List.map_replicate, List.sum_replicate, (spokeScan_props i).2.1, smul_eq_mul, mul_one]
        change ((List.finRange m).map (fun i => ((List.replicate (a i) (spokeScan i)).map Finset.card).sum)).sum = s
        rw [heq, list_sum_map_finRange, hsum_a]
      have hcost_rm : (L_rim.map Finset.card).sum = 2 * E2 := by
        dsimp [L_rim]
        rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
        have heq : ((List.finRange m).map (fun i => ((List.replicate (b i) (rim1Scan hm i)).map Finset.card).sum)) =
            (List.finRange m).map (fun i => 2 * b i) := by
          refine List.map_congr_left fun i _ => ?_
          rw [List.map_replicate, List.sum_replicate, (rim1Scan_props hm2 i).2.1, smul_eq_mul, mul_comm]
        change ((List.finRange m).map (fun i => ((List.replicate (b i) (rim1Scan hm i)).map Finset.card).sum)).sum = 2 * E2
        rw [heq, list_sum_map_finRange, ← Finset.mul_sum, hsum_b]
      have hcost_emp : ((List.replicate (h - (E2 + s)) (∅ : Finset (Fin (2 * m)))).map Finset.card).sum = 0 := by
        rw [List.map_replicate, List.sum_replicate]; simp
      dsimp [L]
      rw [List.map_append, List.map_append, List.sum_append, List.sum_append, hcost_sp, hcost_rm, hcost_emp]
      omega
    · intro S hSne
      let p : Finset (Fin (2 * m)) → Bool := fun C => decide ((S ∩ splitSet C).card % 2 = 1)
      change 2 * k + 1 ≤ L.countP p
      have hcp_sp : L_spokes.countP p = ∑ i ∈ S, a i := by
        dsimp [L_spokes]
        rw [list_countP_flatten, List.map_map]
        have heq : (List.finRange m).map (fun i => (List.replicate (a i) (spokeScan i)).countP p) =
            (List.finRange m).map (fun i => if i ∈ S then a i else 0) := by
          refine List.map_congr_left fun i _ => ?_
          rw [list_countP_replicate]
          simp only [p, decide_eq_true_iff, split_cut_spoke]
        change ((List.finRange m).map (fun i => (List.replicate (a i) (spokeScan i)).countP p)).sum = _
        rw [heq, list_sum_map_finRange, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hcp_rm : L_rim.countP p = ∑ i : Fin m, if (i ∈ S) ≠ (cycNext hm i ∈ S) then b i else 0 := by
        dsimp [L_rim]
        rw [list_countP_flatten, List.map_map]
        have heq : (List.finRange m).map (fun i => (List.replicate (b i) (rim1Scan hm i)).countP p) =
            (List.finRange m).map (fun i => if (i ∈ S) ≠ (cycNext hm i ∈ S) then b i else 0) := by
          refine List.map_congr_left fun i _ => ?_
          rw [list_countP_replicate]
          simp only [p, decide_eq_true_iff, split_cut_rim1 hm2]
        change ((List.finRange m).map (fun i => (List.replicate (b i) (rim1Scan hm i)).countP p)).sum = _
        rw [heq, list_sum_map_finRange]
      have htot : L_spokes.countP p + L_rim.countP p ≤ L.countP p := by
        dsimp [L]; rw [List.countP_append, List.countP_append]; omega
      by_cases hSu : S = Finset.univ
      · rw [hSu, hsum_a] at hcp_sp; dsimp [r] at hs_ge_r; omega
      · by_cases hS1 : S.card = 1
        · rcases Finset.card_eq_one.mp hS1 with ⟨i0, hi0⟩
          rw [hi0, Finset.sum_singleton] at hcp_sp
          have hne_prev : cycPrev hm i0 ≠ i0 := by
            intro h; have := congrArg (cycNext hm) h; rw [cycNext_cycPrev] at this
            have hv := congrArg Fin.val this; dsimp [cycNext] at hv; have hi := i0.isLt
            by_cases hlast : i0.val + 1 = m
            · rw [hlast, Nat.mod_self] at hv; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
          have hne_next : cycNext hm i0 ≠ i0 := by
            intro h; have hv := congrArg Fin.val h; dsimp [cycNext] at hv; have hi := i0.isLt
            by_cases hlast : i0.val + 1 = m
            · rw [hlast, Nat.mod_self] at hv; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
          have hrm_ge : b (cycPrev hm i0) + b i0 ≤ L_rim.countP p := by
            rw [hcp_rm]
            have hsub : ({cycPrev hm i0, i0} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset
              (f := fun i : Fin m => if (i ∈ S) ≠ (cycNext hm i ∈ S) then b i else 0) hsub
            rw [Finset.sum_pair hne_prev] at hle
            have h1 : (cycPrev hm i0 ∈ S) ≠ (cycNext hm (cycPrev hm i0) ∈ S) := by
              rw [cycNext_cycPrev, hi0]; simp [hne_prev]
            have h2 : (i0 ∈ S) ≠ (cycNext hm i0 ∈ S) := by
              rw [hi0]; simp [hne_next]
            split_ifs at hle; exact hle
          have h1 := hb_le_k (cycPrev hm i0); have h2 := hb_le_k i0
          dsimp [a, r] at hcp_sp ⊢
          omega
        · have hSge2 : 2 ≤ S.card := by
            have := Finset.card_pos.mpr hSne; omega
          have htr := cycle_has_two_transitions hm2 S hSne hSu
          have hex_in : ∃ i0 : Fin m, i0 ∈ S ∧ cycPrev hm i0 ∉ S := by
            by_contra hno; push Not at hno
            have hinv : ∀ i : Fin m, i ∉ S → cycNext hm i ∉ S := fun i hi hnx => by
              have h1 := hno (cycNext hm i) hnx
              rw [cycPrev_cycNext] at h1
              exact hi h1
            have hex_out : ∃ y : Fin m, y ∉ S := by
              by_contra hno'; push Not at hno'; exact hSu (by ext z; simp [hno' z])
            rcases hex_out with ⟨y, hy⟩
            rcases hSne with ⟨x, hx⟩
            have hall : ∀ d : Nat, (⟨(y.val + d) % m, Nat.mod_lt _ hm⟩ : Fin m) ∉ S := by
              intro d; induction d with
              | zero =>
                have : (⟨(y.val + 0) % m, Nat.mod_lt _ hm⟩ : Fin m) = y :=
                  Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt y.isLt])
                rwa [this]
              | succ d ih =>
                have h1 := hinv _ ih
                have heq : cycNext hm ⟨(y.val + d) % m, Nat.mod_lt _ hm⟩ =
                    ⟨(y.val + (d + 1)) % m, Nat.mod_lt _ hm⟩ := by
                  apply Fin.ext; dsimp [cycNext]; rw [Nat.mod_add_mod, Nat.add_assoc]
                rwa [heq] at h1
            have h1 := hall ((x.val + m - y.val) % m)
            have heq : (⟨(y.val + (x.val + m - y.val) % m) % m, Nat.mod_lt _ hm⟩ : Fin m) = x :=
              Fin.ext (add_mod_sub_cancel x.val y.val x.isLt y.isLt)
            exact h1 (heq.symm ▸ hx)
          have hex_out : ∃ gR : Fin m, gR ∈ S ∧ cycNext hm gR ∉ S := by
            by_contra hno; push Not at hno
            have hex_y : ∃ y : Fin m, y ∉ S := by
              by_contra hno'; push Not at hno'; exact hSu (by ext z; simp [hno' z])
            rcases hex_y with ⟨y, hy⟩
            rcases hSne with ⟨x, hx⟩
            have hall : ∀ d : Nat, (⟨(x.val + d) % m, Nat.mod_lt _ hm⟩ : Fin m) ∈ S := by
              intro d; induction d with
              | zero =>
                have : (⟨(x.val + 0) % m, Nat.mod_lt _ hm⟩ : Fin m) = x :=
                  Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt x.isLt])
                rwa [this]
              | succ d ih =>
                have h1 := hno _ ih
                have heq : cycNext hm ⟨(x.val + d) % m, Nat.mod_lt _ hm⟩ =
                    ⟨(x.val + (d + 1)) % m, Nat.mod_lt _ hm⟩ := by
                  apply Fin.ext; dsimp [cycNext]; rw [Nat.mod_add_mod, Nat.add_assoc]
                rwa [heq] at h1
            have h1 := hall ((y.val + m - x.val) % m)
            have heq : (⟨(x.val + (y.val + m - x.val) % m) % m, Nat.mod_lt _ hm⟩ : Fin m) = y :=
              Fin.ext (add_mod_sub_cancel y.val x.val y.isLt x.isLt)
            exact hy (heq ▸ h1)
          rcases hex_in with ⟨i0, hi0S, hp0Not⟩
          rcases hex_out with ⟨gR, hgRS, hngRNot⟩
          have hne_g : cycPrev hm i0 ≠ gR := fun h => hp0Not (h ▸ hgRS)
          have hex_i1 : ∃ i1 ∈ S, i1 ≠ i0 := by
            have hpos : 0 < (S.erase i0).card := by rw [Finset.card_erase_of_mem hi0S]; omega
            rcases Finset.card_pos.mp hpos with ⟨i1, hi1⟩
            exact ⟨i1, (Finset.mem_erase.mp hi1).2, (Finset.mem_erase.mp hi1).1⟩
          rcases hex_i1 with ⟨i1, hi1S, hi1ne⟩
          have hsp_ge : a i0 + a i1 ≤ L_spokes.countP p := by
            rw [hcp_sp]
            have hsub : ({i0, i1} : Finset (Fin m)) ⊆ S := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have hle := Finset.sum_le_sum_of_subset (f := a) hsub
            rwa [Finset.sum_pair hi1ne.symm] at hle
          have hrm_ge : b (cycPrev hm i0) + b gR ≤ L_rim.countP p := by
            rw [hcp_rm]
            have hle := Finset.sum_le_sum_of_subset
              (f := fun i : Fin m => if (i ∈ S) ≠ (cycNext hm i ∈ S) then b i else 0)
              (Finset.subset_univ ({cycPrev hm i0, gR} : Finset (Fin m)))
            rw [Finset.sum_pair hne_g] at hle
            have h1 : (cycPrev hm i0 ∈ S) ≠ (cycNext hm (cycPrev hm i0) ∈ S) := by
              rw [cycNext_cycPrev]; simp [hp0Not, hi0S]
            have h2 : (gR ∈ S) ≠ (cycNext hm gR ∈ S) := by simp [hgRS, hngRNot]
            split_ifs at hle; exact hle
          have hb_diff : b i0 ≤ b gR + 1 := by dsimp [b]; split_ifs <;> omega
          have h1 := hb_le_k (cycPrev hm i0); have h2 := hb_le_k i0
          have h3 := ha_pos i1
          dsimp [a, r] at hsp_ge h3 ⊢
          omega

private def sectorIntScans {m : Nat} (hm : 0 < m) (off j : Nat) (hbd : off + 2 * j + 1 ≤ m) :
    List (Finset (Fin (2 * m))) :=
  if hj : j = 0 then
    [spokeScan ⟨off, by omega⟩]
  else
    [spokeScan ⟨off + 1, by omega⟩] ++
    ((List.finRange j).map fun t => rim1Scan hm ⟨off + 2 * t.val, by have := t.isLt; omega⟩) ++
    [rim1Scan hm ⟨off + 2 * j - 1, by omega⟩] ++
    ((List.finRange (2 * j - 1)).map fun r => rim2Scan hm ⟨off + r.val, by have := r.isLt; omega⟩)

private lemma sectorIntScans_basic {m : Nat} (hm : 5 ≤ m) (off j : Nat) (hbd : off + 2 * j + 1 ≤ m) :
    (sectorIntScans (by omega : 0 < m) off j hbd).length = 3 * j + 1 ∧
    ((sectorIntScans (by omega : 0 < m) off j hbd).map Finset.card).sum = (if j = 0 then 1 else 10 * j - 1) ∧
    (∀ C ∈ sectorIntScans (by omega : 0 < m) off j hbd, (C \ shiftG C).card ≤ 1 ∧ C.card ≤ 4) := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  by_cases hj0 : j = 0
  · subst hj0
    refine ⟨by simp [sectorIntScans], by simp [sectorIntScans, (spokeScan_props _).2.1], ?_⟩
    intro C hC
    simp [sectorIntScans] at hC
    subst hC
    exact ⟨(spokeScan_props _).1, by rw [(spokeScan_props _).2.1]; omega⟩
  · have hj1 : 1 ≤ j := by omega
    dsimp only [sectorIntScans]
    simp only [hj0, ↓reduceDIte, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, List.length_map, List.length_finRange]; omega
    · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.map_map]
      have h1 : (spokeScan ⟨off + 1, by omega⟩ : Finset (Fin (2 * m))).card = 1 := (spokeScan_props _).2.1
      have h2 : (((List.finRange j).map (Finset.card ∘ fun t : Fin j =>
          rim1Scan hm0 ⟨off + 2 * t.val, by have := t.isLt; omega⟩)).sum) = 2 * j := by
        have heq : (List.finRange j).map (Finset.card ∘ fun t : Fin j =>
            rim1Scan hm0 ⟨off + 2 * t.val, by have := t.isLt; omega⟩) =
            (List.finRange j).map fun _ => 2 :=
          List.map_congr_left fun t _ => (rim1Scan_props hm2 _).2.1
        rw [heq, list_sum_map_finRange, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_comm]
      have h3 : (rim1Scan hm0 ⟨off + 2 * j - 1, by omega⟩).card = 2 := (rim1Scan_props hm2 _).2.1
      have h4 : (((List.finRange (2 * j - 1)).map (Finset.card ∘ fun r : Fin (2 * j - 1) =>
          rim2Scan hm0 ⟨off + r.val, by have := r.isLt; omega⟩)).sum) = 4 * (2 * j - 1) := by
        have heq : (List.finRange (2 * j - 1)).map (Finset.card ∘ fun r : Fin (2 * j - 1) =>
            rim2Scan hm0 ⟨off + r.val, by have := r.isLt; omega⟩) =
            (List.finRange (2 * j - 1)).map fun _ => 4 :=
          List.map_congr_left fun r _ => (rim2Scan_props hm3 _).2.1
        rw [heq, list_sum_map_finRange, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_comm]
      rw [h1, h2, h3, h4]
      omega
    · intro C hC
      simp only [List.mem_append, List.mem_singleton, List.mem_map] at hC
      rcases hC with ((rfl | ⟨t, _, rfl⟩) | rfl) | ⟨r, _, rfl⟩
      · exact ⟨(spokeScan_props _).1, by rw [(spokeScan_props _).2.1]; omega⟩
      · exact ⟨(rim1Scan_props hm2 _).1, by rw [(rim1Scan_props hm2 _).2.1]; omega⟩
      · exact ⟨(rim1Scan_props hm2 _).1, by rw [(rim1Scan_props hm2 _).2.1]; omega⟩
      · exact ⟨(rim2Scan_props hm3 _).1, le_of_eq (rim2Scan_props hm3 _).2.1⟩

private lemma sectorIntScans_cut {m : Nat} (hm : 5 ≤ m) (off j : Nat) (hbd : off + 2 * j + 1 ≤ m)
    (S : Finset (Fin m)) :
    (((⟨off, by omega⟩ : Fin m) ∈ S ∧ (⟨off + 2 * j, by omega⟩ : Fin m) ∈ S) →
      1 ≤ (sectorIntScans (by omega : 0 < m) off j hbd).countP (fun C => decide ((S ∩ splitSet C).card % 2 = 1))) ∧
    ((((⟨off, by omega⟩ : Fin m) ∈ S) ≠ ((⟨off + 2 * j, by omega⟩ : Fin m) ∈ S)) →
      2 ≤ (sectorIntScans (by omega : 0 < m) off j hbd).countP (fun C => decide ((S ∩ splitSet C).card % 2 = 1))) ∧
    (((⟨off, by omega⟩ : Fin m) ∉ S ∧ (⟨off + 2 * j, by omega⟩ : Fin m) ∉ S ∧
        (S ∩ Finset.univ.filter (fun x : Fin m => off ≤ x.val ∧ x.val ≤ off + 2 * j)).Nonempty) →
      3 ≤ (sectorIntScans (by omega : 0 < m) off j hbd).countP (fun C => decide ((S ∩ splitSet C).card % 2 = 1))) := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  let p : Finset (Fin (2 * m)) → Bool := fun C => decide ((S ∩ splitSet C).card % 2 = 1)
  let v0 : Fin m := ⟨off, by omega⟩
  let vend : Fin m := ⟨off + 2 * j, by omega⟩
  let Vsec : Finset (Fin m) := Finset.univ.filter fun x => off ≤ x.val ∧ x.val ≤ off + 2 * j
  change ((v0 ∈ S ∧ vend ∈ S) → 1 ≤ (sectorIntScans hm0 off j hbd).countP p) ∧
    (((v0 ∈ S) ≠ (vend ∈ S)) → 2 ≤ (sectorIntScans hm0 off j hbd).countP p) ∧
    ((v0 ∉ S ∧ vend ∉ S ∧ (S ∩ Vsec).Nonempty) → 3 ≤ (sectorIntScans hm0 off j hbd).countP p)
  by_cases hj0 : j = 0
  · subst hj0
    have hveq : vend = v0 := Fin.ext (by simp [v0, vend])
    dsimp only [sectorIntScans]; simp only [↓reduceDIte]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hv0, _⟩
      rw [List.countP_cons, List.countP_nil]
      have hp : p (spokeScan v0) = true := by dsimp [p]; rw [decide_eq_true_iff, split_cut_spoke]; exact hv0
      change 1 ≤ 0 + if p (spokeScan v0) = true then 1 else 0
      simp [hp]
    · intro hne; rw [hveq] at hne; exact False.elim (hne rfl)
    · rintro ⟨hnot0, _, x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxS, hxV⟩
      have hxv := (Finset.mem_filter.mp hxV).2
      have hxe : x = v0 := Fin.ext (by dsimp [v0]; omega)
      exact False.elim (hnot0 (hxe ▸ hxS))
  · have hj1 : 1 ≤ j := by omega
    have hcnt : (sectorIntScans hm0 off j hbd).countP p =
        (if (⟨off + 1, by omega⟩ : Fin m) ∈ S then 1 else 0) +
        (Finset.univ.filter fun t : Fin j =>
          ((⟨off + 2 * t.val, by have := t.isLt; omega⟩ : Fin m) ∈ S) ≠
          ((⟨off + 2 * t.val + 1, by have := t.isLt; omega⟩ : Fin m) ∈ S)).card +
        (if ((⟨off + 2 * j - 1, by omega⟩ : Fin m) ∈ S) ≠ (vend ∈ S) then 1 else 0) +
        (Finset.univ.filter fun r : Fin (2 * j - 1) =>
          ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
          ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S)).card := by
      dsimp only [sectorIntScans]
      simp only [hj0, ↓reduceDIte, List.countP_append, List.countP_cons, List.countP_nil,
        List.countP_map, zero_add]
      have h1 : (if p (spokeScan ⟨off + 1, by omega⟩) = true then 1 else 0) =
          if (⟨off + 1, by omega⟩ : Fin m) ∈ S then 1 else 0 := by
        dsimp [p]; simp [split_cut_spoke]
      have h2 : (List.finRange j).countP (p ∘ fun t : Fin j =>
            rim1Scan hm0 ⟨off + 2 * t.val, by have := t.isLt; omega⟩) =
          (Finset.univ.filter fun t : Fin j =>
            ((⟨off + 2 * t.val, by have := t.isLt; omega⟩ : Fin m) ∈ S) ≠
            ((⟨off + 2 * t.val + 1, by have := t.isLt; omega⟩ : Fin m) ∈ S)).card := by
        rw [list_countP_finRange]
        congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, p]
        rw [decide_eq_true_iff, split_cut_rim1 hm2]
        have hnx : cycNext hm0 ⟨off + 2 * t.val, by have := t.isLt; omega⟩ =
            ⟨off + 2 * t.val + 1, by have := t.isLt; omega⟩ :=
          Fin.ext (by dsimp [cycNext]; rw [Nat.mod_eq_of_lt (by have := t.isLt; omega)])
        rw [hnx]
      have h3 : (if p (rim1Scan hm0 ⟨off + 2 * j - 1, by omega⟩) = true then 1 else 0) =
          if ((⟨off + 2 * j - 1, by omega⟩ : Fin m) ∈ S) ≠ (vend ∈ S) then 1 else 0 := by
        dsimp [p]
        have hnx : cycNext hm0 ⟨off + 2 * j - 1, by omega⟩ = vend :=
          Fin.ext (by dsimp [cycNext, vend]; have : off + 2 * j - 1 + 1 = off + 2 * j := by omega
                      rw [this, Nat.mod_eq_of_lt (by omega)])
        simp [split_cut_rim1 hm2, hnx]
      have h4 : (List.finRange (2 * j - 1)).countP (p ∘ fun r : Fin (2 * j - 1) =>
            rim2Scan hm0 ⟨off + r.val, by have := r.isLt; omega⟩) =
          (Finset.univ.filter fun r : Fin (2 * j - 1) =>
            ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
            ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S)).card := by
        rw [list_countP_finRange]
        congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, p]
        rw [decide_eq_true_iff, split_cut_rim2 hm3]
        have hnx : cycNext hm0 (cycNext hm0 ⟨off + r.val, by have := r.isLt; omega⟩) =
            ⟨off + r.val + 2, by have := r.isLt; omega⟩ := by
          apply Fin.ext; dsimp [cycNext]; rw [Nat.mod_add_mod, Nat.add_assoc,
            Nat.mod_eq_of_lt (by have := r.isLt; omega)]
        rw [hnx]
      rw [h2, h4]
      simp only [h1, h3]
    let cSpoke := if (⟨off + 1, by omega⟩ : Fin m) ∈ S then 1 else 0
    let cRung := (Finset.univ.filter fun t : Fin j =>
      ((⟨off + 2 * t.val, by have := t.isLt; omega⟩ : Fin m) ∈ S) ≠
      ((⟨off + 2 * t.val + 1, by have := t.isLt; omega⟩ : Fin m) ∈ S)).card
    let cCap := if ((⟨off + 2 * j - 1, by omega⟩ : Fin m) ∈ S) ≠ (vend ∈ S) then 1 else 0
    let cRail := (Finset.univ.filter fun r : Fin (2 * j - 1) =>
      ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
      ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S)).card
    have hcnt' : (sectorIntScans hm0 off j hbd).countP p = cSpoke + cRung + cCap + cRail := hcnt
    have hrail_even : ∀ (a b : Nat) (hab : a < b) (hbj : b ≤ j),
        ((⟨off + 2 * a, by omega⟩ : Fin m) ∈ S) ≠ ((⟨off + 2 * b, by omega⟩ : Fin m) ∈ S) →
        ∃ r : Fin (2 * j - 1), r.val % 2 = 0 ∧
          ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
          ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S) := by
      intro a b hab hbj hdiff
      by_contra hno; push Not at hno
      have hall : ∀ (d : Nat) (hle : a + d ≤ b),
          ((⟨off + 2 * (a + d), by omega⟩ : Fin m) ∈ S) = ((⟨off + 2 * a, by omega⟩ : Fin m) ∈ S) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle
          have h1 := ih (by omega)
          have hstep := hno ⟨2 * (a + d), by omega⟩ (by dsimp; omega)
          dsimp at hstep
          have he1 : (⟨off + 2 * (a + (d + 1)), by omega⟩ : Fin m) = ⟨off + 2 * (a + d) + 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [he1, ← hstep, h1]
      have h1 := hall (b - a) (by omega)
      have he : (⟨off + 2 * (a + (b - a)), by omega⟩ : Fin m) = ⟨off + 2 * b, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [he] at h1
      exact hdiff h1.symm
    have hrail_odd : ∀ (a b : Nat) (hab : a < b) (hbj : b < j),
        ((⟨off + 2 * a + 1, by omega⟩ : Fin m) ∈ S) ≠ ((⟨off + 2 * b + 1, by omega⟩ : Fin m) ∈ S) →
        ∃ r : Fin (2 * j - 1), r.val % 2 = 1 ∧
          ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
          ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S) := by
      intro a b hab hbj hdiff
      by_contra hno; push Not at hno
      have hall : ∀ (d : Nat) (hle : a + d ≤ b),
          ((⟨off + 2 * (a + d) + 1, by omega⟩ : Fin m) ∈ S) = ((⟨off + 2 * a + 1, by omega⟩ : Fin m) ∈ S) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle
          have h1 := ih (by omega)
          have hstep := hno ⟨2 * (a + d) + 1, by omega⟩ (by dsimp; omega)
          dsimp at hstep
          have he1 : (⟨off + 2 * (a + (d + 1)) + 1, by omega⟩ : Fin m) = ⟨off + (2 * (a + d) + 1) + 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have he2 : (⟨off + 2 * (a + d) + 1, by omega⟩ : Fin m) = ⟨off + (2 * (a + d) + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [he1, ← hstep, ← he2, h1]
      have h1 := hall (b - a) (by omega)
      have he : (⟨off + 2 * (a + (b - a)) + 1, by omega⟩ : Fin m) = ⟨off + 2 * b + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [he] at h1
      exact hdiff h1.symm
    have hpath2 : ((v0 ∈ S) ≠ (vend ∈ S)) → 1 ≤ cRung + cCap + (Finset.univ.filter fun r : Fin (2 * j - 1) =>
        r.val % 2 = 1 ∧
        ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
        ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S)).card := by
      intro hdiff
      by_cases h01 : (v0 ∈ S) ≠ ((⟨off + 1, by omega⟩ : Fin m) ∈ S)
      · have hpos : 1 ≤ cRung := Finset.card_pos.mpr ⟨⟨0, hj1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [v0] using h01⟩⟩
        omega
      · by_cases hcap : ((⟨off + 2 * j - 1, by omega⟩ : Fin m) ∈ S) ≠ (vend ∈ S)
        · have : cCap = 1 := by dsimp [cCap]; simp [hcap]
          omega
        · have h1last : ((⟨off + 1, by omega⟩ : Fin m) ∈ S) ≠ ((⟨off + 2 * j - 1, by omega⟩ : Fin m) ∈ S) := by
            push Not at h01 hcap; rw [← h01, hcap]; exact hdiff
          have hj2 : 2 ≤ j := by
            by_contra hlt
            have hj1' : j = 1 := by omega
            subst hj1'; exact h1last rfl
          have h1last' : ((⟨off + 2 * 0 + 1, by omega⟩ : Fin m) ∈ S) ≠
              ((⟨off + 2 * (j - 1) + 1, by omega⟩ : Fin m) ∈ S) := by
            have e1 : off + 2 * 0 + 1 = off + 1 := by omega
            have e2 : off + 2 * (j - 1) + 1 = off + 2 * j - 1 := by omega
            simpa [e1, e2] using h1last
          rcases hrail_odd 0 (j - 1) (by omega) (by omega) h1last' with ⟨r, hr1, hr2⟩
          have hpos : 1 ≤ (Finset.univ.filter fun r : Fin (2 * j - 1) =>
              r.val % 2 = 1 ∧
              ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
              ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S)).card :=
            Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1, hr2⟩⟩
          omega
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hv0, hvend⟩
      rw [hcnt']
      by_cases hv1 : (⟨off + 1, by omega⟩ : Fin m) ∈ S
      · have : cSpoke = 1 := by dsimp [cSpoke]; simp [hv1]
        omega
      · have h01 : (v0 ∈ S) ≠ ((⟨off + 1, by omega⟩ : Fin m) ∈ S) := by simp [hv0, hv1]
        have hpos : 1 ≤ cRung := Finset.card_pos.mpr ⟨⟨0, hj1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [v0] using h01⟩⟩
        omega
    · intro hdiff
      rw [hcnt']
      have hv0_eq : v0 = ⟨off + 2 * 0, by omega⟩ := Fin.ext (by simp [v0])
      have hvend_eq : vend = ⟨off + 2 * j, by omega⟩ := rfl
      rw [hv0_eq, hvend_eq] at hdiff
      rcases hrail_even 0 j hj1 le_rfl hdiff with ⟨r0, hr0_even, hr0_diff⟩
      rw [← hv0_eq, ← hvend_eq] at hdiff
      have hp2 := hpath2 hdiff
      let R_odd := Finset.univ.filter fun r : Fin (2 * j - 1) =>
        r.val % 2 = 1 ∧
        ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
        ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S)
      have hsub : insert r0 R_odd ⊆ Finset.univ.filter fun r : Fin (2 * j - 1) =>
          ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
          ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S) := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hrO
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0_diff⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hrO).2.2⟩
      have hnot_in : r0 ∉ R_odd := fun h => by
        have := (Finset.mem_filter.mp h).2.1; omega
      have hrail_ge : R_odd.card + 1 ≤ cRail := by
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot_in] at hc
        exact hc
      change 1 ≤ cRung + cCap + R_odd.card at hp2
      omega
    · rintro ⟨hnot0, hnotend, hneS⟩
      rw [hcnt']
      let K := S ∩ Vsec
      let xmin : Fin m := K.min' hneS
      let xmax : Fin m := K.max' hneS
      have hxmin_mem : xmin ∈ K := Finset.min'_mem K hneS
      have hxmax_mem : xmax ∈ K := Finset.max'_mem K hneS
      have hxmin_S : xmin ∈ S := (Finset.mem_inter.mp hxmin_mem).1
      have hxmax_S : xmax ∈ S := (Finset.mem_inter.mp hxmax_mem).1
      have hxmin_V := (Finset.mem_filter.mp (Finset.mem_inter.mp hxmin_mem).2).2
      have hxmax_V := (Finset.mem_filter.mp (Finset.mem_inter.mp hxmax_mem).2).2
      have hxmin_gt : off < xmin.val := by
        by_contra hle; have heq : xmin = v0 := Fin.ext (by dsimp [v0]; omega)
        exact hnot0 (heq ▸ hxmin_S)
      have hxmax_lt : xmax.val < off + 2 * j := by
        by_contra hge; have heq : xmax = vend := Fin.ext (by dsimp [vend]; omega)
        exact hnotend (heq ▸ hxmax_S)
      have hmin_le_max : xmin.val ≤ xmax.val := Finset.min'_le K xmax hxmax_mem
      have hlt_min_out : ∀ z : Fin m, off ≤ z.val → z.val < xmin.val → z ∉ S := fun z hz1 hz2 hzS => by
        have hzK : z ∈ K := Finset.mem_inter.mpr ⟨hzS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1, by omega⟩⟩
        have := Finset.min'_le K z hzK; omega
      have hgt_max_out : ∀ z : Fin m, xmax.val < z.val → z.val ≤ off + 2 * j → z ∉ S := fun z hz1 hz2 hzS => by
        have hzK : z ∈ K := Finset.mem_inter.mpr ⟨hzS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hz2⟩⟩
        have := Finset.le_max' K z hzK; omega
      have hrung_mem : ∀ t : Nat, (ht : t < j) →
          ((⟨off + 2 * t, by omega⟩ : Fin m) ∈ S) ≠ ((⟨off + 2 * t + 1, by omega⟩ : Fin m) ∈ S) →
          1 ≤ cRung := fun t ht hd =>
        Finset.card_pos.mpr ⟨⟨t, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
      have hrail_mem : ∀ r : Nat, (hr : r < 2 * j - 1) →
          ((⟨off + r, by omega⟩ : Fin m) ∈ S) ≠ ((⟨off + r + 2, by omega⟩ : Fin m) ∈ S) →
          (⟨r, hr⟩ : Fin (2 * j - 1)) ∈ Finset.univ.filter fun r : Fin (2 * j - 1) =>
            ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
            ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S) := fun r hr hd =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
      let a := xmin.val - off
      let b := xmax.val - off
      have hab : 1 ≤ a ∧ a ≤ b ∧ b ≤ 2 * j - 1 := by omega
      have hxmin_eq : xmin = ⟨off + a, by omega⟩ := Fin.ext (by dsimp [a]; omega)
      have hxmax_eq : xmax = ⟨off + b, by omega⟩ := Fin.ext (by dsimp [b]; omega)
      have ha_in : (⟨off + a, by omega⟩ : Fin m) ∈ S := hxmin_eq ▸ hxmin_S
      have hb_in : (⟨off + b, by omega⟩ : Fin m) ∈ S := hxmax_eq ▸ hxmax_S
      have hlt_a_out : ∀ (d : Nat) (hd : d < a), (⟨off + d, by omega⟩ : Fin m) ∉ S := fun d hd =>
        hlt_min_out ⟨off + d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hgt_b_out : ∀ (d : Nat) (hd1 : b < d) (hd2 : d ≤ 2 * j), (⟨off + d, by omega⟩ : Fin m) ∉ S := fun d hd1 hd2 =>
        hgt_max_out ⟨off + d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      by_cases ha1 : a = 1
      · have hsp1 : cSpoke = 1 := by
          dsimp [cSpoke]
          have h1in : (⟨off + 1, by omega⟩ : Fin m) ∈ S := by
            have he : (⟨off + 1, by omega⟩ : Fin m) = ⟨off + a, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [he]; exact ha_in
          simp [h1in]
        have hr1 : 1 ≤ cRung := hrung_mem 0 hj1 (by
          have h0o : (⟨off + 2 * 0, by omega⟩ : Fin m) ∉ S := hlt_a_out 0 (by omega)
          have h1i : (⟨off + 2 * 0 + 1, by omega⟩ : Fin m) ∈ S := by
            have : off + 2 * 0 + 1 = off + a := by omega
            simpa [this] using ha_in
          intro heq; exact h0o (heq.mpr h1i))
        by_cases hblast : b = 2 * j - 1
        · have hcap1 : cCap = 1 := by
            dsimp [cCap]
            have hbi : (⟨off + 2 * j - 1, by omega⟩ : Fin m) ∈ S := by
              have : off + 2 * j - 1 = off + b := by omega
              simpa [this] using hb_in
            simp [hbi, hnotend]
          omega
        · have hrail1 : 1 ≤ cRail := Finset.card_pos.mpr ⟨⟨b, by omega⟩,
            hrail_mem b (by omega) (by
              have ho := hgt_b_out (b + 2) (by omega) (by omega)
              have he : (⟨off + b + 2, by omega⟩ : Fin m) = ⟨off + (b + 2), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [he]; simp [hb_in, ho])⟩
          omega
      · by_cases ha_odd : a % 2 = 1
        · let t0 := a / 2
          have ht0 : 1 ≤ t0 ∧ t0 < j ∧ a = 2 * t0 + 1 := by omega
          have hr1 : 1 ≤ cRung := hrung_mem t0 ht0.2.1 (by
            have h0o : (⟨off + 2 * t0, by omega⟩ : Fin m) ∉ S := hlt_a_out (2 * t0) (by omega)
            have h1i : (⟨off + 2 * t0 + 1, by omega⟩ : Fin m) ∈ S := by
              have : off + 2 * t0 + 1 = off + a := by omega
              simpa [this] using ha_in
            simp [h0o, h1i])
          have hrl : (⟨a - 2, by omega⟩ : Fin (2 * j - 1)) ∈ Finset.univ.filter fun r : Fin (2 * j - 1) =>
              ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
              ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S) :=
            hrail_mem (a - 2) (by omega) (by
              have ho := hlt_a_out (a - 2) (by omega)
              have hi : (⟨off + (a - 2) + 2, by omega⟩ : Fin m) ∈ S := by
                have : off + (a - 2) + 2 = off + a := by omega
                simpa [this] using ha_in
              simp [ho, hi])
          by_cases hblast : b = 2 * j - 1
          · have hcap1 : cCap = 1 := by
              dsimp [cCap]
              have hbi : (⟨off + 2 * j - 1, by omega⟩ : Fin m) ∈ S := by
                have : off + 2 * j - 1 = off + b := by omega
                simpa [this] using hb_in
              simp [hbi, hnotend]
            have hrail1 : 1 ≤ cRail := Finset.card_pos.mpr ⟨_, hrl⟩
            omega
          · have hrr : (⟨b, by omega⟩ : Fin (2 * j - 1)) ∈ Finset.univ.filter fun r : Fin (2 * j - 1) =>
                ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
                ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S) :=
              hrail_mem b (by omega) (by
                have ho := hgt_b_out (b + 2) (by omega) (by omega)
                have he : (⟨off + b + 2, by omega⟩ : Fin m) = ⟨off + (b + 2), by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [he]; simp [hb_in, ho])
            have hne : (⟨a - 2, by omega⟩ : Fin (2 * j - 1)) ≠ ⟨b, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hsub : ({⟨a - 2, by omega⟩, ⟨b, by omega⟩} : Finset (Fin (2 * j - 1))) ⊆
                Finset.univ.filter fun r : Fin (2 * j - 1) =>
                  ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
                  ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S) := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have hrail2 : 2 ≤ cRail := by
              have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
            omega
        · let t0 := a / 2
          have ht0 : 1 ≤ t0 ∧ t0 < j ∧ a = 2 * t0 := by omega
          have hrl : (⟨a - 2, by omega⟩ : Fin (2 * j - 1)) ∈ Finset.univ.filter fun r : Fin (2 * j - 1) =>
              ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
              ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S) :=
            hrail_mem (a - 2) (by omega) (by
              have ho := hlt_a_out (a - 2) (by omega)
              have hi : (⟨off + (a - 2) + 2, by omega⟩ : Fin m) ∈ S := by
                have : off + (a - 2) + 2 = off + a := by omega
                simpa [this] using ha_in
              simp [ho, hi])
          by_cases ha1in : (⟨off + a + 1, by omega⟩ : Fin m) ∈ S
          · have hrl2 : (⟨a - 1, by omega⟩ : Fin (2 * j - 1)) ∈ Finset.univ.filter fun r : Fin (2 * j - 1) =>
                ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
                ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S) :=
              hrail_mem (a - 1) (by omega) (by
                have ho := hlt_a_out (a - 1) (by omega)
                have hi : (⟨off + (a - 1) + 2, by omega⟩ : Fin m) ∈ S := by
                  have : off + (a - 1) + 2 = off + a + 1 := by omega
                  simpa [this] using ha1in
                simp [ho, hi])
            have hne12 : (⟨a - 2, by omega⟩ : Fin (2 * j - 1)) ≠ ⟨a - 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            by_cases hblast : b = 2 * j - 1
            · have hcap1 : cCap = 1 := by
                dsimp [cCap]
                have hbi : (⟨off + 2 * j - 1, by omega⟩ : Fin m) ∈ S := by
                  have : off + 2 * j - 1 = off + b := by omega
                  simpa [this] using hb_in
                simp [hbi, hnotend]
              have hsub : ({⟨a - 2, by omega⟩, ⟨a - 1, by omega⟩} : Finset (Fin (2 * j - 1))) ⊆
                  Finset.univ.filter fun r : Fin (2 * j - 1) =>
                    ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
                    ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S) := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
              have hrail2 : 2 ≤ cRail := by
                have := Finset.card_le_card hsub; rwa [Finset.card_pair hne12] at this
              omega
            · have hrr : (⟨b, by omega⟩ : Fin (2 * j - 1)) ∈ Finset.univ.filter fun r : Fin (2 * j - 1) =>
                  ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
                  ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S) :=
                hrail_mem b (by omega) (by
                  have ho := hgt_b_out (b + 2) (by omega) (by omega)
                  have he : (⟨off + b + 2, by omega⟩ : Fin m) = ⟨off + (b + 2), by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [he]; simp [hb_in, ho])
              have hne13 : (⟨a - 2, by omega⟩ : Fin (2 * j - 1)) ≠ ⟨b, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hne23 : (⟨a - 1, by omega⟩ : Fin (2 * j - 1)) ≠ ⟨b, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hsub : ({⟨a - 2, by omega⟩, ⟨a - 1, by omega⟩, ⟨b, by omega⟩} : Finset (Fin (2 * j - 1))) ⊆
                  Finset.univ.filter fun r : Fin (2 * j - 1) =>
                    ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
                    ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S) := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl <;> assumption
              have hc3 : ({⟨a - 2, by omega⟩, ⟨a - 1, by omega⟩, ⟨b, by omega⟩} : Finset (Fin (2 * j - 1))).card = 3 := by
                simp [hne12, hne13, hne23]
              have hrail3 : 3 ≤ cRail := by
                have := Finset.card_le_card hsub; rwa [hc3] at this
              omega
          · have hr1 : 1 ≤ cRung := hrung_mem t0 ht0.2.1 (by
              have h0i : (⟨off + 2 * t0, by omega⟩ : Fin m) ∈ S := by
                have : off + 2 * t0 = off + a := by omega
                simpa [this] using ha_in
              have h1o : (⟨off + 2 * t0 + 1, by omega⟩ : Fin m) ∉ S := by
                have : off + 2 * t0 + 1 = off + a + 1 := by omega
                simpa [this] using ha1in
              simp [h0i, h1o])
            by_cases hblast : b = 2 * j - 1
            · have hcap1 : cCap = 1 := by
                dsimp [cCap]
                have hbi : (⟨off + 2 * j - 1, by omega⟩ : Fin m) ∈ S := by
                  have : off + 2 * j - 1 = off + b := by omega
                  simpa [this] using hb_in
                simp [hbi, hnotend]
              have hrail1 : 1 ≤ cRail := Finset.card_pos.mpr ⟨_, hrl⟩
              omega
            · have hrr : (⟨b, by omega⟩ : Fin (2 * j - 1)) ∈ Finset.univ.filter fun r : Fin (2 * j - 1) =>
                  ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
                  ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S) :=
                hrail_mem b (by omega) (by
                  have ho := hgt_b_out (b + 2) (by omega) (by omega)
                  have he : (⟨off + b + 2, by omega⟩ : Fin m) = ⟨off + (b + 2), by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [he]; simp [hb_in, ho])
              have hne : (⟨a - 2, by omega⟩ : Fin (2 * j - 1)) ≠ ⟨b, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hsub : ({⟨a - 2, by omega⟩, ⟨b, by omega⟩} : Finset (Fin (2 * j - 1))) ⊆
                  Finset.univ.filter fun r : Fin (2 * j - 1) =>
                    ((⟨off + r.val, by have := r.isLt; omega⟩ : Fin m) ∈ S) ≠
                    ((⟨off + r.val + 2, by have := r.isLt; omega⟩ : Fin m) ∈ S) := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
              have hrail2 : 2 ≤ cRail := by
                have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
              omega

private lemma upper_bound_h_lt_base {m k h : Nat} (hm : 0 < m) (hk : 0 < k)
    (h2h : (2 * k + 1) * (m + 1) ≤ 2 * h) (hlt : h < (k + 1) * m) :
    ∃ P : Fin h → Finset (Fin (2 * m)),
      splitCutWorks m k h P ∧
      (∑ j : Fin h, (P j).card) = (2 * k + 1) * m + 2 * (((k + 1) * m - h) + (3 * ((k + 1) * m - h) - m)) ∧
      ∀ j, (P j).card ≤ 4 := by
  let r := 2 * k + 1
  let base := (k + 1) * m
  let q := base - h
  have hq_pos : 0 < q := by dsimp [q, base]; omega
  have h2base : 2 * base = r * m + m := by dsimp [base, r]; ring
  have h2h_eq : 2 * h = r * m + m - 2 * q := by dsimp [q]; omega
  have hr_le : r ≤ m - 2 * q := by
    change r * (m + 1) ≤ 2 * h at h2h
    have : r * (m + 1) = r * m + r := by ring
    omega
  let s := m - 2 * q
  have hs_ge_r : r ≤ s := hr_le
  have hs_ge3 : 3 ≤ s := by dsimp [r] at hs_ge_r; omega
  have hm_eq : m = s + 2 * q := by dsimp [s]; omega
  have hm5 : 5 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  let jVal : Fin s → Nat := fun a =>
    if q ≤ s then (if a.val < q then 1 else 0)
    else (if a.val = 0 then q - s + 1 else 1)
  let off : Fin s → Nat := fun a =>
    if q ≤ s then (if a.val ≤ q then 3 * a.val else 2 * q + a.val)
    else (if a.val = 0 then 0 else (2 * q - 2 * s + 3) + 3 * (a.val - 1))
  have hoff_bd : ∀ a : Fin s, off a + 2 * jVal a + 1 ≤ m := by
    intro a; have ha := a.isLt; dsimp only [off, jVal]; split_ifs <;> omega
  have hoff_next : ∀ a : Fin s,
      (off a + 2 * jVal a + 1) % m = off ⟨(a.val + 1) % s, Nat.mod_lt _ (by omega)⟩ := by
    intro a; have ha := a.isLt
    by_cases hlast : a.val + 1 = s
    · have he1 : off a + 2 * jVal a + 1 = m := by dsimp only [off, jVal]; split_ifs <;> omega
      have ha' : (⟨(a.val + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [hlast, Nat.mod_self])
      rw [he1, Nat.mod_self, ha']
      dsimp only [off]; split_ifs <;> omega
    · have hlt_a : a.val + 1 < s := by omega
      have he1 : off a + 2 * jVal a + 1 < m := by dsimp only [off, jVal]; split_ifs <;> omega
      have ha' : (⟨(a.val + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = ⟨a.val + 1, hlt_a⟩ :=
        Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt_a])
      rw [Nat.mod_eq_of_lt he1, ha']
      dsimp only [off, jVal]; split_ifs <;> omega
  have hsum_j : ∑ a : Fin s, jVal a = q := by
    dsimp only [jVal]
    by_cases hqs : q ≤ s
    · simp only [hqs, ↓reduceIte]
      rw [← Finset.card_filter]
      have hbij : (Finset.univ.filter fun a : Fin s => a.val < q).card = (Finset.univ : Finset (Fin q)).card := by
        refine Finset.card_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a1 _ a2 _ heq; have hv := congrArg Fin.val heq; exact Fin.ext hv
        · intro i _; exact ⟨⟨i.val, by have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    · simp only [hqs, ↓reduceIte]
      have h0 : (⟨0, by omega⟩ : Fin s) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [↓reduceIte]
      have hrest : ∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin s), (if a.val = 0 then q - s + 1 else 1) = s - 1 := by
        have h1 : ∀ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin s), (if a.val = 0 then q - s + 1 else 1) = 1 := by
          intro a ha
          have hne : a.val ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
          simp [hne]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem h0,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [hrest]; omega
  have hsum_cost_int : ∑ a : Fin s, (if jVal a = 0 then 1 else 10 * jVal a - 1) =
      s + 8 * q + 2 * (3 * q - m) := by
    by_cases hqs : q ≤ s
    · have heq : ∀ a : Fin s, (if jVal a = 0 then 1 else 10 * jVal a - 1) =
          1 + 8 * jVal a := fun a => by by_cases ha : a.val < q <;> simp [jVal, hqs, ha]
      rw [Finset.sum_congr rfl fun a _ => heq a, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← Finset.mul_sum, hsum_j]
      omega
    · have heq : ∀ a : Fin s, (if jVal a = 0 then 1 else 10 * jVal a - 1) =
          10 * jVal a - 1 := fun a => by by_cases ha : a.val = 0 <;> simp [jVal, hqs, ha]
      rw [Finset.sum_congr rfl fun a _ => heq a]
      have hadd : (∑ a : Fin s, (10 * jVal a - 1)) + s = 10 * q := by
        have h1 : (∑ a : Fin s, (10 * jVal a - 1)) + ∑ _a : Fin s, 1 = ∑ a : Fin s, 10 * jVal a := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => by
            have : 1 ≤ jVal a := by dsimp only [jVal]; simp only [hqs, ↓reduceIte]; split_ifs <;> omega
            omega
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          ← Finset.mul_sum, hsum_j] at h1
        exact h1
      omega
  let L_tours : List (Finset (Fin (2 * m))) :=
    (List.replicate (k - 1) ((List.finRange m).map (rim1Scan hm))).flatten
  let L_exits : List (Finset (Fin (2 * m))) :=
    (List.finRange s).map fun a => rim1Scan hm ⟨off a + 2 * jVal a, by have := hoff_bd a; omega⟩
  let L_ints : List (Finset (Fin (2 * m))) :=
    ((List.finRange s).map fun a => sectorIntScans hm (off a) (jVal a) (hoff_bd a)).flatten
  let L : List (Finset (Fin (2 * m))) := L_tours ++ L_exits ++ L_ints
  have hlen_t : L_tours.length = (k - 1) * m := by
    dsimp [L_tours]; rw [List.length_flatten, List.map_replicate, List.sum_replicate,
      List.length_map, List.length_finRange, smul_eq_mul]
  have hlen_e : L_exits.length = s := by dsimp [L_exits]; simp
  have hlen_i : L_ints.length = 3 * q + s := by
    dsimp [L_ints]
    rw [List.length_flatten, List.map_map]
    have heq : (List.finRange s).map (List.length ∘ fun a => sectorIntScans hm (off a) (jVal a) (hoff_bd a)) =
        (List.finRange s).map fun a => 3 * jVal a + 1 :=
      List.map_congr_left fun a _ => (sectorIntScans_basic hm5 (off a) (jVal a) (hoff_bd a)).1
    rw [heq, list_sum_map_finRange, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_j,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  refine list_to_works L ?_ ?_ ?_ ?_ ?_
  · dsimp [L]; rw [List.length_append, List.length_append, hlen_t, hlen_e, hlen_i]
    have h1 : (k - 1) * m + 2 * m = (k + 1) * m := by
      have : (k - 1) + 2 = k + 1 := by omega
      calc (k - 1) * m + 2 * m = ((k - 1) + 2) * m := by ring
        _ = (k + 1) * m := by rw [this]
    dsimp [q, base] at hm_eq ⊢
    omega
  · intro C hC
    rcases List.mem_append.mp hC with h1 | h3
    · rcases List.mem_append.mp h1 with ht | he
      · rcases List.mem_flatten.mp ht with ⟨l, hl, hCl⟩
        rw [List.eq_of_mem_replicate hl] at hCl
        rcases List.mem_map.mp hCl with ⟨i, _, rfl⟩
        exact (rim1Scan_props hm2 i).1
      · rcases List.mem_map.mp he with ⟨a, _, rfl⟩
        exact (rim1Scan_props hm2 _).1
    · rcases List.mem_flatten.mp h3 with ⟨l, hl, hCl⟩
      rcases List.mem_map.mp hl with ⟨a, _, rfl⟩
      exact ((sectorIntScans_basic hm5 (off a) (jVal a) (hoff_bd a)).2.2 C hCl).1
  · intro C hC
    rcases List.mem_append.mp hC with h1 | h3
    · rcases List.mem_append.mp h1 with ht | he
      · rcases List.mem_flatten.mp ht with ⟨l, hl, hCl⟩
        rw [List.eq_of_mem_replicate hl] at hCl
        rcases List.mem_map.mp hCl with ⟨i, _, rfl⟩
        rw [(rim1Scan_props hm2 i).2.1]; omega
      · rcases List.mem_map.mp he with ⟨a, _, rfl⟩
        rw [(rim1Scan_props hm2 _).2.1]; omega
    · rcases List.mem_flatten.mp h3 with ⟨l, hl, hCl⟩
      rcases List.mem_map.mp hl with ⟨a, _, rfl⟩
      exact ((sectorIntScans_basic hm5 (off a) (jVal a) (hoff_bd a)).2.2 C hCl).2
  · have hct : (L_tours.map Finset.card).sum = 2 * (k - 1) * m := by
      dsimp [L_tours]
      rw [List.map_flatten, List.sum_flatten, List.map_replicate, List.map_replicate,
        List.sum_replicate, smul_eq_mul, List.map_map]
      have heq : (List.finRange m).map (Finset.card ∘ rim1Scan hm) = (List.finRange m).map fun _ => 2 :=
        List.map_congr_left fun i _ => (rim1Scan_props hm2 i).2.1
      rw [heq, list_sum_map_finRange, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hce : (L_exits.map Finset.card).sum = 2 * s := by
      dsimp [L_exits]; rw [List.map_map]
      have heq : (List.finRange s).map (Finset.card ∘ fun a : Fin s =>
          rim1Scan hm ⟨off a + 2 * jVal a, by have := hoff_bd a; omega⟩) =
          (List.finRange s).map fun _ => 2 :=
        List.map_congr_left fun a _ => (rim1Scan_props hm2 _).2.1
      rw [heq, list_sum_map_finRange, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm]
    have hci : (L_ints.map Finset.card).sum = s + 8 * q + 2 * (3 * q - m) := by
      dsimp [L_ints]; rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
      simp only [Function.comp_def]
      have heq : (List.finRange s).map (fun a => ((sectorIntScans hm (off a) (jVal a) (hoff_bd a)).map Finset.card).sum) =
          (List.finRange s).map (fun a => if jVal a = 0 then 1 else 10 * jVal a - 1) :=
        List.map_congr_left fun a _ => (sectorIntScans_basic hm5 (off a) (jVal a) (hoff_bd a)).2.1
      rw [heq, list_sum_map_finRange, hsum_cost_int]
    dsimp [L]
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, hct, hce, hci]
    have hkm : 2 * (k - 1) * m + 3 * m = (2 * k + 1) * m := by
      have : 2 * (k - 1) + 3 = 2 * k + 1 := by omega
      calc 2 * (k - 1) * m + 3 * m = (2 * (k - 1) + 3) * m := by ring
        _ = (2 * k + 1) * m := by rw [this]
    dsimp [q, base] at hm_eq ⊢
    omega
  · intro S hSne
    let p : Finset (Fin (2 * m)) → Bool := fun C => decide ((S ∩ splitSet C).card % 2 = 1)
    change 2 * k + 1 ≤ L.countP p
    have hcp_L : L.countP p = L_tours.countP p + L_exits.countP p + L_ints.countP p := by
      dsimp [L]; rw [List.countP_append, List.countP_append]
    have hcp_ints : L_ints.countP p = ∑ a : Fin s, (sectorIntScans hm (off a) (jVal a) (hoff_bd a)).countP p := by
      dsimp [L_ints]; rw [list_countP_flatten, List.map_map]
      exact list_sum_map_finRange (fun a : Fin s => (sectorIntScans hm (off a) (jVal a) (hoff_bd a)).countP p)
    have hcp_exits : L_exits.countP p = (Finset.univ.filter fun a : Fin s =>
        ((⟨off a + 2 * jVal a, by have := hoff_bd a; omega⟩ : Fin m) ∈ S) ≠
        ((⟨off ⟨(a.val + 1) % s, Nat.mod_lt _ (by omega)⟩, by have := hoff_bd ⟨(a.val + 1) % s, Nat.mod_lt _ (by omega)⟩; omega⟩ : Fin m) ∈ S)).card := by
      dsimp [L_exits]; rw [List.countP_map, list_countP_finRange]
      congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, p]
      rw [decide_eq_true_iff, split_cut_rim1 hm2]
      have hnx : cycNext hm ⟨off a + 2 * jVal a, by have := hoff_bd a; omega⟩ =
          ⟨off ⟨(a.val + 1) % s, Nat.mod_lt _ (by omega)⟩, by have := hoff_bd ⟨(a.val + 1) % s, Nat.mod_lt _ (by omega)⟩; omega⟩ :=
        Fin.ext (hoff_next a)
      rw [hnx]
    by_cases hSu : S = Finset.univ
    · have heach : ∀ a : Fin s, 1 ≤ (sectorIntScans hm (off a) (jVal a) (hoff_bd a)).countP p := fun a =>
        (sectorIntScans_cut hm5 (off a) (jVal a) (hoff_bd a) S).1 ⟨by rw [hSu]; simp, by rw [hSu]; simp⟩
      have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => heach a
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
      rw [hcp_L, hcp_ints]
      dsimp [r] at hs_ge_r
      omega
    · have hcp_tours : 2 * (k - 1) ≤ L_tours.countP p := by
        dsimp [L_tours]
        rw [list_countP_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
          List.countP_map, list_countP_finRange]
        have h1 : (Finset.univ.filter fun i : Fin m => (p ∘ rim1Scan hm) i = true) =
            Finset.univ.filter fun i : Fin m => (i ∈ S) ≠ (cycNext hm i ∈ S) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, p]
          rw [decide_eq_true_iff, split_cut_rim1 hm2]
        rw [h1]
        have h2 := cycle_has_two_transitions hm2 S hSne hSu
        have h3 : (k - 1) * 2 ≤ (k - 1) * (Finset.univ.filter fun i : Fin m => (i ∈ S) ≠ (cycNext hm i ∈ S)).card :=
          Nat.mul_le_mul_left (k - 1) h2
        omega
      let v0 : Fin s → Fin m := fun a => ⟨off a, by have := hoff_bd a; omega⟩
      let vend : Fin s → Fin m := fun a => ⟨off a + 2 * jVal a, by have := hoff_bd a; omega⟩
      let Vsec : Fin s → Finset (Fin m) := fun a =>
        Finset.univ.filter fun x => off a ≤ x.val ∧ x.val ≤ off a + 2 * jVal a
      have hH0_ge3 : 3 ≤ L_exits.countP p + L_ints.countP p := by
        by_cases hFF : ∃ a : Fin s, v0 a ∉ S ∧ vend a ∉ S ∧ (S ∩ Vsec a).Nonempty
        · rcases hFF with ⟨a, ha⟩
          have h3 : 3 ≤ (sectorIntScans hm (off a) (jVal a) (hoff_bd a)).countP p :=
            (sectorIntScans_cut hm5 (off a) (jVal a) (hoff_bd a) S).2.2 ha
          have hle : (sectorIntScans hm (off a) (jVal a) (hoff_bd a)).countP p ≤ L_ints.countP p := by
            rw [hcp_ints]
            exact Finset.single_le_sum
              (f := fun x : Fin s => (sectorIntScans hm (off x) (jVal x) (hoff_bd x)).countP p)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          omega
        · by_cases hsp : ∃ a : Fin s, (v0 a ∈ S) ≠ (vend a ∈ S)
          · rcases hsp with ⟨a, ha⟩
            have h2a : 2 ≤ (sectorIntScans hm (off a) (jVal a) (hoff_bd a)).countP p :=
              (sectorIntScans_cut hm5 (off a) (jVal a) (hoff_bd a) S).2.1 ha
            by_cases hsp2 : ∃ b : Fin s, b ≠ a ∧ (v0 b ∈ S) ≠ (vend b ∈ S)
            · rcases hsp2 with ⟨b, hba, hb⟩
              have h2b : 2 ≤ (sectorIntScans hm (off b) (jVal b) (hoff_bd b)).countP p :=
                (sectorIntScans_cut hm5 (off b) (jVal b) (hoff_bd b) S).2.1 hb
              have hle : (sectorIntScans hm (off a) (jVal a) (hoff_bd a)).countP p +
                  (sectorIntScans hm (off b) (jVal b) (hoff_bd b)).countP p ≤ L_ints.countP p := by
                rw [hcp_ints]
                have h1 := Finset.sum_le_sum_of_subset
                  (f := fun x : Fin s => (sectorIntScans hm (off x) (jVal x) (hoff_bd x)).countP p)
                  (Finset.subset_univ ({a, b} : Finset (Fin s)))
                rwa [Finset.sum_pair hba.symm] at h1
              omega
            · push Not at hsp2
              have hex_exit : ∃ c : Fin s,
                  (vend c ∈ S) ≠ (v0 ⟨(c.val + 1) % s, Nat.mod_lt _ (by omega)⟩ ∈ S) := by
                by_contra hno; push Not at hno
                let walkS : Nat → Fin s := fun d => ⟨(a.val + d) % s, Nat.mod_lt _ (by omega)⟩
                have hall : ∀ d : Nat, 1 ≤ d → d ≤ s → (v0 (walkS d) ∈ S) = (vend a ∈ S) := by
                  intro d
                  induction d with
                  | zero => intro h; omega
                  | succ d ih =>
                    intro _ hd
                    by_cases hd0 : d = 0
                    · subst hd0
                      have h1 := hno a
                      dsimp [walkS]
                      exact h1.symm
                    · have hprev := ih (by omega) (by omega)
                      have hne_a : walkS d ≠ a := by
                        intro heq
                        have hv := congrArg Fin.val heq; dsimp [walkS] at hv
                        have haL := a.isLt
                        by_cases hlt' : a.val + d < s
                        · rw [Nat.mod_eq_of_lt hlt'] at hv; omega
                        · have he : a.val + d = (a.val + d - s) + s := by omega
                          rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
                      have hsame := hsp2 (walkS d) hne_a
                      have hstep := hno (walkS d)
                      have hnx : (⟨((walkS d).val + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = walkS (d + 1) := by
                        apply Fin.ext; dsimp [walkS]; rw [Nat.mod_add_mod, Nat.add_assoc]
                      rw [hnx] at hstep
                      rw [← hstep, ← hsame, hprev]
                have hlast := hall s (by omega) le_rfl
                have hwa : walkS s = a := by
                  apply Fin.ext; dsimp [walkS]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
                rw [hwa] at hlast
                exact ha hlast
              rcases hex_exit with ⟨c, hc⟩
              have he1 : 1 ≤ L_exits.countP p := by
                rw [hcp_exits]
                exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
              have hi2 : 2 ≤ L_ints.countP p := by
                have hle : (sectorIntScans hm (off a) (jVal a) (hoff_bd a)).countP p ≤ L_ints.countP p := by
                  rw [hcp_ints]
                  exact Finset.single_le_sum
                    (f := fun x : Fin s => (sectorIntScans hm (off x) (jVal x) (hoff_bd x)).countP p)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
                omega
              omega
          · push Not at hFF hsp
            have hall_same : ∀ a : Fin s, (v0 a ∈ S) = (vend a ∈ S) := hsp
            let T_sec : Finset (Fin s) := Finset.univ.filter fun a => v0 a ∈ S
            have hTne : T_sec.Nonempty := by
              rcases hSne with ⟨x, hxS⟩
              have hex_a : ∃ a : Fin s, x ∈ Vsec a := by
                by_cases hqs : q ≤ s
                · by_cases hx3 : x.val < 3 * q
                  · refine ⟨⟨x.val / 3, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                    dsimp only [off, jVal]
                    have h1 : x.val / 3 < q := by omega
                    have h2 : x.val / 3 ≤ q := by omega
                    simp only [hqs, h1, h2, ↓reduceIte]; omega
                  · refine ⟨⟨x.val - 2 * q, by have := x.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                    dsimp only [off, jVal]
                    have h1 : ¬ x.val - 2 * q < q := by omega
                    by_cases hxe : x.val = 3 * q
                    · have hle : x.val - 2 * q ≤ q := by omega
                      simp only [hqs, h1, hle, ↓reduceIte]; omega
                    · have hnle : ¬ x.val - 2 * q ≤ q := by omega
                      simp only [hqs, h1, hnle, ↓reduceIte]; omega
                · by_cases hx0 : x.val < 2 * q - 2 * s + 3
                  · refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                    dsimp only [off, jVal]; simp only [hqs, ↓reduceIte]; omega
                  · refine ⟨⟨1 + (x.val - (2 * q - 2 * s + 3)) / 3, by have := x.isLt; omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                    dsimp only [off, jVal]
                    have hne0 : 1 + (x.val - (2 * q - 2 * s + 3)) / 3 ≠ 0 := by omega
                    simp only [hqs, hne0, ↓reduceIte]; omega
              rcases hex_a with ⟨a, haV⟩
              refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              by_contra hv0not
              have hvendnot : vend a ∉ S := by rw [← hall_same a]; exact hv0not
              have hemp : S ∩ Vsec a = ∅ := hFF a hv0not hvendnot
              have hmem : x ∈ S ∩ Vsec a := Finset.mem_inter.mpr ⟨hxS, haV⟩
              rw [hemp] at hmem
              exact Finset.notMem_empty x hmem
            by_cases hTu : T_sec = Finset.univ
            · have heach : ∀ a : Fin s, 1 ≤ (sectorIntScans hm (off a) (jVal a) (hoff_bd a)).countP p := by
                intro a
                have haT : a ∈ T_sec := by rw [hTu]; exact Finset.mem_univ a
                have hv0 : v0 a ∈ S := (Finset.mem_filter.mp haT).2
                have hve : vend a ∈ S := (hall_same a) ▸ hv0
                exact (sectorIntScans_cut hm5 (off a) (jVal a) (hoff_bd a) S).1 ⟨hv0, hve⟩
              have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => heach a
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
              rw [hcp_ints]; omega
            · have htr := cycle_has_two_transitions (by omega : 2 ≤ s) T_sec hTne hTu
              have hex2 : 2 ≤ L_exits.countP p := by
                rw [hcp_exits]
                have heq : (Finset.univ.filter fun a : Fin s =>
                    ((vend a ∈ S) ≠ (v0 ⟨(a.val + 1) % s, Nat.mod_lt _ (by omega)⟩ ∈ S))) =
                    Finset.univ.filter fun a : Fin s => (a ∈ T_sec) ≠ (cycNext (by omega : 0 < s) a ∈ T_sec) := by
                  ext a; simp only [T_sec, Finset.mem_filter, Finset.mem_univ, true_and, ← hall_same a, cycNext]
                change (Finset.univ.filter fun a : Fin s =>
                    ((vend a ∈ S) ≠ (v0 ⟨(a.val + 1) % s, Nat.mod_lt _ (by omega)⟩ ∈ S))).card ≥ 2
                rw [heq]; exact htr
              rcases hTne with ⟨a0, ha0⟩
              have hv0 : v0 a0 ∈ S := (Finset.mem_filter.mp ha0).2
              have hve : vend a0 ∈ S := (hall_same a0) ▸ hv0
              have hi1 : 1 ≤ L_ints.countP p := by
                have h1 : 1 ≤ (sectorIntScans hm (off a0) (jVal a0) (hoff_bd a0)).countP p :=
                  (sectorIntScans_cut hm5 (off a0) (jVal a0) (hoff_bd a0) S).1 ⟨hv0, hve⟩
                have hle : (sectorIntScans hm (off a0) (jVal a0) (hoff_bd a0)).countP p ≤ L_ints.countP p := by
                  rw [hcp_ints]
                  exact Finset.single_le_sum
                    (f := fun x : Fin s => (sectorIntScans hm (off x) (jVal x) (hoff_bd x)).countP p)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a0)
                omega
              omega
      rw [hcp_L]
      omega

private theorem main_proof :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (m k h : Nat), 0 < m → 0 < k →
  let n := 2*m
  let r := 2*k+1
  let base := (k+1)*m
  let q := base-h
  let price := r*m+2*(q+(3*q-m))
  let Col := Finset (Fin n)
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, (π i).val / 2 = i.val / 2
  let shift := fun U : Col => Finset.univ.filter (fun x : Fin n =>
    ∃ y ∈ U, x.val = (y.val+1) % n)
  let works := fun P : Fin h → Col =>
    (∀ j, ((P j) \ shift (P j)).card ≤ 1) ∧
    ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)), good π → good ρ →
      let A := U.image (fun i => π i)
      let B := U.image (fun i => ρ i)
      A ≠ B → r ≤ (Finset.univ.filter (fun j =>
        (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card
  let cost := fun P : Fin h → Col => ∑ j, (P j).card
  (∀ P, works P → r*(m+1) ≤ 2*h ∧ price ≤ cost P) ∧
  (r*(m+1) ≤ 2*h ↔ ∃ P, works P ∧ cost P = price ∧ ∀ j, (P j).card ≤ 4) := by
  intro m k h hm hk n r base q price Col good shift works cost
  have hshift_eq : ∀ U : Col, shift U = shiftG U := fun U => by
    ext x; simp [shift, shiftG, n]
  have hworks_iff : ∀ P : Fin h → Col, works P ↔ worksG m k h P := by
    intro P
    dsimp only [works, worksG]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j => ?_, fun U π ρ hπ hρ hAB => ?_⟩
      · convert h1 j using 2
        ext y; simp only [hshift_eq]
        rw [Finset.mem_sdiff, @Finset.mem_sdiff _ (fun a b => Classical.propDecidable (a = b))]
      · have hAeq : @Finset.image (Fin n) (Fin n) (fun a b => Classical.propDecidable (a = b)) (fun i => π i) U =
            U.image (fun i => π i) := by
          ext y
          rw [@Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_image]
        have hBeq : @Finset.image (Fin n) (Fin n) (fun a b => Classical.propDecidable (a = b)) (fun i => ρ i) U =
            U.image (fun i => ρ i) := by
          ext y
          rw [@Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_image]
        have hAB' : @Finset.image (Fin n) (Fin n) (fun a b => Classical.propDecidable (a = b)) (fun i => π i) U ≠
            @Finset.image (Fin n) (Fin n) (fun a b => Classical.propDecidable (a = b)) (fun i => ρ i) U := by
          rwa [hAeq, hBeq]
        have hU := h2 U π ρ hπ hρ hAB'
        convert hU using 2
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply iff_of_eq
        refine congrArg₂ (fun (a b : Finset (Fin n)) => a.card % 2 ≠ b.card % 2) ?_ ?_
        · ext y; rw [Finset.mem_inter, @Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b)), hAeq]
        · ext y; rw [Finset.mem_inter, @Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b)), hBeq]
    · rintro ⟨h1, h2⟩
      refine ⟨fun j => ?_, fun U π ρ hπ hρ hAB => ?_⟩
      · convert h1 j using 2
        ext y; simp only [hshift_eq]
        rw [@Finset.mem_sdiff _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_sdiff]
      · have hAeq : @Finset.image (Fin n) (Fin n) (fun a b => Classical.propDecidable (a = b)) (fun i => π i) U =
            U.image (fun i => π i) := by
          ext y
          rw [@Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_image]
        have hBeq : @Finset.image (Fin n) (Fin n) (fun a b => Classical.propDecidable (a = b)) (fun i => ρ i) U =
            U.image (fun i => ρ i) := by
          ext y
          rw [@Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_image]
        have hAB' : U.image (fun i => π i) ≠ U.image (fun i => ρ i) := by
          rwa [← hAeq, ← hBeq]
        have hU := h2 U π ρ hπ hρ hAB'
        convert hU using 2
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply iff_of_eq
        refine congrArg₂ (fun (a b : Finset (Fin n)) => a.card % 2 ≠ b.card % 2) ?_ ?_
        · ext y; rw [@Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_inter, hAeq]
        · ext y; rw [@Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_inter, hBeq]
  have hlow : ∀ P : Fin h → Col, works P → r * (m + 1) ≤ 2 * h ∧ price ≤ cost P := by
    intro P hP
    rw [hworks_iff P, worksG_iff_splitCutWorks] at hP
    exact lower_bounds hm hk P hP
  refine ⟨hlow, ⟨fun h2h => ?_, fun ⟨P, hP, _, _⟩ => (hlow P hP).1⟩⟩
  by_cases hbase : (k + 1) * m ≤ h
  · rcases upper_bound_base_le_h hm hk h2h hbase with ⟨P, hP, hcost, hc4⟩
    exact ⟨P, (hworks_iff P).mpr ((worksG_iff_splitCutWorks m k h P).mpr hP), hcost, hc4⟩
  · rcases upper_bound_h_lt_base hm hk h2h (by omega) with ⟨P, hP, hcost, hc4⟩
    exact ⟨P, (hworks_iff P).mpr ((worksG_iff_splitCutWorks m k h P).mpr hP), hcost, hc4⟩

end PEqualNP.Outside.L_lib_1908_aux

theorem PEqualNP.Outside.L_lib_1908 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (m k h : Nat), 0 < m → 0 < k →
  let n := 2*m
  let r := 2*k+1
  let base := (k+1)*m
  let q := base-h
  let price := r*m+2*(q+(3*q-m))
  let Col := Finset (Fin n)
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, (π i).val / 2 = i.val / 2
  let shift := fun U : Col => Finset.univ.filter (fun x : Fin n =>
    ∃ y ∈ U, x.val = (y.val+1) % n)
  let works := fun P : Fin h → Col =>
    (∀ j, ((P j) \ shift (P j)).card ≤ 1) ∧
    ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)), good π → good ρ →
      let A := U.image (fun i => π i)
      let B := U.image (fun i => ρ i)
      A ≠ B → r ≤ (Finset.univ.filter (fun j =>
        (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card
  let cost := fun P : Fin h → Col => ∑ j, (P j).card
  (∀ P, works P → r*(m+1) ≤ 2*h ∧ price ≤ cost P) ∧
  (r*(m+1) ≤ 2*h ↔ ∃ P, works P ∧ cost P = price ∧ ∀ j, (P j).card ≤ 4) := by
  exact PEqualNP.Outside.L_lib_1908_aux.main_proof
