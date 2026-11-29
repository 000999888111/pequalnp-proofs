import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1972

open Finset Equiv
open scoped BigOperators
noncomputable section
open scoped Classical

def paired {α β : Type*} [Fintype α] (w : α → β) : Prop :=
  ∀ a, (univ.filter (fun x => w x = a)).card = 2

def Dist {α J β : Type*} [Fintype J] [DecidableEq α]
    (w : α → β) (P : J → Finset α) : Prop :=
  ∀ (U : Finset α) (π ρ : Equiv.Perm α),
    (∀ x, w (π x) = w x) → (∀ x, w (ρ x) = w x) →
    let A := U.image (fun x => π x)
    let B := U.image (fun x => ρ x)
    A ≠ B → 2 ≤ (univ.filter (fun j =>
      (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card

def Disj {α J : Type*} [Fintype J] (P : J → Finset α) : Prop :=
  ∀ x, (univ.filter (fun j => x ∈ P j)).card ≤ 1

def Cut {α β : Type*} (w : α → β) (D : Finset α) : Prop :=
  ∀ x y, w x = w y → (x ∈ D ↔ y ∈ D)

lemma even_sum_iff_even_card_odd {I : Type*} (S : Finset I) (f : I → ℕ) :
    Even (∑ i ∈ S, f i) ↔ Even (S.filter fun i => Odd (f i)).card := by
  rw [Nat.even_iff, Nat.even_iff, Finset.sum_nat_mod, Finset.card_eq_sum_ones, Finset.sum_filter]
  suffices (∑ i ∈ S, f i % 2) = ∑ i ∈ S, if Odd (f i) then 1 else 0 by rw [this]
  apply sum_congr rfl
  intro x hx
  by_cases h : Odd (f x)
  · simp [h,Nat.odd_iff.mp h]
  · have h' := Nat.odd_iff.not.mp h
    have hh : f x % 2 = 0 := by omega
    simp [h,hh]

lemma fiber {α β : Type*} [Fintype α] (w : α → β) (hw : paired w) (x : α) :
    ∃ y, x ≠ y ∧ ∀ z, w z = w x ↔ z = x ∨ z = y := by
  obtain ⟨a,b,hab,h⟩ := card_eq_two.mp (hw (w x))
  have hx : x = a ∨ x = b := by
    have : x ∈ univ.filter (fun z => w z = w x) := by simp
    simpa [h] using this
  rcases hx with hxa | hxb
  · subst x
    exact ⟨b,hab,fun z => by simpa [h] using
      (mem_filter (s := (univ : Finset α)) (p := fun z => w z = w a) (a := z)).symm⟩
  · subst x
    exact ⟨a,hab.symm,fun z => by simpa [h, or_comm] using
      (mem_filter (s := (univ : Finset α)) (p := fun z => w z = w b) (a := z)).symm⟩

lemma covers {α J β : Type*} [Fintype α] [Fintype J] [DecidableEq α]
    {w : α → β} {P : J → Finset α} (hw : paired w)
    (hp : Disj P) (hd : Dist w P) : ∀ x, ∃! j, x ∈ P j := by
  classical
  intro x
  have unique (j k : J) (hj : x ∈ P j) (hk : x ∈ P k) : j = k :=
    card_le_one.mp (hp x) j (by simp [hj]) k (by simp [hk])
  suffices ∃ j, x ∈ P j by
    obtain ⟨j,hj⟩ := this
    exact ⟨j,hj,fun k hk => unique k j hk hj⟩
  by_contra! hn
  obtain ⟨y,hxy,hy⟩ := fiber w hw x
  have hwy : w y = w x := (hy y).2 (Or.inr rfl)
  have hswap : ∀ z, w (Equiv.swap x y z) = w z := by
    intro z
    by_cases hxz : z = x
    · subst z; simpa using hwy
    by_cases hyz : z = y
    · subst z; simpa using hwy.symm
    rw [Equiv.swap_apply_of_ne_of_ne hxz hyz]
  have hd' := hd {x} 1 (Equiv.swap x y) (fun _ => rfl) hswap
    (by simpa using hxy)
  change 2 ≤ _ at hd'
  simp only [Equiv.Perm.one_apply, image_singleton, Equiv.swap_apply_left] at hd'
  have hle : (univ.filter (fun j =>
      ({x} ∩ P j).card % 2 ≠ ({y} ∩ P j).card % 2)).card ≤ 1 := by
    refine le_trans (card_le_card ?_) (hp y)
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    by_contra hyj
    have hxj : ({x} ∩ P j) = ∅ := by ext z; simp_all
    have hyj' : ({y} ∩ P j) = ∅ := by ext z; simp_all
    simp [hxj,hyj'] at hj
  omega

lemma image_mem {α : Type*} [DecidableEq α] (S : Finset α) (e : Equiv.Perm α) (x : α) :
    x ∈ S.image (fun y => e y) ↔ e.symm x ∈ S := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa using hy
  · intro h
    exact mem_image.mpr ⟨e.symm x,h,e.apply_symm_apply x⟩

def xorSet {α : Type*} [Fintype α] (A B : Finset α) : Finset α :=
  univ.filter (fun x => ¬ (x ∈ A ↔ x ∈ B))

lemma xor_cut {α β : Type*} [Fintype α] [DecidableEq α] {w : α → β} (hw : paired w)
    (U : Finset α) (π ρ : Equiv.Perm α)
    (hπ : ∀ x, w (π x) = w x) (hρ : ∀ x, w (ρ x) = w x) :
    Cut w (xorSet (U.image fun x => π x) (U.image fun x => ρ x)) := by
  classical
  intro x y hxy
  obtain ⟨z,hxz,hz⟩ := fiber w hw x
  rcases (hz y).1 hxy.symm with hy | hy
  · subst y; rfl
  subst y
  have hp (e : Equiv.Perm α) (he : ∀ x, w (e x) = w x) :
      (e.symm x = x ∧ e.symm z = z) ∨ (e.symm x = z ∧ e.symm z = x) := by
    have h1 : w (e.symm x) = w x := by simpa using (he (e.symm x)).symm
    have h2 : w (e.symm z) = w x := by
      rw [← he (e.symm z), e.apply_symm_apply]
      exact (hz z).2 (Or.inr rfl)
    rcases (hz _).1 h1 with h | h <;> rcases (hz _).1 h2 with k | k
    · exact (hxz (e.symm.injective (h.trans k.symm))).elim
    · exact Or.inl ⟨h,k⟩
    · exact Or.inr ⟨h,k⟩
    · exact (hxz (e.symm.injective (h.trans k.symm))).elim
  rcases hp π hπ with ⟨h,k⟩ | ⟨h,k⟩ <;>
    rcases hp ρ hρ with ⟨l,r⟩ | ⟨l,r⟩ <;>
    simp only [xorSet, mem_filter, mem_univ, true_and, image_mem, h,k,l,r] <;> tauto

lemma xor_card_mod {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) :
    (A ∩ C).card % 2 ≠ (B ∩ C).card % 2 ↔ (xorSet A B ∩ C).card % 2 = 1 := by
  classical
  let f (S : Finset α) (x : α) : ℕ := if x ∈ S then 1 else 0
  have hs (S : Finset α) : (S ∩ C).card = ∑ x ∈ C, f S x := by
    rw [← sum_filter]
    have he : C.filter (fun x => x ∈ S) = S ∩ C := by ext; simp [and_comm]
    simp [he, f]
  have ht : (A ∩ C).card + (B ∩ C).card =
      (xorSet A B ∩ C).card + 2 * ((A ∩ B) ∩ C).card := by
    simp only [hs, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      simp [f, xorSet, ha,hb]
  omega

lemma cut_even {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (w : α → β) (hw : paired w) (D : Finset α) (hD : Cut w D) :
    D.card % 2 = 0 := by
  classical
  rw [← Nat.even_iff, card_eq_sum_card_fiberwise (t := univ) (f := w) (by simp),
    even_sum_iff_even_card_odd _ _]
  suffices (univ.filter fun b => Odd (D.filter fun x => w x = b).card) = ∅ by simp [this]
  apply filter_eq_empty_iff.mpr
  intro b hb ho
  by_cases he : (D.filter fun x => w x = b).Nonempty
  · obtain ⟨x,hx⟩ := he
    have hxb := mem_filter.mp hx
    have h : D.filter (fun x => w x = b) = univ.filter (fun x => w x = b) := by
      ext y
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨And.right,fun hy => ⟨(hD x y (hxb.2.trans hy.symm)).mp hxb.1,hy⟩⟩
    rw [h,hw] at ho
    simpa [Nat.odd_iff] using ho
  · rw [Finset.not_nonempty_iff_eq_empty.mp he] at ho
    simpa [Nat.odd_iff] using ho

lemma marked_even {α J β : Type*} [Fintype α] [Fintype β] [Fintype J] [DecidableEq α]
    (w : α → β) (hw : paired w) (P : J → Finset α)
    (hc : ∀ x, ∃! j, x ∈ P j) (D : Finset α) (hD : Cut w D) :
    (univ.filter (fun j => (D ∩ P j).card % 2 = 1)).card % 2 = 0 := by
  classical
  let idx (x : α) := (hc x).choose
  have hi (x : α) (j : J) : idx x = j ↔ x ∈ P j := by
    exact ⟨fun h => h ▸ (hc x).choose_spec.1, fun h => ((hc x).choose_spec.2 j h).symm⟩
  have hs (j : J) : D.filter (fun x => idx x = j) = D ∩ P j := by
    ext x; simp [hi]
  have hd := cut_even w hw D hD
  rw [← Nat.even_iff, card_eq_sum_card_fiberwise (t := univ) (f := idx) (by simp),
    even_sum_iff_even_card_odd _ _] at hd
  simpa only [Nat.odd_iff, hs, Nat.even_iff] using hd

lemma realize_cut {α β : Type*} [Fintype α] [DecidableEq α]
    (w : α → β) (hw : paired w) (D : Finset α) (hD : Cut w D) :
    ∃ (U : Finset α) (e : Equiv.Perm α), (∀ x, w (e x) = w x) ∧
      xorSet U (U.image fun x => e x) = D := by
  classical
  choose y hy hwy using fiber w hw
  have hmate (x : α) : w (y x) = w x := (hwy x _).2 (Or.inr rfl)
  have hyi (x : α) : y (y x) = x := by
    rcases (hwy (y x) x).mp (hmate x).symm with h | h
    · exact (hy x h).elim
    · exact h.symm
  let τ (x : α) := if x ∈ D then y x else x
  have ht : Function.Involutive τ := by
    intro x
    by_cases hx : x ∈ D
    · have hk := (hD x (y x) (hmate x).symm).mp hx
      simp [τ,hx,hk,hyi]
    · simp [τ,hx]
  let U := D.filter (fun x => ∃ z ∈ D, z = y x ∧
    (Fintype.equivFin α) x < (Fintype.equivFin α) z)
  refine ⟨U,ht.toPerm τ,?_,?_⟩
  · intro x
    change w (τ x) = w x
    by_cases hx : x ∈ D <;> simp [τ,hx,hmate]
  · ext x
    simp only [xorSet,mem_filter,mem_univ,true_and,image_mem]
    change (¬ (x ∈ U ↔ τ x ∈ U)) ↔ x ∈ D
    by_cases hx : x ∈ D
    · have hk := (hD x (y x) (hmate x).symm).mp hx
      have hne : Fintype.equivFin α x ≠ Fintype.equivFin α (y x) :=
        fun h => hy x ((Fintype.equivFin α).injective h)
      simp [τ,hx,U,hyi,hk]
      omega
    · simp [τ,hx]

lemma dist_iff {α J β : Type*} [Fintype α] [Fintype J] [Fintype β] [DecidableEq α]
    {w : α → β} {P : J → Finset α} (hw : paired w)
    (hc : ∀ x, ∃! j, x ∈ P j) :
    Dist w P ↔ ∀ D : Finset α, Cut w D →
      (∀ j, (D ∩ P j).card % 2 = 0) → D = ∅ := by
  classical
  constructor
  · intro hd D hD he
    obtain ⟨U,e,hew,hes⟩ := realize_cut w hw D hD
    by_contra hn
    have hne : U ≠ U.image (fun x => e x) := by
      intro h
      rw [← h] at hes
      exact hn (by simpa [xorSet] using hes.symm)
    have hdist := hd U 1 e (fun _ => rfl) hew (by simpa using hne)
    change 2 ≤ _ at hdist
    simp only [Equiv.Perm.one_apply,image_id'] at hdist
    simp_rw [xor_card_mod,hes,he] at hdist
    simp at hdist
  · intro h U π ρ hp hr
    dsimp only
    intro hne
    let A := U.image fun x => π x
    let B := U.image fun x => ρ x
    let D := xorSet A B
    have hD : Cut w D := xor_cut hw U π ρ hp hr
    have hE := marked_even w hw P hc D hD
    change 2 ≤ (univ.filter (fun j => (A ∩ P j).card % 2 ≠
      (B ∩ P j).card % 2)).card
    simp_rw [xor_card_mod A B]
    change 2 ≤ (univ.filter (fun j => (D ∩ P j).card % 2 = 1)).card
    suffices (univ.filter (fun j => (D ∩ P j).card % 2 = 1)).Nonempty by
      have := card_pos.mpr this
      omega
    by_contra hn
    have hz := filter_eq_empty_iff.mp (not_nonempty_iff_eq_empty.mp hn)
    have hh := h D hD (fun j => by have := hz (mem_univ j); omega)
    apply hne
    ext x
    have hnx := notMem_empty (α := α) x
    rw [← hh] at hnx
    change x ∈ A ↔ x ∈ B
    simpa only [D,xorSet,mem_filter,mem_univ,true_and,not_not] using hnx


lemma perm_invariant {I : Type*} [Finite I] (q : Perm I) (f : I → Bool)
    (hf : ∀ x, f (q x) = f x) {a b : I} (h : q.SameCycle a b) :
    f a = f b := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, hf, ← ih]

lemma orbit_step {I : Type*} (q : Perm I) (a x : I) :
    q.SameCycle a (q x) ↔ q.SameCycle a x := by
  simpa using (Perm.sameCycle_pow_right (f := q) (x := a) (y := x) (n := 1))

lemma separate_orbit {I : Type*} [Fintype I] (q : Perm I) (f : I → Bool)
    (a b : I) (hab : ¬q.SameCycle a b)
    (hf : ∀ x, x ≠ a → x ≠ b → f (q.symm x) = f x) :
    ∀ x, f (q.symm x) = f x := by
  classical
  intro x
  by_cases hxa : x = a
  · subst x
    by_contra hn
    let S : Finset I := univ.filter (q.SameCycle a)
    let g (x : I) : ℕ := if f x then 1 else 0
    have hsum : ∑ x ∈ S, g (q.symm x) = ∑ x ∈ S, g x := by
      apply sum_equiv q.symm
      · intro x
        simp only [S,mem_filter,mem_univ,true_and]
        rw [← orbit_step q a (q.symm x), q.apply_symm_apply]
      · simp
    have ha : a ∈ S := by simp [S,Perm.SameCycle.refl]
    have hh : (univ.filter fun x => q.SameCycle a x ∧ Odd (g (q.symm x) + g x)) = {a} := by
      ext x
      simp only [mem_univ,mem_filter,true_and,mem_singleton]
      by_cases hx : x = a
      · subst x
        have hc := Perm.SameCycle.refl q a
        cases hfa : f a <;> cases hfs : f (q.symm a) <;>
          simp_all [g,Nat.odd_iff]
      · constructor
        · rintro ⟨hsc,ho⟩
          have hxb : x ≠ b := fun he => hab (he ▸ hsc)
          rw [show g (q.symm x) = g x by simp [g,hf x hx hxb]] at ho
          have := Nat.odd_iff.mp ho
          omega
        · exact fun h => (hx h).elim
    have he : Even (∑ x ∈ S, (g (q.symm x) + g x)) := by
      rw [sum_add_distrib, hsum]
      exact ⟨_,rfl⟩
    rw [even_sum_iff_even_card_odd _ _] at he
    have hfil : S.filter (fun x => Odd (g (q.symm x) + g x)) =
        univ.filter (fun x => q.SameCycle a x ∧ Odd (g (q.symm x) + g x)) := by
      ext; simp [S,and_assoc]
    rw [hfil,hh,card_singleton] at he
    norm_num at he
  · by_cases hxb : x = b
    · subst x
      -- Apply the same summation on the orbit through b.
      have hab' : ¬q.SameCycle b a := fun h => hab h.symm
      let S : Finset I := univ.filter (q.SameCycle b)
      let g (x : I) : ℕ := if f x then 1 else 0
      have heq : ∑ x ∈ S, g (q.symm x) = ∑ x ∈ S, g x := by
        apply sum_equiv q.symm
        · intro x
          simp only [S,mem_filter,mem_univ,true_and]
          rw [← orbit_step q b (q.symm x), q.apply_symm_apply]
        · simp
      by_contra hn
      have hfil : S.filter (fun x => Odd (g (q.symm x) + g x)) = {b} := by
        ext x
        simp only [S,mem_filter,mem_univ,true_and,mem_singleton]
        by_cases hx : x = b
        · subst x
          have hc := Perm.SameCycle.refl q b
          cases hfa : f b <;> cases hfs : f (q.symm b) <;>
            simp_all [g,Nat.odd_iff]
        · constructor
          · rintro ⟨hsc,ho⟩
            have hxa : x ≠ a := fun he => hab' (he ▸ hsc)
            rw [show g (q.symm x) = g x by simp [g,hf x hxa hx]] at ho
            have := Nat.odd_iff.mp ho
            omega
          · exact fun h => (hx h).elim
      have he : Even (∑ x ∈ S, (g (q.symm x) + g x)) := by
        rw [sum_add_distrib,heq]
        exact ⟨_,rfl⟩
      rw [even_sum_iff_even_card_odd _ _,hfil,card_singleton] at he
      norm_num at he
    · exact hf x hxa hxb

lemma bool_flip_orient {α : Type*} (a b : Perm α)
    (ha : a * a = 1) (hb : b * b = 1)
    (han : ∀ x, a x ≠ x) (hbn : ∀ x, b x ≠ x) :
    ∃ c : α → Bool, (∀ x, c (a x) = !c x) ∧ (∀ x, c (b x) = !c x) := by
  classical
  let q := b * a
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hconj : a * q * a⁻¹ = q⁻¹ := by
    simp [q,hai,hbi,mul_assoc,ha]
  have hpow (k : ℤ) : a * q ^ k = q ^ (-k) * a := by
    have h := conj_zpow (i := k) (a := a) (b := q)
    rw [hconj, inv_zpow, ← zpow_neg] at h
    calc
      a * q ^ k = (a * q ^ k * a⁻¹) * a := by simp [mul_assoc]
      _ = q ^ (-k) * a := by rw [← h]
  have hn (x : α) : ¬ q.SameCycle x (a x) := by
    rintro ⟨k,hk⟩
    let l : ℤ := (k+1) / 2
    have hl : k = l+l ∨ k = l+l-1 := by
      dsimp [l]
      omega
    have hcalc : a ((q ^ l) x) = (q ^ (k-l)) x := by
      calc
        a ((q ^ l) x) = (q ^ (-l)) (a x) := DFunLike.congr_fun (hpow l) x
        _ = (q ^ (-l)) ((q ^ k) x) := by rw [hk]
        _ = (q ^ (k-l)) x := by rw [← Perm.mul_apply, ← zpow_add]; congr 2 <;> omega
    rcases hl with hl | hl
    · apply han ((q ^ l) x)
      rw [hcalc, show k-l=l by omega]
    · apply hbn ((q ^ l) x)
      have hab' (z : α) : b z = q (a z) := by
        change b z = (q*a) z
        rw [show q*a=b by simp [q,mul_assoc,ha]]
      rw [hab',hcalc, ← Perm.mul_apply, show q * q ^ (k-l) = q ^ (1+(k-l)) by rw [zpow_add,zpow_one],
        show 1 + (k-l) = l by omega]
  have hmap (x y : α) : q.SameCycle x y → q.SameCycle (a x) (a y) := by
    rintro ⟨k,rfl⟩
    exact ⟨-k,(DFunLike.congr_fun (hpow k) x).symm⟩
  let rel (x y : α) := q.SameCycle x y ∨ q.SameCycle (a x) y
  have hrel : Equivalence rel := by
    have haa (x : α) : a (a x) = x := by
      exact DFunLike.congr_fun ha x
    constructor
    · exact fun x => Or.inl (Perm.SameCycle.refl q x)
    · intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · right
        simpa [haa] using (hmap _ _ h).symm
    · intro x y z h g
      rcases h with h | h <;> rcases g with g | g
      · exact Or.inl (h.trans g)
      · exact Or.inr ((hmap _ _ h).trans g)
      · exact Or.inr (h.trans g)
      · left
        have hh := hmap _ _ h
        rw [haa] at hh
        exact hh.trans g
  let st : Setoid α := ⟨rel,hrel⟩
  let rep (x : α) : α := Quotient.out (Quotient.mk st x)
  have hr (x : α) : rel (rep x) x := @Quotient.exact α st _ _ (Quotient.out_eq _)
  let c (x : α) : Bool := decide (q.SameCycle (rep x) x)
  have hrep (x y : α) (h : rel x y) : rep x = rep y :=
    congrArg Quotient.out (Quotient.sound h)
  have hqa (x : α) : c (q x) = c x := by
    have h := hrep x (q x) (Or.inl (by exact ⟨1,by simp⟩))
    simp only [c,← h,orbit_step]
  have hca (x : α) : c (a x) = !c x := by
    have h := hrep x (a x) (Or.inr (Perm.SameCycle.refl q (a x)))
    have haa (z : α) : a (a z) = z := DFunLike.congr_fun ha z
    rcases hr x with hr | hr
    · have h' : ¬q.SameCycle (rep x) (a x) := fun g => hn x (hr.symm.trans g)
      simp [c,←h,hr,h']
    · have h' : q.SameCycle (rep x) (a x) := by
        simpa [haa] using hmap _ _ hr
      have h'' : ¬q.SameCycle (rep x) x := fun g => hn x (g.symm.trans h')
      simp [c,←h,h',h'']
  refine ⟨c,hca,fun x => ?_⟩
  have hbx : b x = q (a x) := by
    change b x = (q*a) x
    rw [show q*a=b by simp [q,mul_assoc,ha]]
  rw [hbx,hqa,hca]


lemma pow_step {I : Type*} (q : Perm I) (x : I) (k : ℕ) :
    (q ^ (k+1)) x = q ((q ^ k) x) := by rw [pow_succ',Perm.mul_apply]

lemma arc_properties {I : Type*} [Fintype I] (q : Perm I) (a b : I)
    (hab : a ≠ b) (hcy : q.SameCycle a b) :
    ∃ g : I → Bool, g a = true ∧ g b = false ∧
      g (q.symm a) = false ∧ g (q.symm b) = true ∧
      (∀ x, x ≠ a → x ≠ b → g (q.symm x) = g x) ∧
      ∀ f : I → Bool, (∀ x, x ≠ a → x ≠ b → f (q.symm x) = f x) →
        f (q.symm b) = f a := by
  classical
  let hex : ∃ k : ℕ, (q ^ k) a = b := hcy.exists_nat_pow_eq
  let d := Nat.find hex
  have hd : (q ^ d) a = b := Nat.find_spec hex
  have hm (k : ℕ) (hk : k < d) : (q ^ k) a ≠ b := Nat.find_min hex hk
  have hp : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    simp [this,hab] at hd
  have hloop (k : ℕ) (hk : 0 < k) (hk' : k ≤ d) : (q ^ k) a ≠ a := by
    intro he
    apply hm (d-k) (by omega)
    calc
      (q ^ (d-k)) a = (q ^ (d-k)) ((q ^ k) a) := by rw [he]
      _ = (q ^ d) a := by rw [← Perm.mul_apply,← pow_add, Nat.sub_add_cancel hk']
      _ = b := hd
  let In (x : I) := ∃ k < d, (q ^ k) a = x
  have ha : In a := ⟨0,hp,by simp⟩
  have hb : ¬ In b := fun ⟨k,hk,he⟩ => hm k hk he
  have hqa : ¬ In (q.symm a) := by
    rintro ⟨k,hk,he⟩
    apply hloop (k+1) (by omega) (by omega)
    rw [pow_step,he,q.apply_symm_apply]
  have hqb : In (q.symm b) := by
    refine ⟨d-1,by omega,q.injective ?_⟩
    rw [q.apply_symm_apply, ← pow_step,show d-1+1=d by omega,hd]
  have he (x : I) (hx : x ≠ a) (hy : x ≠ b) : In (q.symm x) ↔ In x := by
    constructor
    · rintro ⟨k,hk,he⟩
      have h : (q ^ (k+1)) a = x := by rw [pow_step,he,q.apply_symm_apply]
      refine ⟨k+1,?_,h⟩
      by_contra! hn
      exact hy (by rw [← h,show k+1=d by omega,hd])
    · rintro ⟨k,hk,he⟩
      cases k with
      | zero => exact (hx (by simpa using he.symm)).elim
      | succ k =>
        refine ⟨k,by omega,q.injective ?_⟩
        rw [q.apply_symm_apply,← pow_step,he]
  refine ⟨fun x => decide (In x),by simp [ha],by simp [hb],by simp [hqa],
    by simp [hqb],fun x hx hy => decide_eq_decide.mpr (he x hx hy),?_⟩
  intro f hf
  have H (k : ℕ) (hk : k < d) : f ((q ^ k) a) = f a := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : q.symm ((q ^ (k+1)) a) = (q ^ k) a := by rw [pow_step,q.symm_apply_apply]
      rw [← hf ((q ^ (k+1)) a) (hloop _ (by omega) (by omega)) (hm _ hk),
        hs, ih (by omega)]
  obtain ⟨k,hk,h⟩ := hqb
  rw [← h,H k hk]

def Flat {I : Type*} (q : Perm I) := ∀ a b, q.SameCycle a b

def Ends {I : Type*} (c : I → Bool) (q : Perm I) (f : I → Bool)
    (i : I) (b : Bool) : Bool := if b = c i then f (q.symm i) else f i

def Invariant {I : Type*} (c : I → Bool) (q σ : Perm I) : Prop :=
  ∀ f : I → Bool, (∀ x, Ends c q f x false = Ends c q f (σ x) true) →
    ∀ x y, f x = f y

lemma end_eq {I : Type*} (c : I → Bool) (q : Perm I) (f : I → Bool) (x : I) :
    Ends c q f x false = Ends c q f x true ↔ f (q.symm x) = f x := by
  cases hx : c x <;> simp [Ends,hx,eq_comm]

lemma inv_base {I : Type*} [Finite I] (c : I → Bool) (q : Perm I) :
    Invariant c q 1 ↔ Flat q := by
  classical
  constructor
  · intro h a b
    let f (x : I) : Bool := decide (q.SameCycle a x)
    have hf (x : I) : f (q.symm x) = f x := by
      apply decide_eq_decide.mpr
      simpa using (orbit_step q a (q.symm x)).symm
    have := h f (fun x => (end_eq c q f x).2 (hf x)) a b
    have ha : q.SameCycle a a := Perm.SameCycle.refl q a
    simpa [f,ha] using this
  · intro h f hf a b
    apply perm_invariant q f (fun x => ?_) (h a b)
    simpa using ((end_eq c q f (q x)).1 (hf (q x))).symm

lemma swap_eqs {I : Type*} [DecidableEq I] (c : I → Bool) (q : Perm I) (f : I → Bool)
    (a b : I) (hab : a ≠ b) :
    (∀ x, Ends c q f x false = Ends c q f (swap a b x) true) ↔
    (∀ x, x ≠ a → x ≠ b → f (q.symm x) = f x) ∧
      Ends c q f a false = Ends c q f b true ∧
      Ends c q f b false = Ends c q f a true := by
  constructor
  · intro h
    refine ⟨fun x hx hy => (end_eq c q f x).1 (by simpa [swap_apply_of_ne_of_ne hx hy] using h x),
      by simpa using h a,by simpa using h b⟩
  · rintro ⟨h,ha,hb⟩ x
    by_cases hx : x = a
    · subst x; simpa using ha
    by_cases hy : x = b
    · subst x; simpa using hb
    simpa [swap_apply_of_ne_of_ne hx hy] using (end_eq c q f x).2 (h x hx hy)

lemma inv_switch_flat {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → Bool) (q : Perm I) (a b : I) (hab : a ≠ b) (hq : Flat q) :
    Invariant c q (swap a b) ↔ c a ≠ c b := by
  obtain ⟨g,hga,hgb,hgsa,hgsb,hg,hpath⟩ := arc_properties q a b hab (hq a b)
  constructor
  · intro h hc
    have he : ∀ x, Ends c q g x false = Ends c q g (swap a b x) true := by
      apply (swap_eqs c q g a b hab).2
      refine ⟨hg,?_⟩
      cases ht : c b <;> simp [Ends,hc,ht,hga,hgb,hgsa,hgsb]
    have := h g he a b
    simp [hga,hgb] at this
  · intro hc f hf x y
    obtain ⟨hn,ha,hb⟩ := (swap_eqs c q f a b hab).1 hf
    have hbb := hpath f hn
    have hs : f (q.symm a) = f a ∧ f (q.symm b) = f b := by
      cases hca : c a <;> cases hcb : c b <;>
        simp_all only [Ends,Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,
          not_true_eq_false,ite_true,ite_false] <;> grind
    apply perm_invariant q f ?_ (hq x y)
    intro z
    have H (t : I) : f (q.symm t) = f t := by
      by_cases ha' : t=a
      · simpa [ha'] using hs.1
      by_cases hb' : t=b
      · simpa [hb'] using hs.2
      exact hn t ha' hb'
    simpa using (H (q z)).symm

lemma orbitIndicator {I : Type*} (q : Perm I) (a : I) (p : Bool) :
    ∀ x, (if q.SameCycle a (q.symm x) then p else !p) =
      (if q.SameCycle a x then p else !p) := by
  intro x
  have h := orbit_step q a (q.symm x)
  simpa only [q.apply_symm_apply] using (if_congr h.symm rfl rfl :
    (if q.SameCycle a (q.symm x) then p else !p) =
      (if q.SameCycle a (q (q.symm x)) then p else !p))

lemma inv_switch_nonflat {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → Bool) (q : Perm I) (a b : I) (hab : a ≠ b) (hq : ¬Flat q) :
    Invariant c q (swap a b) ↔
      ¬q.SameCycle a b ∧ ∀ x, q.SameCycle a x ∨ q.SameCycle b x := by
  classical
  have hind (d : I) (hd : q.SameCycle d a ↔ q.SameCycle d b)
      (hi : Invariant c q (swap a b)) : ∀ x, q.SameCycle d x := by
    let f (x : I) : Bool := if q.SameCycle d x then true else false
    have hf (x : I) : f (q.symm x) = f x := by simpa [f] using orbitIndicator q d true x
    have he : f a = f b := if_congr hd rfl rfl
    have H : ∀ x, Ends c q f x false = Ends c q f (swap a b x) true := by
      apply (swap_eqs c q f a b hab).2
      exact ⟨fun x _ _ => hf x,by simp [Ends,hf,he],by simp [Ends,hf,he]⟩
    intro x
    have hd' : q.SameCycle d d := Perm.SameCycle.refl q d
    simpa [f,hd'] using hi f H d x
  constructor
  · intro hi
    have hn : ¬q.SameCycle a b := by
      intro h
      have ha : q.SameCycle a a := Perm.SameCycle.refl q a
      have H := hind a (iff_of_true ha h) hi
      exact hq (fun x y => (H x).symm.trans (H y))
    refine ⟨hn,fun x => ?_⟩
    by_contra! hx
    have H := hind x (iff_of_false (fun h => hx.1 h.symm) (fun h => hx.2 h.symm)) hi
    exact hx.1 (H a).symm
  · rintro ⟨hn,hcover⟩ f hf x y
    obtain ⟨h,ha,hb⟩ := (swap_eqs c q f a b hab).1 hf
    have he := separate_orbit q f a b hn h
    have hq' (i : I) : f (q i) = f i := by simpa using (he (q i)).symm
    have hab' : f a = f b := by simpa [Ends,he] using ha
    have H (i : I) : f a = f i := by
      rcases hcover i with h' | h'
      · exact perm_invariant q f hq' h'
      · exact hab'.trans (perm_invariant q f hq' h')
    exact (H x).symm.trans (H y)


def Labels {I : Type*} (c : I → Bool) (q : Perm I) (i : I) (b : Bool) : I :=
  if b = c i then q.symm i else i

lemma exit_label {I : Type*} (c : I → Bool) (q : Perm I) (i : I) :
    Labels c q i (!c i) = i := by cases hc : c i <;> simp [Labels,hc]

lemma enter_label {I : Type*} (c : I → Bool) (q : Perm I) (i : I) :
    Labels c q i (c i) = q.symm i := by simp [Labels]

lemma mate_exists {α β : Type*} [Fintype α] (w : α → β) (hw : paired w) :
    ∃ b : Perm α, b*b=1 ∧ (∀ x, b x ≠ x) ∧
      ∀ x y, w y = w x ↔ y=x ∨ y=b x := by
  choose y hy hwy using fiber w hw
  have hmate (x : α) : w (y x) = w x := (hwy x _).2 (Or.inr rfl)
  have hyi : Function.Involutive y := by
    intro x
    rcases (hwy (y x) x).mp (hmate x).symm with h | h
    · exact (hy x h).elim
    · exact h.symm
  exact ⟨hyi.toPerm y,Equiv.ext hyi,fun x => (hy x).symm,hwy⟩

lemma label_repr {I α : Type*} [Fintype I] [Fintype α] (e : I × Bool ≃ α)
    (w : α → I) (hw : paired w) :
    ∃ (c : I → Bool) (q l : Perm I), ∀ i b, w (e (i,b)) = l (Labels c q i b) := by
  classical
  obtain ⟨b,hb,hbn,hbw⟩ := mate_exists w hw
  let t (x : α) := e ((e.symm x).1, !(e.symm x).2)
  have ht : Function.Involutive t := by intro x; simp [t]
  let a := ht.toPerm t
  have han (x : α) : a x ≠ x := by
    intro h
    have hh := congrArg (fun x => (e.symm x).2) h
    change (e.symm (t x)).2 = (e.symm x).2 at hh
    cases h' : (e.symm x).2 <;> simp [t,h'] at hh
  obtain ⟨d,hda,hdb⟩ := bool_flip_orient a b (Equiv.ext ht) hb han hbn
  let c (i : I) := !d (e (i,false))
  let en (i : I) := e (i,c i)
  let ex (i : I) := e (i,!c i)
  have hdf (i : I) : d (e (i,true)) = !d (e (i,false)) := by
    simpa [a,t] using hda (e (i,false))
  have hen (i : I) : d (en i) = true := by
    cases h : d (e (i,false)) <;> simp [en,c,h,hdf]
  have hex (i : I) : d (ex i) = false := by
    cases h : d (e (i,false)) <;> simp [ex,c,h,hdf]
  have heni : Function.Injective en := fun i j h => congrArg Prod.fst (e.injective h)
  have hexi : Function.Injective ex := fun i j h => congrArg Prod.fst (e.injective h)
  have hr (x : α) (h : d x = true) : ∃ i, x = en i := by
    refine ⟨(e.symm x).1,?_⟩
    generalize hp : e.symm x = zx
    obtain ⟨i,k⟩ := zx
    have hxx : x = e (i,k) := by rw [← hp,e.apply_symm_apply]
    cases hk : k
    · have hc : c i = false := by simp [c,← hk,← hxx,h]
      simp [hp,en,hc,hxx,hk]
    · have hc : c i = true := by
        have hh : d (e (i,true)) = true := by simpa [hxx,hk] using h
        simpa [c,hdf] using hh
      simp [hp,en,hc,hxx,hk]
  have hq (i : I) : ∃ j, b (ex i) = en j := hr _ (by rw [hdb,hex]; rfl)
  choose qf hqf using hq
  have hqi : Function.Injective qf := by
    intro i j hij
    apply hexi
    apply b.injective
    rw [hqf,hqf,hij]
  let q := Equiv.ofBijective qf (Finite.injective_iff_bijective.mp hqi)
  let lf (i : I) := w (ex i)
  have hlf : Function.Injective lf := by
    intro i j h
    rcases (hbw (ex j) (ex i)).mp h with g | g
    · exact hexi g
    · have hg := congrArg d g
      simp [hqf,hex,hen] at hg
  let l := Equiv.ofBijective lf (Finite.injective_iff_bijective.mp hlf)
  refine ⟨c,q,l,fun i k => ?_⟩
  by_cases h : k = c i
  · subst k
    have hh : b (ex (q.symm i)) = en i := by
      rw [hqf]
      exact congrArg en (q.apply_symm_apply i)
    have hh' := (hbw (ex (q.symm i)) (en i)).2 (Or.inr hh.symm)
    simpa [en,Labels,l,lf] using hh'
  · have hh : k = !c i := by cases hk : k <;> cases hc : c i <;> simp_all
    simp [Labels,h,l,lf,ex,← hh]

lemma label_paired {I α : Type*} [Fintype I] [Fintype α] (e : I × Bool ≃ α)
    (c : I → Bool) (q : Perm I) :
    paired (fun x => Labels c q (e.symm x).1 (e.symm x).2) := by
  classical
  intro k
  have hne : e (k,!c k) ≠ e (q k,c (q k)) := by
    intro h
    have hh := e.injective h
    have hi : k = q k := congrArg Prod.fst hh
    have hb : (!c k) = c (q k) := congrArg Prod.snd hh
    rw [← hi] at hb
    cases hc : c k <;> simp [hc] at hb
  apply card_eq_two.mpr
  refine ⟨e (k,!c k),e (q k,c (q k)),hne,?_⟩
  ext x
  generalize hp : e.symm x = zx
  obtain ⟨i,b⟩ := zx
  have hx : x = e (i,b) := by rw [← hp,e.apply_symm_apply]
  simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  simp only [hp,Prod.fst,Prod.snd]
  rw [hx]
  simp only [e.injective.eq_iff]
  by_cases h : b = c i
  · subst b
    simp only [enter_label]
    constructor
    · intro he
      right
      have hi := congrArg q he
      have h' : i = q k := by simpa only [q.apply_symm_apply] using hi
      rw [h']
    · rintro (h | h)
      · have hi : i = k := congrArg Prod.fst h
        have hh : c i = !c k := congrArg Prod.snd h
        rw [hi] at hh
        cases hc : c k <;> simp [hc] at hh
      · have hi : i = q k := congrArg Prod.fst h
        rw [hi,q.symm_apply_apply]
  · have hb : b = !c i := by
      cases hb : b <;> cases hc : c i <;> simp [hb,hc] at h ⊢
    rw [hb,exit_label]
    constructor
    · rintro rfl
      exact Or.inl rfl
    · rintro (h | h)
      · exact congrArg Prod.fst h
      · have hi : i = q k := congrArg Prod.fst h
        have hh : (!c i) = c (q k) := congrArg Prod.snd h
        rw [hi] at hh
        cases hc : c (q k) <;> simp [hc] at hh

lemma cut_invariant {I α : Type*} [Fintype I] [Fintype α] [DecidableEq α]
    (e : I × Bool ≃ α) (w : α → I) (c : I → Bool) (q l σ : Perm I)
    (hl : ∀ i b, w (e (i,b)) = l (Labels c q i b)) (a : I) :
    Invariant c q σ ↔
      ∀ D : Finset α, Cut w D → (∀ i, e (i,false) ∈ D ↔ e (σ i,true) ∈ D) →
        e (a,false) ∉ D → D = ∅ := by
  classical
  constructor
  · intro h D hd he ha
    let f (i : I) := decide (e (i,!c i) ∈ D)
    have hh (i : I) (b : Bool) :
        Ends c q f i b = decide (e (i,b) ∈ D) := by
      rw [show Ends c q f i b = f (Labels c q i b) by by_cases h : b = c i <;> simp [Ends,Labels,h]]
      apply decide_eq_decide.mpr
      apply hd
      simp [hl,exit_label]
    have hf := h f (fun i => by rw [hh,hh]; exact decide_eq_decide.mpr (he i))
    have hE (i j : I) (b d : Bool) : (e (i,b) ∈ D ↔ e (j,d) ∈ D) := by
      apply decide_eq_decide.mp
      rw [← hh,← hh]
      by_cases hi : b = c i <;> by_cases hj : d = c j <;> simp only [Ends,hi,hj,if_true,if_false] <;> exact hf _ _
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    generalize hp : e.symm x = zx
    obtain ⟨i,b⟩ := zx
    have heq : x = e (i,b) := by rw [← hp,e.apply_symm_apply]
    exact ha ((hE i a b false).1 (heq ▸ hx))
  · intro h f hf i j
    let D : Finset α := univ.filter (fun x =>
      f (Labels c q (e.symm x).1 (e.symm x).2) ≠ Ends c q f a false)
    have hm (k : I) (b : Bool) :
        e (k,b) ∈ D ↔ Ends c q f k b ≠ Ends c q f a false := by
      simp only [D,mem_filter,mem_univ,true_and,e.symm_apply_apply,Prod.fst,Prod.snd]
      by_cases h : b = c k <;> simp [Ends,Labels,h]
    have hD : Cut w D := by
      intro x y hw
      generalize hx : e.symm x = zx
      obtain ⟨k,b⟩ := zx
      generalize hy : e.symm y = zy
      obtain ⟨p,d⟩ := zy
      have heq : x = e (k,b) := by rw [← hx,e.apply_symm_apply]
      have heq' : y = e (p,d) := by rw [← hy,e.apply_symm_apply]
      rw [heq,heq',hl,hl] at hw
      simp [D,hx,hy,l.injective hw]
    have he := h D hD (fun k => by rw [hm,hm,hf]) (by simp [hm])
    have H (k : I) : f k = Ends c q f a false := by
      by_contra hk
      have hu : e (k,!c k) ∈ D := (hm k _).2 (by simpa [Ends,Labels,show (!c k) ≠ c k by cases hc : c k <;> simp [hc]] using hk)
      simp [he] at hu
    exact (H i).trans (H j).symm


def Fits {α J : Type*} [DecidableEq α] (r : Perm α) (P : J → Finset α) : Prop :=
  ∀ j, (P j).card ≤ 1 ∨ ∃ x, P j = {x,r x}

def singles {α J : Type*} [Fintype α] [DecidableEq α] (P : J → Finset α) : Finset α :=
  univ.filter fun x => ∃ j, P j = {x}

def row {α J : Type*} (P : J → Finset α) (h : ∀ x, ∃! j, x ∈ P j)
    (x : α) : Finset α := P (h x).choose

lemma self_row {α J : Type*} (P : J → Finset α) (h : ∀ x, ∃! j, x ∈ P j)
    (x : α) : x ∈ row P h x := (h x).choose_spec.1

lemma row_eq {α J : Type*} {P : J → Finset α} (h : ∀ x, ∃! j, x ∈ P j)
    {x : α} {j : J} (hx : x ∈ P j) : row P h x = P j := by
  unfold row
  rw [(h x).choose_spec.2 j hx]

lemma row_cases {α J : Type*} [DecidableEq α] (r : Perm α) (P : J → Finset α)
    (hc : ∀ x, ∃! j, x ∈ P j) (hp : Fits r P) (x : α) :
    row P hc x = {x} ∨ row P hc x = {x,r x} ∨ row P hc x = {r.symm x,x} := by
  have hx := self_row P hc x
  rcases hp (hc x).choose with h | ⟨y,h⟩
  · left
    ext z
    simp only [mem_singleton]
    exact ⟨fun hz => card_le_one.mp h z hz x hx,fun hz => hz ▸ hx⟩
  · change row P hc x = {y,r y} at h
    rw [h,mem_insert,mem_singleton] at hx
    rcases hx with hx | hx
    · exact Or.inr (Or.inl (hx ▸ h))
    · right; right
      have hy : y = r.symm x := by rw [hx,r.symm_apply_apply]
      rw [h,← hy,← hx]

lemma single_row {α J : Type*} [Fintype α] [DecidableEq α] (P : J → Finset α)
    (hc : ∀ x, ∃! j, x ∈ P j) (x : α) : x ∈ singles P ↔ row P hc x = {x} := by
  simp only [singles,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨j,h⟩ => (row_eq hc (by simp [h])).trans h,fun h => ⟨_,h⟩⟩

lemma rows_unique {α J : Type*} [Fintype α] [DecidableEq α]
    (r : Perm α) (hr : Flat r) (hn : ∀ x, r x ≠ x) (hnn : ∀ x, r (r x) ≠ x)
    (P Q : J → Finset α) (hp : Fits r P) (hq : Fits r Q)
    (hpc : ∀ x, ∃! j, x ∈ P j) (hqc : ∀ x, ∃! j, x ∈ Q j)
    (hs : singles P = singles Q) (hsn : (singles P).Nonempty) :
    ∀ x, row P hpc x = row Q hqc x := by
  have pred_ne (x : α) : r x ≠ r.symm x := by
    intro he
    apply hnn x
    rw [he,r.apply_symm_apply]
  have step (A : J → Finset α) (hc : ∀ x, ∃! j, x ∈ A j) (hf : Fits r A)
      (x : α) (hx : r x ∉ singles A) :
      r (r x) ∈ row A hc (r x) ↔ r x ∉ row A hc x := by
    have hil (x y : α) (h : y ∈ row A hc x) : row A hc y = row A hc x :=
      row_eq hc h
    rcases row_cases r A hc hf (r x) with h | h | h
    · exact (hx ((single_row A hc _).2 h)).elim
    · have hmem : r (r x) ∈ row A hc (r x) := by simp [h]
      have hnmem : x ∉ row A hc (r x) := by
        rw [h,mem_insert,mem_singleton]
        exact fun h => h.elim (hn x ∘ Eq.symm) (hnn x ∘ Eq.symm)
      exact iff_of_true hmem (fun h => hnmem (by rw [hil _ _ h]; exact self_row A hc x))
    · rw [r.symm_apply_apply] at h
      have hm : x ∈ row A hc (r x) := by simp [h]
      have hnmem : r (r x) ∉ row A hc (r x) := by
        rw [h,mem_insert,mem_singleton]
        exact fun h => h.elim (hnn x) (hn (r x))
      exact iff_of_false hnmem (fun nh => nh (by rw [hil _ _ hm]; exact self_row A hc _))
  have he (x : α) : r x ∈ row P hpc x ↔ r x ∈ row Q hqc x := by
    obtain ⟨a,ha⟩ := hsn
    obtain ⟨k,rfl⟩ := (hr a x).exists_nat_pow_eq
    induction k with
    | zero =>
      simp only [pow_zero,Perm.one_apply]
      have hq' := (single_row Q hqc a).1 (hs ▸ ha)
      rw [(single_row P hpc a).mp ha,hq']
    | succ k ih =>
      rw [pow_step]
      by_cases H : r ((r ^ k) a) ∈ singles P
      · rw [(single_row P hpc _).mp H,(single_row Q hqc _).mp (hs ▸ H)]
      · rw [step P hpc hp _ H,step Q hqc hq _ (hs ▸ H),ih]
  intro x
  by_cases hx : x ∈ singles P
  · rw [(single_row P hpc _).mp hx,(single_row Q hqc _).mp (hs ▸ hx)]
  have get (A : J → Finset α) (hc : ∀ x, ∃! j, x ∈ A j) (hf : Fits r A)
      (hh : x ∉ singles A) : row A hc x =
        if r x ∈ row A hc x then {x,r x} else {r.symm x,x} := by
    rcases row_cases r A hc hf x with h | h | h
    · exact (hh ((single_row A hc _).2 h)).elim
    · simp [h]
    · simp [h,pred_ne x,hn x]
  conv_lhs => rw [get P hpc hp hx]
  conv_rhs => rw [get Q hqc hq (hs ▸ hx)]
  exact if_congr (he x) rfl rfl

lemma dist_rows {α J β : Type*} [Fintype α] [Fintype J] [Fintype β] [DecidableEq α]
    (w : α → β) (hw : paired w) (P Q : J → Finset α)
    (hpc : ∀ x, ∃! j, x ∈ P j) (hqc : ∀ x, ∃! j, x ∈ Q j)
    (he : ∀ x, row P hpc x = row Q hqc x) : Dist w P ↔ Dist w Q := by
  have H (P : J → Finset α) (hc : ∀ x, ∃! j, x ∈ P j) (D : Finset α) :
      (∀ j, (D ∩ P j).card % 2 = 0) ↔ ∀ x, (D ∩ row P hc x).card % 2 = 0 := by
    refine ⟨fun h x => h _,fun h j => ?_⟩
    by_cases e : (P j).Nonempty
    · obtain ⟨x,hx⟩ := e
      simpa only [row_eq hc hx] using h x
    · simp [not_nonempty_iff_eq_empty.mp e]
  rw [dist_iff hw hpc,dist_iff hw hqc]
  simp_rw [H P hpc,H Q hqc,he]


def tag {I : Type*} [DecidableEq I] (σ : Perm I) (a : I) (i : I) (b : Bool) :
    Option I := if b then (if σ.symm i = a then none else some (σ.symm i)) else some i

def scans {I α J : Type*} [Fintype α] [DecidableEq I] (e : I × Bool ≃ α)
    (jtag : J ≃ Option I) (σ : Perm I) (a : I) (j : J) : Finset α :=
  univ.filter fun x => tag σ a (e.symm x).1 (e.symm x).2 = jtag j

lemma scan_cases {I α J : Type*} [Fintype α] [DecidableEq I] [DecidableEq α]
    (e : I × Bool ≃ α) (v : J ≃ Option I) (σ : Perm I) (a : I) :
    (scans e v σ a (v.symm none) = {e (σ a,true)}) ∧
    (∀ i, scans e v σ a (v.symm (some i)) =
      if i=a then {e (a,false)} else {e (i,false),e (σ i,true)}) := by
  classical
  have he (x : α) (p : I × Bool) (hp : e.symm x = p) : x = e p := by
    rw [← hp,e.apply_symm_apply]
  constructor
  · ext x
    generalize hp : e.symm x = zx
    obtain ⟨i,b⟩ := zx
    cases b <;> simp [scans,hp,tag,he x _ hp,e.injective.eq_iff,apply_eq_iff_eq_symm_apply]
  · intro j
    ext x
    generalize hp : e.symm x = zx
    obtain ⟨i,b⟩ := zx
    by_cases h : j=a
    · subst j
      cases b <;> simp [scans,hp,tag,he x _ hp,e.injective.eq_iff]
    · cases b <;>
        simp [scans,hp,tag,h,he x _ hp,e.injective.eq_iff,apply_eq_iff_eq_symm_apply]
      intro hij hia
      exact h (σ.injective (hij.symm.trans hia))


lemma scans_cover {I α J : Type*} [Fintype α] [DecidableEq I]
    (e : I × Bool ≃ α) (v : J ≃ Option I) (σ : Perm I) (a : I) :
    ∀ x, ∃! j, x ∈ scans e v σ a j := by
  intro x
  let u := tag σ a (e.symm x).1 (e.symm x).2
  refine ⟨v.symm u,by simp [scans,u],fun j hj => ?_⟩
  apply v.injective
  simpa [scans,u,eq_comm] using hj

lemma scans_singles {I α J : Type*} [Fintype α] [DecidableEq I] [DecidableEq α]
    (e : I × Bool ≃ α) (v : J ≃ Option I) (σ : Perm I) (a : I) :
    singles (scans e v σ a) = {e (a,false), e (σ a,true)} := by
  classical
  obtain ⟨hn,hs⟩ := scan_cases e v σ a
  have hne (i : I) : e (i,false) ≠ e (σ i,true) := by simp [e.injective.eq_iff]
  ext x
  simp only [singles,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · rintro ⟨j,hj⟩
    have he := v.symm_apply_apply j
    cases h : v j with
    | none =>
      have ht := hn
      rw [← h,he,hj] at ht
      exact Or.inr (by simpa using ht)
    | some i =>
      have ht := hs i
      rw [← h,he,hj] at ht
      split at ht
      · exact Or.inl (by simpa using ht)
      · have hcard := congrArg Finset.card ht
        simp [hne i] at hcard
  · rintro (rfl | rfl)
    · exact ⟨_,by simpa using hs a⟩
    · exact ⟨_,hn⟩

lemma pair_mod {α : Type*} [DecidableEq α] (D : Finset α) (x y : α) (hne : x ≠ y) :
    (D ∩ {x,y}).card % 2 = 0 ↔ (x ∈ D ↔ y ∈ D) := by
  classical
  have he : D ∩ {x,y} = ({x,y} : Finset α).filter (fun z => z ∈ D) := by
    ext z; simp [and_comm]
  rw [he]
  by_cases hx : x ∈ D <;> by_cases hy : y ∈ D <;> simp [hx,hy,hne,Finset.filter_insert,Finset.filter_singleton]

lemma scans_mod {I α J : Type*} [Fintype α] [DecidableEq I] [DecidableEq α]
    (e : I × Bool ≃ α) (v : J ≃ Option I) (σ : Perm I) (a : I) (D : Finset α) :
    (∀ j, (D ∩ scans e v σ a j).card % 2 = 0) ↔
      (∀ i, e (i,false) ∈ D ↔ e (σ i,true) ∈ D) ∧ e (a,false) ∉ D := by
  classical
  obtain ⟨hn,hs⟩ := scan_cases e v σ a
  have he (x : α) : (D ∩ {x}).card % 2 = 0 ↔ x ∉ D := by
    by_cases h : x ∈ D
    · rw [show D ∩ {x} = {x} by ext z; simp +contextual [h]]
      simp [h]
    · rw [show D ∩ {x} = ∅ by ext z; simp +contextual [h]]
      simp [h]
  have hp (i : I) : e (i,false) ≠ e (σ i,true) := by simp [e.injective.eq_iff]
  constructor
  · intro h
    have ha : e (a,false) ∉ D := (he _).1 (by simpa [hs] using h (v.symm (some a)))
    have hb : e (σ a,true) ∉ D := (he _).1 (by simpa [hn] using h (v.symm none))
    refine ⟨fun i => ?_,ha⟩
    by_cases hi : i=a
    · subst i; exact iff_of_false ha hb
    · apply (pair_mod D _ _ (hp i)).1
      simpa only [hs,if_neg hi] using h (v.symm (some i))
  · rintro ⟨h,ha⟩ j
    have hj := v.symm_apply_apply j
    cases hv : v j with
    | none =>
      have hj' := hj
      rw [hv] at hj'
      rw [← hj',hn,he]
      exact fun hmem => ha ((h a).2 hmem)
    | some i =>
      rw [hv] at hj
      rw [← hj,hs]
      by_cases hi : i=a
      · simpa only [if_pos hi,he] using ha
      · simpa only [if_neg hi,pair_mod D _ _ (hp i)] using h i

lemma possible_iff_inv {I α J : Type*} [Fintype I] [Fintype α] [Fintype J]
    [DecidableEq α] [DecidableEq I]
    (r : Perm α) (hr : Flat r) (hn : ∀ x, r x ≠ x) (hnn : ∀ x, r (r x) ≠ x)
    (e : I × Bool ≃ α) (v : J ≃ Option I) (σ : Perm I) (a : I)
    (hfit : Fits r (scans e v σ a))
    (w : α → I) (hw : paired w) (c : I → Bool) (q l : Perm I)
    (hl : ∀ i b, w (e (i,b)) = l (Labels c q i b)) :
    (∃ P : J → Finset α, (Fits r P ∧ Disj P ∧ Dist w P) ∧
      singles P = {e (a,false),e (σ a,true)}) ↔ Invariant c q σ := by
  classical
  let Q := scans e v σ a
  have hQc := scans_cover e v σ a
  have hs := scans_singles e v σ a
  have hD : Dist w Q ↔ Invariant c q σ := by
    rw [dist_iff hw hQc,cut_invariant e w c q l σ hl a]
    refine forall_congr' fun D => forall_congr' fun _ => ?_
    rw [scans_mod]
    tauto
  constructor
  · rintro ⟨P,⟨hP,hdis,hd⟩,hS⟩
    have hPc := covers hw hdis hd
    have he := rows_unique r hr hn hnn P Q hP hfit hPc hQc (hS.trans hs.symm)
      (by simp [hS])
    exact hD.mp ((dist_rows w hw P Q hPc hQc he).mp hd)
  · intro h
    refine ⟨Q,⟨hfit,fun x => card_le_one.mpr ?_,hD.mpr h⟩,hs⟩
    intro j hj k hk
    simp only [mem_filter,mem_univ,true_and] at hj hk
    exact ((hQc x).choose_spec.2 j hj).trans (((hQc x).choose_spec.2 k hk).symm)


def pt (n : ℕ) [NeZero n] (k : ℕ) : Fin n := ⟨k % n,Nat.mod_lt _ (NeZero.pos n)⟩

lemma pt_val (n : ℕ) [NeZero n] (x : Fin n) : pt n x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

lemma rot_pt (n : ℕ) [NeZero n] (hn : 2 ≤ n) (k : ℕ) :
    finRotate n (pt n k) = pt n (k+1) := by
  apply Fin.ext
  rw [finRotate_apply,Fin.add_def]
  change (k % n + (1 % n)) % n = (k+1) % n
  rw [Nat.mod_eq_of_lt (by omega : 1<n),Nat.mod_add_mod]

lemma rot_pow_pt (n : ℕ) [NeZero n] (hn : 2 ≤ n) (a k : ℕ) :
    (finRotate n ^ k) (pt n a) = pt n (a+k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_step,ih,rot_pt n hn, Nat.add_assoc]

lemma flat_rot (n : ℕ) : Flat (finRotate n) := by
  intro a b
  haveI : NeZero n := a.neZero
  by_cases hn : 2 ≤ n
  · have hh (x : Fin n) : (finRotate n).SameCycle (pt n 0) x := by
      refine ⟨(x.val : ℤ),?_⟩
      rw [zpow_natCast,rot_pow_pt n hn,zero_add,pt_val]
    exact (hh a).symm.trans (hh b)
  · have he : a=b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
    subst b
    exact Perm.SameCycle.refl _ _

lemma rot_ne (n : ℕ) [NeZero n] (hn : 3 ≤ n) (x : Fin n) :
    finRotate n x ≠ x ∧ finRotate n (finRotate n x) ≠ x := by
  have hx := x.isLt
  have H (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2) : pt n (x.val+k) ≠ x := by
    intro h
    have he := congrArg Fin.val h
    change (x.val+k)%n = x.val at he
    by_cases hlt : x.val+k<n
    · rw [Nat.mod_eq_of_lt hlt] at he; omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ x.val+k),Nat.mod_eq_of_lt (by omega)] at he
      omega
  constructor
  · rw [← pt_val n x,rot_pt n (by omega),pt_val]
    exact H 1 (by omega) (by omega)
  · have h : finRotate n (finRotate n x) = pt n (x.val+2) := by
      conv_lhs => rw [← pt_val n x,rot_pt n (by omega),rot_pt n (by omega)]
    exact h ▸ H 2 (by omega) (by omega)

def locs (m : ℕ) [NeZero (2*m)] (a len : ℕ) : Finset (Fin (2*m)) :=
  univ.filter (fun z : Fin (2*m) => z.val = a % (2*m) ∨ z.val = (a+len) % (2*m))

lemma locs_pts (m : ℕ) [NeZero (2*m)] (a len : ℕ) :
    locs m a len = {pt (2*m) a,pt (2*m) (a+len)} := by
  ext x
  simp only [locs,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Fin.ext_iff]
  rfl

def tiles (m : ℕ) [NeZero (2*m)] (_hm : 0 < m) (side : Fin 2) : Fin m × Bool ≃ Fin (2*m) := by
  let f (p : Fin m × Bool) := pt (2*m) (2*p.1.val + p.2.toNat)
  have hfi : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,d⟩ h
    have hi := i.isLt
    have hj := j.isLt
    have he := congrArg Fin.val h
    change (2*i.val+b.toNat) % (2*m) = (2*j.val+d.toNat) % (2*m) at he
    have aux (bb dd : ℕ) (hb : bb ≤ 1) (hd : dd ≤ 1)
        (h : (2*i.val+bb) % (2*m) = (2*j.val+dd) % (2*m)) :
        i = j ∧ bb = dd := by
      rw [Nat.mod_eq_of_lt (by omega : 2*i.val+bb < 2*m),
        Nat.mod_eq_of_lt (by omega : 2*j.val+dd < 2*m)] at h
      exact ⟨Fin.ext (by omega),by omega⟩
    have hh := aux b.toNat d.toNat (by cases b <;> decide) (by cases d <;> decide) he
    exact Prod.ext hh.1 (by cases b <;> cases d <;> first | rfl | exact (by simpa using hh.2))
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hfi,by simp [Nat.mul_comm]⟩)
  exact e.trans ((finRotate (2*m)) ^ side.val)

lemma tiles_val (m : ℕ) [NeZero (2*m)] (hm : 2 ≤ m) (side : Fin 2) (i : Fin m) (b : Bool) :
    tiles m (by omega) side (i,b) = pt (2*m) (2*i.val + b.toNat + side.val) := by
  change ((finRotate (2*m)) ^ side.val) (pt (2*m) (2*i.val+b.toNat)) = _
  exact rot_pow_pt _ (by omega) _ _

lemma tile_adj (m : ℕ) [NeZero (2*m)] (hm : 2 ≤ m) (s : Fin 2) (i : Fin m) :
    finRotate (2*m) (tiles m (by omega) s (i,false)) = tiles m (by omega) s (i,true) := by
  rw [tiles_val m hm,tiles_val m hm,rot_pt _ (by omega)]
  congr 1
  change 2*i.val+0+s.val+1 = 2*i.val+1+s.val
  omega

lemma between_adj (m : ℕ) [NeZero (2*m)] (hm : 2 ≤ m) (s : Fin 2) (i : Fin m) :
    finRotate (2*m) (tiles m (by omega) s (i,true)) = tiles m (by omega) s (finRotate m i,false) := by
  haveI : NeZero m := i.neZero
  have hi := i.isLt
  have hv : (finRotate m i).val = (i.val+1)%m := by
    rw [← pt_val m i,rot_pt _ (by omega),pt_val]
    rfl
  rw [tiles_val m hm,tiles_val m hm,rot_pt _ (by omega)]
  apply Fin.ext
  change (2*i.val+1+s.val+1) % (2*m) =
    (2*(finRotate m i).val+0+s.val) % (2*m)
  rw [hv]
  by_cases h : i.val+1 < m
  · rw [Nat.mod_eq_of_lt h]
    congr 1
    omega
  · rw [show i.val+1=m by omega,Nat.mod_self]
    rw [show 2*i.val+1+s.val+1 = s.val+2*m by omega,Nat.add_mod_right]
    simp

lemma base_sites (m : ℕ) [NeZero (2*m)] (hm : 3 ≤ m) (s : Fin 2) :
    locs m s.val 1 = {tiles m (by omega) s (⟨0,by omega⟩,false),tiles m (by omega) s (⟨0,by omega⟩,true)} := by
  rw [locs_pts,tiles_val m (by omega),tiles_val m (by omega)]
  simp [Bool.toNat,Nat.add_comm]

lemma switch_sites (m : ℕ) [NeZero (2*m)] (hm : 3 ≤ m) (s : Fin 2) (a : Fin m) :
    locs m (2*a.val+s.val) 3 =
      {tiles m (by omega) s (a,false),tiles m (by omega) s (finRotate m a,true)} := by
  rw [locs_pts,← tile_adj m (by omega) s (finRotate m a),← between_adj m (by omega) s a,
    tiles_val m (by omega),tiles_val m (by omega),rot_pt _ (by omega),rot_pt _ (by omega)]
  congr 1
  exact congrArg (fun x : Fin (2*m) => ({x} : Finset (Fin (2*m)))) (congrArg (pt (2*m)) (by change 2*a.val+s.val+3 = 2*a.val+1+s.val+1+1; omega))

lemma base_fits (m : ℕ) [NeZero (2*m)] (hm : 2 ≤ m) (s : Fin 2) (a : Fin m) :
    Fits (finRotate (2*m)) (scans (tiles m (by omega) s) (finSuccEquiv m) 1 a) := by
  let e := tiles m (by omega) s
  let v := finSuccEquiv m
  obtain ⟨hn,hs⟩ := scan_cases e v 1 a
  intro j
  have hj := v.symm_apply_apply j
  cases hv : v j with
  | none =>
    left
    rw [hv] at hj
    rw [← hj,hn,card_singleton]
  | some i =>
    rw [hv] at hj
    rw [← hj,hs]
    by_cases hi : i=a
    · left; simp [hi]
    · right; exact ⟨e (i,false),by rw [if_neg hi,Perm.one_apply]; rw [show finRotate (2*m) (e (i,false)) = e (i,true) from tile_adj m (by omega) s i]⟩

lemma switch_fits (m : ℕ) [NeZero (2*m)] (hm : 3 ≤ m) (s : Fin 2) (a : Fin m) :
    Fits (finRotate (2*m)) (scans (tiles m (by omega) s) (finSuccEquiv m)
      (swap a (finRotate m a)) a) := by
  let e := tiles m (by omega) s
  let v := finSuccEquiv m
  let b := finRotate m a
  haveI : NeZero m := a.neZero
  have hba : b ≠ a := (rot_ne m hm a).1
  let σ := swap a b
  obtain ⟨hn,hs⟩ := scan_cases e v σ a
  intro j
  have hj := v.symm_apply_apply j
  cases hv : v j with
  | none =>
    left
    rw [hv] at hj
    rw [← hj,hn,card_singleton]
  | some i =>
    change (scans e v σ a j).card ≤ 1 ∨ ∃ x, scans e v σ a j = {x,finRotate (2*m) x}
    rw [hv] at hj
    rw [← hj,hs]
    by_cases hi : i=a
    · left; simp [hi]
    · right
      by_cases he : i=b
      · subst i
        refine ⟨e (a,true),?_⟩
        rw [if_neg hi,show σ b=a from swap_apply_right _ _,show finRotate (2*m) (e (a,true)) = e (b,false) from between_adj m (by omega) s a,Finset.pair_comm]
      · exact ⟨e (i,false),by rw [if_neg hi,show σ i=i from swap_apply_of_ne_of_ne hi he,show finRotate (2*m) (e (i,false)) = e (i,true) from tile_adj m (by omega) s i]⟩


lemma cyclic_even {I : Type*} [Fintype I] (r : Perm I) (c : I → Bool) :
    (univ.filter fun x => c x ≠ c (r x)).card % 2 = 0 := by
  classical
  let g (x : I) : ℕ := if c x then 1 else 0
  have hsum : ∑ i, g (r i) = ∑ i, g i := sum_equiv r (by simp) (by simp)
  have he : Even (∑ i, (g i + g (r i))) := by
    rw [sum_add_distrib,hsum]
    exact ⟨_,rfl⟩
  rw [even_sum_iff_even_card_odd _ _,Nat.even_iff] at he
  convert he using 3
  ext i
  simp only [mem_filter,mem_univ,true_and]
  cases h1 : c i <;> cases h2 : c (r i) <;> simp [g,h1,h2,Nat.odd_iff]

lemma color_exists (m : ℕ) (hm : 3 ≤ m) (T : Finset (Fin m)) (hT : T.card % 2 = 0) :
    ∃ c : Fin m → Bool, ∀ i, c i ≠ c (finRotate m i) ↔ i ∈ T := by
  classical
  let F (k : ℕ) := T.filter fun i => i.val < k
  let c (i : Fin m) := decide ((F i.val).card % 2 = 1)
  refine ⟨c,fun i => ?_⟩
  haveI : NeZero m := i.neZero
  have hil := i.isLt
  have hs : (F (i.val+1)).card = (F i.val).card + if i ∈ T then 1 else 0 := by
    by_cases hi : i ∈ T
    · have hset : F (i.val+1) = insert i (F i.val) := by
        ext j
        simp only [F,mem_filter,mem_insert]
        constructor
        · rintro ⟨hj,hlt⟩
          by_cases h : j.val < i.val
          · exact Or.inr ⟨hj,h⟩
          · exact Or.inl (Fin.ext (by omega))
        · rintro (rfl | ⟨hj,hlt⟩)
          · exact ⟨hi,by omega⟩
          · exact ⟨hj,by omega⟩
      rw [hset,card_insert_of_notMem (by simp [F]),if_pos hi]
    · have hset : F (i.val+1) = F i.val := by
        ext j
        simp only [F,mem_filter]
        by_cases hj : j=i
        · simp [hj,hi]
        · have hn : j.val ≠ i.val := fun h => hj (Fin.ext h)
          exact ⟨fun ⟨ht,hl⟩ => ⟨ht,by omega⟩,fun ⟨ht,hl⟩ => ⟨ht,by omega⟩⟩
      simp [hset,hi]
  have hr : (finRotate m i).val = (i.val+1)%m := by
    have h := congrArg Fin.val (rot_pt m (by omega) i.val)
    exact (by simpa only [pt_val] using h : (finRotate m i).val = (pt m (i.val+1)).val)
  have hwrap : (F (finRotate m i).val).card % 2 = (F (i.val+1)).card % 2 := by
    rw [hr]
    by_cases hh : i.val+1<m
    · rw [Nat.mod_eq_of_lt hh]
    · rw [show i.val+1=m by omega,Nat.mod_self]
      have h0 : F 0 = ∅ := by simp [F]
      have hfm : F m = T := by ext j; simp [F,j.isLt]
      simp [h0,hfm,hT]
  simp only [c,ne_eq,decide_eq_decide,hwrap,hs]
  by_cases hi : i ∈ T <;> simp [hi] <;> omega

lemma cycle_transfer {I K : Type*} [Finite I] [Finite K] (e : I ≃ K)
    (p : Perm I) (q : Perm K) (h : ∀ x, e (p x) = q (e x)) (x y : I) :
    p.SameCycle x y ↔ q.SameCycle (e x) (e y) := by
  have hp (k : ℕ) : e ((p^k) x) = (q^k) (e x) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_step,pow_step,h,ih]
  constructor
  · intro hc
    obtain ⟨k,hk⟩ := hc.exists_nat_pow_eq
    exact ⟨k,by rw [zpow_natCast,← hp,hk]⟩
  · intro hc
    obtain ⟨k,hk⟩ := hc.exists_nat_pow_eq
    exact ⟨k,by rw [zpow_natCast]; exact e.injective ((hp k).trans hk)⟩

def tour (I : Type*) [Fintype I] : Perm I :=
  (Fintype.equivFin I).permCongr.symm (finRotate (Fintype.card I))

lemma tour_flat (I : Type*) [Fintype I] : Flat (tour I) := by
  intro i j
  apply (cycle_transfer (Fintype.equivFin I) (tour I) (finRotate (Fintype.card I))
    (fun x => by simp only [tour,Equiv.permCongr_symm_apply,apply_symm_apply]) i j).2
  exact flat_rot _ _ _

lemma color_tours {I : Type*} [Fintype I] (c : I → Bool) :
    ∃ q : Perm I, ∀ a b, q.SameCycle a b ↔ c a = c b := by
  classical
  let e : I ≃ Σ b : Bool, {i // c i = b} :=
    ⟨fun i => ⟨c i,⟨i,rfl⟩⟩,fun x => x.2.val,fun _ => rfl,
      by rintro ⟨b,⟨i,hi⟩⟩; subst b; rfl⟩
  let k (b : Bool) : Perm {i // c i = b} := tour _
  let p : Perm (Σ b : Bool, {i // c i = b}) := Equiv.sigmaCongrRight k
  let q := e.permCongr.symm p
  refine ⟨q,fun a b => ?_⟩
  rw [cycle_transfer e q p (fun x => by simp [q,Equiv.permCongr_symm_apply])]
  have hk (d : Bool) (x : {i // c i=d}) (n : ℕ) :
      (p ^ n) ⟨d,x⟩ = ⟨d,(k d ^ n) x⟩ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_step,ih,pow_step]; rfl
  constructor
  · intro h
    obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    have he := congrArg Sigma.fst ((hk (c a) ⟨a,rfl⟩ n).symm.trans hn)
    exact he
  · intro h
    change p.SameCycle (⟨c a,⟨a,rfl⟩⟩) (⟨c b,⟨b,rfl⟩⟩)
    have sigma_eq (u v : Bool) (huv : u=v) (x : {i // c i=u}) (y : {i // c i=v})
        (hxy : x.val=y.val) : (⟨u,x⟩ : Σ d : Bool, {i // c i=d}) = ⟨v,y⟩ := by
      subst v
      exact congrArg (Sigma.mk u) (Subtype.ext hxy)
    have hb := sigma_eq (c b) (c a) h.symm ⟨b,rfl⟩ ⟨b,h.symm⟩ rfl
    rw [hb]
    obtain ⟨n,hn⟩ := (tour_flat {i // c i=c a} ⟨a,rfl⟩ ⟨b,h.symm⟩).exists_nat_pow_eq
    exact ⟨n,by rw [zpow_natCast,hk]; exact congrArg (Sigma.mk (c a)) hn⟩

lemma bool_cover (a b x : Bool) (h : a ≠ b) : a = x ∨ b = x := by
  cases a <;> cases b <;> cases x <;> simp_all

lemma switch_pattern (m : ℕ) (hm : 3 ≤ m) (flag : Bool) (T : Finset (Fin m)) :
    (∃ (c : Fin m → Bool) (q : Perm (Fin m)), (Flat q ↔ flag=true) ∧
      ∀ i, Invariant c q (swap i (finRotate m i)) ↔ i ∈ T) ↔ T.card % 2 = 0 := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  let r := finRotate m
  have hn (i : Fin m) : i ≠ r i := (rot_ne m hm i).1.symm
  constructor
  · rintro ⟨c,q,hq,hT⟩
    by_cases h : Flat q
    · have he : T = univ.filter (fun i => c i ≠ c (r i)) := by
        ext i
        exact (hT i).symm.trans ((inv_switch_flat c q i (r i) (hn i) h).trans (by simp))
      rw [he]
      exact cyclic_even r c
    · by_cases ht : T.Nonempty
      · obtain ⟨a,ha⟩ := ht
        obtain ⟨hb,hcov⟩ := (inv_switch_nonflat c q a (r a) (hn a) h).mp ((hT a).mpr ha)
        let d (i : Fin m) := decide (q.SameCycle a i)
        have hc (i j : Fin m) : q.SameCycle i j ↔ d i = d j := by
          simp only [d,decide_eq_decide]
          refine ⟨fun h' => ⟨fun hi => hi.trans h',fun hj => hj.trans h'.symm⟩,?_⟩
          intro he
          rcases hcov i with hi | hi
          · exact hi.symm.trans (he.mp hi)
          · have hn' : ¬q.SameCycle a i := fun hh => hb (hh.trans hi.symm)
            rcases hcov j with hj | hj
            · exact (hn' (he.mpr hj)).elim
            · exact hi.symm.trans hj
        have hd (i : Fin m) :
            Invariant c q (swap i (r i)) ↔ d i ≠ d (r i) := by
          rw [inv_switch_nonflat c q i (r i) (hn i) h,hc]
          exact ⟨And.left,fun hn' => ⟨hn',fun x => by
            simp only [hc]
            exact bool_cover (d i) (d (r i)) (d x) hn'⟩⟩
        have he : T = univ.filter (fun i => d i ≠ d (r i)) := by
          ext i
          exact (hT i).symm.trans ((hd i).trans (by simp))
        rw [he]
        exact cyclic_even r d
      · simp [not_nonempty_iff_eq_empty.mp ht]
  · intro hT
    obtain ⟨c,hc⟩ := color_exists m hm T hT
    cases flag with
    | true =>
      refine ⟨c,tour _,iff_of_true (tour_flat _) rfl,fun i => ?_⟩
      exact (inv_switch_flat c _ i (r i) (hn i) (tour_flat _)).trans (hc i)
    | false =>
      by_cases ht : T.Nonempty
      · obtain ⟨a,ha⟩ := ht
        obtain ⟨q,hq⟩ := color_tours c
        have hnq : ¬Flat q := fun h => (hc a).mpr ha ((hq _ _).mp (h a (r a)))
        refine ⟨c,q,iff_of_false hnq (by decide),fun i => ?_⟩
        rw [inv_switch_nonflat c q i (r i) (hn i) hnq]
        simp only [hq]
        exact ⟨fun h => (hc i).mp h.1,fun h => ⟨(hc i).mpr h,
          fun x => bool_cover _ _ _ ((hc i).mpr h)⟩⟩
      · have he : T=∅ := not_nonempty_iff_eq_empty.mp ht
        have hcy (x y : Fin m) : (1 : Perm (Fin m)).SameCycle x y ↔ x=y := by
          constructor
          · rintro ⟨k,hk⟩; simpa using hk
          · rintro rfl; exact Perm.SameCycle.refl _ _
        have hnq : ¬Flat (1 : Perm (Fin m)) := fun h =>
          hn ⟨0,by omega⟩ ((hcy _ _).mp (h _ (r ⟨0,by omega⟩)))
        refine ⟨c,1,iff_of_false hnq (by decide),fun i => ?_⟩
        rw [inv_switch_nonflat c 1 i (r i) (hn i) hnq,he]
        simp only [notMem_empty,iff_false]
        rintro ⟨_,h⟩
        rcases h (r (r i)) with h' | h'
        · exact (rot_ne m hm i).2 ((hcy _ _).mp h').symm
        · exact (rot_ne m hm (r i)).1 ((hcy _ _).mp h').symm


def GeoPossible (m : ℕ) (w : Fin (2*m) → Fin m) (S : Finset (Fin (2*m))) : Prop :=
  ∃ P : Fin (m+1) → Finset (Fin (2*m)),
    ((∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (2*m),
        y.val = (x.val+1) % (2*m) ∧ P j = {x,y}) ∧ Disj P ∧ Dist w P) ∧
      singles P = S

lemma geo_inv (m : ℕ) [NeZero (2*m)] (hm : 2 ≤ m) (s : Fin 2)
    (w : Fin (2*m) → Fin m) (hw : paired w)
    (c : Fin m → Bool) (q l σ : Perm (Fin m)) (a : Fin m)
    (hl : ∀ i b, w (tiles m (by omega) s (i,b)) = l (Labels c q i b))
    (hfit : Fits (finRotate (2*m)) (scans (tiles m (by omega) s) (finSuccEquiv m) σ a)) :
    GeoPossible m w {tiles m (by omega) s (a,false),tiles m (by omega) s (σ a,true)} ↔
      Invariant c q σ := by
  have hs (x y : Fin (2*m)) : y.val = (x.val+1)%(2*m) ↔ y=finRotate (2*m) x := by
    have h : finRotate (2*m) x = pt (2*m) (x.val+1) := by
      conv_lhs => rw [← pt_val (2*m) x,rot_pt _ (by omega)]
    rw [h,Fin.ext_iff]
    rfl
  have hshape (P : Fin (m+1) → Finset (Fin (2*m))) :
      (∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (2*m),
        y.val = (x.val+1)%(2*m) ∧ P j = {x,y}) ↔ Fits (finRotate (2*m)) P := by
    simp only [Fits,hs,exists_eq_left]
  unfold GeoPossible
  simp only [hshape]
  exact possible_iff_inv _ (flat_rot _) (fun x => (rot_ne _ (by omega) x).1)
    (fun x => (rot_ne _ (by omega) x).2) _ _ σ a hfit w hw c q l hl

lemma geo_base_at (m : ℕ) [NeZero (2*m)] (hm : 2 ≤ m) (s : Fin 2)
    (w : Fin (2*m) → Fin m) (hw : paired w)
    (c : Fin m → Bool) (q l : Perm (Fin m))
    (hl : ∀ i b, w (tiles m (by omega) s (i,b)) = l (Labels c q i b)) (i : Fin m) :
    GeoPossible m w {tiles m (by omega) s (i,false),tiles m (by omega) s (i,true)} ↔ Flat q := by
  exact (geo_inv m hm s w hw c q l 1 i hl (base_fits m hm s i)).trans (inv_base c q)

lemma geo_switch (m : ℕ) [NeZero (2*m)] (hm : 3 ≤ m) (s : Fin 2)
    (w : Fin (2*m) → Fin m) (hw : paired w)
    (c : Fin m → Bool) (q l : Perm (Fin m))
    (hl : ∀ i b, w (tiles m (by omega) s (i,b)) = l (Labels c q i b)) (i : Fin m) :
    GeoPossible m w (locs m (2*i.val+s.val) 3) ↔ Invariant c q (swap i (finRotate m i)) := by
  rw [switch_sites m hm s]
  simpa only [swap_apply_left] using geo_inv m (by omega) s w hw c q l
    (swap i (finRotate m i)) i hl (switch_fits m hm s i)

abbrev Coord (m : ℕ) := Fin m × Fin m

def endpoints {m : ℕ} (ij : Coord m) : Finset (Fin (2*m)) :=
  univ.filter (fun z => z.val = 2*ij.1.val ∨ z.val = 2*ij.2.val+1)

def response {m : ℕ} (w : Fin (2*m) → Fin m) (ij : Coord m) : ℤ :=
  if GeoPossible m w (endpoints ij) then 1 else 0

def diagonal (m d : ℕ) : Finset (Coord m) :=
  univ.filter (fun ij => ij.2.val = (ij.1.val+d) % m)

def Admissible {m : ℕ} (v : Coord m → ℤ) : Prop :=
  (∀ d ∈ ({0,m-1} : Finset Nat), ∀ i ∈ diagonal m d, ∀ j ∈ diagonal m d, v i = v j) ∧
  (3 ≤ m → ∀ d ∈ ({1,m-2} : Finset Nat), Even (∑ i ∈ diagonal m d, v i))

lemma rotate_val {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (finRotate m i).val = (i.val+1)%m := by
  letI : NeZero m := i.neZero
  have he : finRotate m i = pt m (i.val+1) := by
    conv_lhs => rw [← pt_val m i,rot_pt _ hm]
  rw [he]
  rfl

lemma diagonal_eq {m : ℕ} (hm : 2 ≤ m) (i j : Fin m) :
    (i,j) ∈ diagonal m 0 ↔ j = i := by
  simp [diagonal, Nat.mod_eq_of_lt i.isLt, Fin.ext_iff]

lemma diagonal_prev {m : ℕ} (hm : 2 ≤ m) (i j : Fin m) :
    (i,j) ∈ diagonal m (m-1) ↔ i = finRotate m j := by
  simp only [diagonal, Finset.mem_filter, Finset.mem_univ, true_and, rotate_val hm,
    Fin.ext_iff]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val = 0
  · rw [h,Nat.zero_add,Nat.mod_eq_of_lt (by omega : m-1 < m)]
    by_cases hj' : j.val+1=m
    · rw [hj',Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : j.val+1<m)]
      omega
  · rw [show i.val+(m-1)=i.val-1+m by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.val-1<m)]
    by_cases hj' : j.val+1=m
    · rw [hj',Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : j.val+1<m)]
      omega

lemma endpoints_pts {m : ℕ} [NeZero (2*m)] (i j : Fin m) :
    endpoints (i,j) = {pt (2*m) (2*i.val),pt (2*m) (2*j.val+1)} := by
  ext z
  simp only [endpoints,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  rw [Fin.ext_iff (b := pt _ _),Fin.ext_iff (b := pt _ _)]
  change _ ↔ z.val = (2*i.val)%(2*m) ∨ z.val = (2*j.val+1)%(2*m)
  rw [Nat.mod_eq_of_lt (by have := i.isLt; omega),
    Nat.mod_eq_of_lt (by have := j.isLt; omega)]

lemma endpoints_base_zero {m : ℕ} [NeZero (2*m)] (hm : 2 ≤ m) (i : Fin m) :
    endpoints (i,i) = {tiles m (by omega) 0 (i,false), tiles m (by omega) 0 (i,true)} := by
  rw [endpoints_pts,tiles_val m hm,tiles_val m hm]
  rfl

lemma endpoints_base_one {m : ℕ} [NeZero (2*m)] (hm : 2 ≤ m) (i : Fin m) :
    endpoints (finRotate m i,i) =
      {tiles m (by omega) 1 (i,false), tiles m (by omega) 1 (i,true)} := by
  rw [endpoints_pts,tiles_val m hm,tiles_val m hm,Finset.pair_comm]
  congr 1
  exact congrArg (fun z : Fin (2*m) => ({z} : Finset (Fin (2*m)))) (Fin.ext (by
    change (2*(finRotate m i).val)%(2*m) = (2*i.val+2)%(2*m)
    rw [Nat.mod_eq_of_lt (by have := (finRotate m i).isLt; omega), rotate_val hm]
    have hi := i.isLt
    by_cases h : i.val+1 < m
    · rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega : 2*i.val+2 < 2*m)]
      omega
    · rw [show i.val+1=m by omega,Nat.mod_self,show 2*i.val+2=2*m by omega,Nat.mod_self]
      ))

lemma endpoints_switch_zero {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) (i : Fin m) :
    endpoints (i,finRotate m i) = locs m (2*i.val) 3 := by
  rw [locs_pts,endpoints_pts]
  congr 1
  exact congrArg (fun z : Fin (2*m) => ({z} : Finset (Fin (2*m)))) (Fin.ext (by
    change (2*(finRotate m i).val+1)%(2*m) = (2*i.val+3)%(2*m)
    rw [Nat.mod_eq_of_lt (by have := (finRotate m i).isLt; omega), rotate_val (by omega)]
    have hi := i.isLt
    by_cases h : i.val+1 < m
    · rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega : 2*i.val+3 < 2*m)]
      omega
    · rw [show i.val+1=m by omega,Nat.mod_self,show 2*i.val+3=1+2*m by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 1 < 2*m)]
      ))

lemma endpoints_switch_one {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) (i : Fin m) :
    endpoints (finRotate m (finRotate m i),i) = locs m (2*i.val+1) 3 := by
  rw [locs_pts,endpoints_pts,Finset.pair_comm]
  congr 1
  exact congrArg (fun z : Fin (2*m) => ({z} : Finset (Fin (2*m)))) (Fin.ext (by
    change (2*(finRotate m (finRotate m i)).val)%(2*m) = (2*i.val+1+3)%(2*m)
    rw [Nat.mod_eq_of_lt (by have := (finRotate m (finRotate m i)).isLt; omega),
      rotate_val (by omega), rotate_val (by omega), Nat.mod_add_mod]
    have hi := i.isLt
    by_cases h : i.val+2 < m
    · rw [show i.val+1+1=i.val+2 by omega,Nat.mod_eq_of_lt h,
        Nat.mod_eq_of_lt (by omega : 2*i.val+1+3 < 2*m)]
      omega
    · have he : i.val+2-m < m := by omega
      rw [show i.val+1+1=(i.val+2-m)+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt he,
        show 2*i.val+1+3=2*(i.val+2-m)+2*m by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : 2*(i.val+2-m)<2*m)]))

lemma diagonal_switch_zero {m : ℕ} (hm : 3 ≤ m) :
    diagonal m 1 = univ.map
      ⟨fun i : Fin m => (i,finRotate m i), fun _ _ h => congrArg Prod.fst h⟩ := by
  ext ⟨i,j⟩
  rw [mem_map]
  simp only [diagonal,mem_filter,mem_univ,true_and]
  change (j.val = (i.val+1)%m) ↔ ∃ a : Fin m, (a,finRotate m a) = (i,j)
  rw [← rotate_val (by omega : 2 ≤ m)]
  constructor
  · intro h
    exact ⟨i,Prod.ext rfl (Fin.ext h.symm)⟩
  · rintro ⟨a,h⟩
    have ha : a=i := congrArg Prod.fst h
    subst a
    exact congrArg Fin.val (congrArg Prod.snd h).symm
lemma diagonal_switch_one {m : ℕ} (hm : 3 ≤ m) :
    diagonal m (m-2) = univ.map
      ⟨fun i : Fin m => (finRotate m (finRotate m i),i), fun _ _ h => congrArg Prod.snd h⟩ := by
  ext ⟨i,j⟩
  rw [mem_map]
  simp only [diagonal,mem_filter,mem_univ,true_and]
  change (j.val = (i.val + (m-2)) % m) ↔
    ∃ a : Fin m, (finRotate m (finRotate m a),a) = (i,j)
  rw [show (∃ a : Fin m, (finRotate m (finRotate m a),a) = (i,j)) ↔
      finRotate m (finRotate m j) = i by
    constructor
    · rintro ⟨a,h⟩
      have ha : a=j := congrArg Prod.snd h
      subst a
      exact congrArg Prod.fst h
    · intro h
      exact ⟨j,Prod.ext h rfl⟩]
  simp only [Fin.ext_iff,rotate_val (by omega : 2 ≤ m),Nat.mod_add_mod]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val < 2
  · rw [Nat.mod_eq_of_lt (by omega : i.val+(m-2)<m)]
    constructor
    · intro h'
      rw [show j.val+1+1=i.val+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
    · intro h'
      by_cases h'' : j.val+2 < m
      · rw [Nat.mod_eq_of_lt (by omega : j.val+1+1<m)] at h'
        omega
      · rw [show j.val+1+1=j.val+2-m+m by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : j.val+2-m<m)] at h'
        omega
  · rw [show i.val+(m-2)=i.val-2+m by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.val-2<m)]
    constructor
    · intro h'
      rw [Nat.mod_eq_of_lt (by omega : j.val+1+1<m)]
      omega
    · intro h'
      by_cases h'' : j.val+2 < m
      · rw [Nat.mod_eq_of_lt (by omega : j.val+1+1<m)] at h'
        omega
      · rw [show j.val+1+1=j.val+2-m+m by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : j.val+2-m<m)] at h'
        omega

lemma response_even {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) (s : Fin 2)
    (w : Fin (2*m) → Fin m) (hw : paired w) :
    Even (∑ i : Fin m, if GeoPossible m w (locs m (2*i.val+s.val) 3) then (1 : ℤ) else 0) := by
  obtain ⟨c,q,l,hl⟩ := label_repr (tiles m (by omega) s) w hw
  let T := univ.filter (fun i : Fin m => GeoPossible m w (locs m (2*i.val+s.val) 3))
  have hT : T.card % 2 = 0 := (switch_pattern m hm (decide (Flat q)) T).1
    ⟨c,q,by simp,fun i => (geo_switch m hm s w hw c q l hl i).symm.trans (by simp [T])⟩
  have hcount : (T.card : ℤ) = ∑ i : Fin m, if GeoPossible m w (locs m (2*i.val+s.val) 3) then 1 else 0 := by
    rw [Finset.card_filter]
    push_cast
    apply sum_congr rfl
    intro i hi
    split <;> rfl
  rw [← hcount]
  exact_mod_cast (Nat.even_iff.mpr hT)

lemma response_admissible {m : ℕ} (hm : 0 < m) (w : Fin (2*m) → Fin m)
    (hw : paired w) : Admissible (response w) := by
  letI : NeZero (2*m) := ⟨by omega⟩
  by_cases h : m = 1
  · subst m
    constructor
    · intros
      congr 1
      exact Subsingleton.elim _ _
    · omega
  have h₂ : 2 ≤ m := by omega
  constructor
  · intro d hd ⟨i,j⟩ hij ⟨k,l⟩ hkl
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl
    · obtain rfl := (diagonal_eq h₂ i j).1 hij
      obtain rfl := (diagonal_eq h₂ k l).1 hkl
      obtain ⟨c,q,p,hp⟩ := label_repr (tiles m (by omega) 0) w hw
      simp only [response,endpoints_base_zero h₂,geo_base_at m h₂ 0 w hw c q p hp]
    · obtain rfl := (diagonal_prev h₂ i j).1 hij
      obtain rfl := (diagonal_prev h₂ k l).1 hkl
      obtain ⟨c,q,p,hp⟩ := label_repr (tiles m (by omega) 1) w hw
      simp only [response,endpoints_base_one h₂,geo_base_at m h₂ 1 w hw c q p hp]
  · intro h₃ d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl
    · rw [diagonal_switch_zero h₃,sum_map]
      change Even (∑ i : Fin m, response w (i,finRotate m i))
      simpa only [response,endpoints_switch_zero h₃,
        Fin.val_zero,Nat.add_zero] using response_even h₃ 0 w hw
    · rw [diagonal_switch_one h₃,sum_map]
      change Even (∑ i : Fin m, response w (finRotate m (finRotate m i),i))
      simpa only [response,endpoints_switch_one h₃,
        Fin.val_one] using response_even h₃ 1 w hw

def starVector {I : Type*} (a b c : I) (k i : I) : ℤ :=
  if k=a then (if i=b ∨ i=c then 1 else 0) else (if i=a ∨ i=k then 1 else 0)

lemma star_sum {I : Type*} [Fintype I] (a b c : I) (u : I → ℤ) (i : I) :
    (∑ k, u k * starVector a b c k i) =
      (if i=b ∨ i=c then u a else 0) +
      (if i=a then ∑ k ∈ univ.erase a, u k else u i) := by
  classical
  rw [← sum_erase_add _ _ (mem_univ a)]
  by_cases hi : i=a
  · subst i
    have h : (∑ k ∈ univ.erase a, u k * starVector a b c k a) =
        ∑ k ∈ univ.erase a, u k := by
      apply sum_congr rfl
      intro k hk
      simp [starVector,(mem_erase.mp hk).1]
    rw [h]
    by_cases hbc : a=b ∨ a=c <;> simp [starVector,hbc,add_comm]
  · have h : (∑ k ∈ univ.erase a, u k * starVector a b c k i) = u i := by
      rw [sum_eq_single i]
      · simp [starVector,hi]
      · intro k hk hki
        simp [starVector,(mem_erase.mp hk).1,hi,Ne.symm hki]
      · simp [hi]
    rw [h]
    by_cases hbc : i=b ∨ i=c <;> simp [starVector,hi,hbc,add_comm]

lemma star_even_of_rep {I : Type*} [Fintype I] (a b c : I)
  (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (v u : I → ℤ)
  (hs : ∀ i, v i = ∑ k, u k * starVector a b c k i) : Even (∑ i, v i) := by
  classical
  refine ⟨v a+u a,?_⟩
  have he (i : I) (hi : i ∈ univ.erase a) :
      v i = (if i=b ∨ i=c then u a else 0) + u i := by
    rw [hs i,star_sum]
    simp [(mem_erase.mp hi).1]
  have ha : v a = ∑ i ∈ univ.erase a, u i := by
    rw [hs a,star_sum]
    simp [hab,hac]
  have ht : (∑ i ∈ univ.erase a, if i=b ∨ i=c then u a else 0) = u a + u a := by
    have hh (i : I) : (if i=b ∨ i=c then u a else 0) =
        (if i=b then u a else 0) + (if i=c then u a else 0) := by
      by_cases h₁ : i=b <;> by_cases h₂ : i=c <;> simp_all
    simp_rw [hh]
    rw [sum_add_distrib]
    rw [sum_eq_single b,sum_eq_single c]
    · simp
    · intro i _ hi
      simp [hi]
    · simp [Ne.symm hac]
    · intro i _ hi
      simp [hi]
    · simp [Ne.symm hab]
  rw [← sum_erase_add _ _ (mem_univ a),sum_congr rfl he,sum_add_distrib,ht,← ha]
  ring

lemma star_basis {I : Type*} [Fintype I] (a b c : I)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (v : I → ℤ) :
    Even (∑ i, v i) ↔ ∃! u : I → ℤ, ∀ i, v i = ∑ k, u k * starVector a b c k i := by
  classical
  have hsum (u : I → ℤ) (hs : ∀ i, v i = ∑ k, u k * starVector a b c k i) :
      ∑ i, v i = 2 * (v a + u a) := by
    have he (i : I) (hi : i ∈ univ.erase a) :
        v i = (if i=b ∨ i=c then u a else 0) + u i := by
      rw [hs i,star_sum]
      simp [(mem_erase.mp hi).1]
    have ha : v a = ∑ i ∈ univ.erase a, u i := by
      rw [hs a,star_sum]
      simp [hab,hac]
    have ht : (∑ i ∈ univ.erase a, if i=b ∨ i=c then u a else 0) = u a + u a := by
      have hh (i : I) : (if i=b ∨ i=c then u a else 0) =
          (if i=b then u a else 0) + (if i=c then u a else 0) := by
        by_cases h₁ : i=b <;> by_cases h₂ : i=c <;> simp_all
      simp_rw [hh]
      rw [sum_add_distrib]
      rw [sum_eq_single b,sum_eq_single c]
      · simp
      · intro i _ hi
        simp [hi]
      · simp [Ne.symm hac]
      · intro i _ hi
        simp [hi]
      · simp [Ne.symm hab]
    rw [← sum_erase_add _ _ (mem_univ a),sum_congr rfl he,sum_add_distrib,ht,← ha]
    ring
  constructor
  · rintro ⟨t,ht⟩
    let u (i : I) := if i=a then t-v a else v i - (if i=b ∨ i=c then t-v a else 0)
    have hu : ∀ i, v i = ∑ k, u k * starVector a b c k i := by
      intro i
      rw [star_sum]
      by_cases hi : i=a
      · subst i
        have ht' : (∑ k ∈ univ.erase a, if k=b ∨ k=c then t-v a else 0) =
            (t-v a)+(t-v a) := by
          have hb : b ∈ (univ : Finset I).erase a := by simp [Ne.symm hab]
          have hc : c ∈ (univ : Finset I).erase a := by simp [Ne.symm hac]
          rw [← sum_filter]
          have hfilter : ((univ : Finset I).erase a).filter (fun k => k=b ∨ k=c) = {b,c} := by
            ext k
            simp only [mem_filter,mem_insert,mem_singleton]
            exact ⟨And.right,fun h => ⟨h.elim (fun H => H ▸ hb) (fun H => H ▸ hc),h⟩⟩
          rw [hfilter,sum_pair hbc]
        have hu' : (∑ k ∈ univ.erase a, u k) =
            (∑ k ∈ univ.erase a, v k) - ((t-v a)+(t-v a)) := by
          trans ∑ k ∈ univ.erase a, (v k - (if k=b ∨ k=c then t-v a else 0))
          · apply sum_congr rfl
            intro k hk
            simp [u,(mem_erase.mp hk).1]
          · rw [sum_sub_distrib,ht']
        rw [← sum_erase_add _ _ (mem_univ a)] at ht
        simp only [hab,hac,or_self,if_false,if_true,zero_add]
        rw [hu']
        omega
      · simp [u,hi]
    refine ⟨u,hu,fun u' hu' => ?_⟩
    have ha : u' a = u a := by
      have h := hsum u' hu'
      simp only [u,if_pos rfl]
      omega
    funext i
    by_cases hi : i=a
    · simpa [hi] using ha
    · have h₁ := hu' i
      have h₂ := hu i
      rw [star_sum] at h₁ h₂
      simpa [hi,ha] using h₁.symm.trans h₂
  · rintro ⟨u,hu,_⟩
    refine ⟨v a+u a,?_⟩
    rw [hsum u hu,two_mul]

def scanPermutation {m : ℕ} [NeZero m] (a b : Fin m) : Perm (Fin m) :=
  (Equiv.addRight a).permCongr ((b-a).cycleRange.symm)

lemma cycleRange_symm_shape {m : ℕ} [NeZero m] (b x : Fin m) (hx : x ≠ 0) :
    b.cycleRange.symm x = x ∨ b.cycleRange.symm x = (finRotate m).symm x := by
  by_cases h : b < x
  · exact Or.inl (b.cycleRange.symm_apply_eq.mpr (Fin.cycleRange_of_gt h).symm)
  · right
    apply b.cycleRange.symm_apply_eq.mpr
    have hval := coe_finRotate_symm_of_ne_zero hx
    have hx' : ((finRotate m).symm x).val < b.val := by
      have hh : x.val ≤ b.val := le_of_not_gt h
      have hp : 0 < x.val := by
        by_contra! hn
        exact hx (Fin.ext (by simpa using hn))
      omega
    apply Fin.ext
    rw [Fin.coe_cycleRange_of_lt hx', hval]
    have hp : 0 < x.val := by
      by_contra! hn
      exact hx (Fin.ext (by simpa using hn))
    omega

lemma scanPermutation_at {m : ℕ} [NeZero m] (a b : Fin m) :
    scanPermutation a b a = b := by
  simp [scanPermutation, show (Equiv.addRight a).symm a = 0 by
    apply (Equiv.addRight a).injective
    simp, (Equiv.symm_apply_eq _).mpr (Fin.cycleRange_self (b-a)).symm]

lemma scanPermutation_shape {m : ℕ} [NeZero m] (a b x : Fin m) (hx : x ≠ a) :
    scanPermutation a b x = x ∨ scanPermutation a b x = (finRotate m).symm x := by
  have he : (Equiv.addRight a).symm x = x-a := by simp [sub_eq_add_neg]
  have hz : x-a ≠ 0 := fun h => hx (sub_eq_zero.mp h)
  rcases cycleRange_symm_shape (b-a) (x-a) hz with h | h
  · left
    simp only [scanPermutation,Equiv.permCongr_apply,he,h]
    change x-a+a=x
    exact sub_add_cancel _ _
  · right
    simp only [scanPermutation,Equiv.permCongr_apply,he,h,finRotate_symm_apply]
    change x-a-1+a = x-1
    abel

lemma scan_shape {m : ℕ} [NeZero (2*m)] (hm : 2 ≤ m) (side : Fin 2)
    (a : Fin m) (σ : Perm (Fin m))
    (hs : ∀ i, i ≠ a → σ i = i ∨ σ i = (finRotate m).symm i) :
    Fits (finRotate (2*m)) (scans (tiles m (by omega) side) (finSuccEquiv m) σ a) := by
  let e := tiles m (by omega) side
  let v := finSuccEquiv m
  obtain ⟨hn,ht⟩ := scan_cases e v σ a
  intro j
  have hj := v.symm_apply_apply j
  cases hv : v j with
  | none =>
    left
    rw [hv] at hj
    rw [← hj,hn,card_singleton]
  | some i =>
    change (scans e v σ a j).card ≤ 1 ∨ ∃ x, scans e v σ a j = {x,finRotate (2*m) x}
    rw [hv] at hj
    rw [← hj,ht]
    by_cases hi : i=a
    · left
      simp [hi]
    · right
      rw [if_neg hi]
      rcases hs i hi with h | h
      · exact ⟨e (i,false),by rw [h,tile_adj m hm side i]⟩
      · refine ⟨e ((finRotate m).symm i,true),?_⟩
        rw [h,between_adj m hm side ((finRotate m).symm i),apply_symm_apply,Finset.pair_comm]

def bipLayout {m : ℕ} [NeZero (2*m)] (hm : 0 < m) (side : Fin 2)
    (q : Perm (Fin m)) (z : Fin (2*m)) : Fin m :=
  Labels (fun _ => true) q ((tiles m hm side).symm z).1 ((tiles m hm side).symm z).2

lemma bip_paired {m : ℕ} [NeZero (2*m)] (hm : 0 < m) (side : Fin 2)
    (q : Perm (Fin m)) : paired (bipLayout hm side q) :=
  label_paired (tiles m hm side) (fun _ => true) q

lemma bip_live {m : ℕ} [NeZero (2*m)] (hm : 2 ≤ m) (side : Fin 2)
    (q σ : Perm (Fin m)) (a : Fin m)
    (hs : ∀ i, i ≠ a → σ i = i ∨ σ i = (finRotate m).symm i) :
    GeoPossible m (bipLayout (by omega) side q)
      {tiles m (by omega) side (a,false),tiles m (by omega) side (σ a,true)} ↔
      Flat (q⁻¹ * σ) := by
  have h := geo_inv m hm side (bipLayout (by omega) side q)
    (bip_paired (by omega) side q) (fun _ => true) q 1 σ a
    (fun i b => by simp [bipLayout]) (scan_shape hm side a σ hs)
  rw [h]
  change (∀ f : Fin m → Bool, (∀ x, f x = f ((q⁻¹*σ) x)) → ∀ x y, f x = f y) ↔ _
  constructor
  · intro H a b
    let f (x : Fin m) : Bool := decide ((q⁻¹*σ).SameCycle a x)
    have he (x : Fin m) : f x = f ((q⁻¹*σ) x) :=
      decide_eq_decide.mpr (orbit_step (q⁻¹*σ) a x).symm
    have := H f he a b
    simpa [f,Perm.SameCycle.refl] using this
  · intro H f hf a b
    exact perm_invariant (q⁻¹*σ) f (fun x => (hf x).symm) (H a b)
lemma flat_forbids_fixed {I : Type*} [Fintype I] (p : Perm I)
    (hp : Flat p) (x y : I) (hxy : x ≠ y) : p x ≠ x := by
  intro h
  have H (n : ℕ) : (p^n) x = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_step,ih,h]
  obtain ⟨n,hn⟩ := (hp x y).exists_nat_pow_eq
  exact hxy ((H n).symm.trans hn)

lemma scan_no_overlap {m : ℕ} (hm : 2 ≤ m) (q σ : Perm (Fin m))
    (h : Flat (q⁻¹*σ)) (i : Fin m) : σ i ≠ q i := by
  intro hi
  have H := flat_forbids_fixed (q⁻¹*σ) h i (finRotate m i)
  have hn : i ≠ finRotate m i := by
    intro hh
    have hv := congrArg Fin.val hh
    rw [rotate_val hm] at hv
    by_cases ht : i.val+1 < m
    · rw [Nat.mod_eq_of_lt ht] at hv
      omega
    · have hi := i.isLt
      rw [show i.val+1=m by omega,Nat.mod_self] at hv
      omega
  exact H hn (by simp [mul_apply,hi])

lemma base_bip_live {m : ℕ} [NeZero (2*m)] [NeZero m] (hm : 2 ≤ m) (side : Fin 2)
    (a b : Fin m) :
    GeoPossible m (bipLayout (by omega) side (finRotate m).symm)
      {tiles m (by omega) side (a,false),tiles m (by omega) side (b,true)} ↔ a=b := by
  constructor
  · intro h
    let σ := scanPermutation a b
    have hσ : σ a=b := scanPermutation_at a b
    rw [← hσ, bip_live hm side _ σ a (scanPermutation_shape a b)] at h
    have hfix (i : Fin m) (hi : i ≠ a) : σ i = i :=
      (scanPermutation_shape a b i hi).resolve_right (scan_no_overlap hm _ _ h i)
    by_contra hn
    exact hn ((σ.injective ((hfix b (Ne.symm hn)).trans hσ.symm)).symm)
  · rintro rfl
    apply (bip_live hm side _ 1 a (fun i _ => Or.inl rfl)).mpr
    change Flat (finRotate m)
    exact flat_rot m

lemma flat_test {I : Type*} [Fintype I] (p : Perm I) :
    Flat p ↔ ∀ f : I → Bool, (∀ x, f (p x) = f x) → ∀ a b, f a = f b := by
  constructor
  · intro H f hf a b
    exact perm_invariant p f hf (H a b)
  · intro H a b
    let f (x : I) : Bool := decide (p.SameCycle a x)
    have he (x : I) : f (p x) = f x := decide_eq_decide.mpr (orbit_step p a x)
    have := H f he a b
    simpa [f,Perm.SameCycle.refl] using this

lemma flat_closed {I : Type*} [Fintype I] (p : Perm I) (hp : Flat p) (S : I → Prop)
    (hS : ∀ x, S x → S (p x)) (a b : I) (ha : S a) : S b := by
  have h (k : ℕ) : S ((p^k) a) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_step]
      exact hS _ ih
  obtain ⟨k,hk⟩ := (hp a b).exists_nat_pow_eq
  exact hk ▸ h k

lemma split_flat_false {I : Type*} [Fintype I] [DecidableEq I] (r : Perm I)
    (hr : Flat r) (x y : I) (hxy : x ≠ y) : ¬ Flat (swap x y * r) := by
  obtain ⟨f,hx,hy,hpx,hpy,hf,_⟩ := arc_properties r x y hxy (hr x y)
  intro h
  have H (z : I) : f ((swap x y * r) z) = f z := by
    rw [Perm.mul_apply]
    by_cases h₁ : r z=x
    · have hz : r.symm x=z := by rw [← h₁,symm_apply_apply]
      rw [h₁,swap_apply_left,hy,← hz,hpx]
    by_cases h₂ : r z=y
    · have hz : r.symm y=z := by rw [← h₂,symm_apply_apply]
      rw [h₂,swap_apply_right,hx,← hz,hpy]
    rw [swap_apply_of_ne_of_ne h₁ h₂,← hf _ h₁ h₂,symm_apply_apply]
  have := (flat_test _).mp h f H x y
  simp [hx,hy] at this

lemma moved_vertex_flat {I : Type*} [Fintype I] [DecidableEq I] (r : Perm I)
    (hr : Flat r) (x y : I) (hxy : x ≠ y) (hx : r x ≠ x) :
    Flat ((swap x y * r) * swap (r.symm x) x) := by
  let p := (swap x y * r) * swap (r.symm x) x
  have hpx : r.symm x ≠ x := by
    intro h
    exact hx (by simpa only [h] using r.apply_symm_apply x)
  by_cases h : r x=y
  · have hp : p=r := by
      ext z
      simp only [p,Perm.mul_apply]
      by_cases hz : z=x
      · subst z
        rw [swap_apply_right,apply_symm_apply,swap_apply_left,h]
      by_cases hz' : z=r.symm x
      · subst z
        rw [swap_apply_left,h,swap_apply_right,apply_symm_apply]
      rw [swap_apply_of_ne_of_ne hz' hz,swap_apply_of_ne_of_ne]
      · exact fun H => hz' (by rw [← H,symm_apply_apply])
      · exact fun H => hz (r.injective (H.trans h.symm))
    rw [show (swap x y * r) * swap (r.symm x) x = p from rfl,hp]
    exact hr
  · apply (flat_test _).2
    intro f hf a b
    let g (z : I) := if z=x then f (r.symm x) else f z
    have hp₁ : p x=y := by simp [p,Perm.mul_apply]
    have Hxy : f y = f x := by simpa [← hp₁] using hf x
    have hg : ∀ z, g (r z) = g z := by
      intro z
      by_cases hz : z=x
      · subst z
        have hp' : p (r.symm x)=r x := by
          simp [p,Perm.mul_apply,swap_apply_of_ne_of_ne hx h]
        have H := hf (r.symm x)
        change f (p (r.symm x)) = f (r.symm x) at H
        rw [hp'] at H
        simpa only [g,if_neg hx,if_pos rfl] using H
      by_cases hz' : z=r.symm x
      · subst z
        simp [g,hpx,hpx.symm]
      have hx' : r z ≠ x := fun he => hz' (by rw [← he,symm_apply_apply])
      have hp' : p z = swap x y (r z) := by simp [p,Perm.mul_apply,swap_apply_of_ne_of_ne hz' hz]
      by_cases ht : r z=y
      · have hval := hf z
        change f (p z) = f z at hval
        rw [hp',ht,swap_apply_right] at hval
        simpa [g,ht,hxy.symm,hz,Hxy] using hval
      · have hval := hf z
        change f (p z) = f z at hval
        rw [hp',swap_apply_of_ne_of_ne hx' ht] at hval
        simpa [g,hx',hz] using hval
    have H (z : I) : f z = g y := by
      by_cases hz : z=x
      · subst z
        simpa [g,hxy.symm] using Hxy.symm
      · simpa [g,hz] using (flat_test r).1 hr g hg z y
    exact (H a).trans (H b).symm

lemma permutation_eq_id_of_except {I : Type*} (σ : Perm I) (a : I)
    (h : ∀ i, i ≠ a → σ i=i) : σ=1 := by
  classical
  ext i
  by_cases he : i=a
  · subst i
    change σ a=a
    by_contra hn
    exact hn (σ.injective (h (σ a) hn))
  · exact h i he

lemma permutation_eq_swap_of_except {I : Type*} [DecidableEq I] (σ : Perm I) (a t : I)
    (ht : σ t=a) (h : ∀ i, i ≠ a → i ≠ t → σ i=i) : σ=swap a t := by
  have h' : σ * swap a t=1 := by
    apply permutation_eq_id_of_except _ t
    intro i hi
    by_cases he : i=a
    · subst i
      simp [Perm.mul_apply,ht]
    · simp [Perm.mul_apply,swap_apply_of_ne_of_ne he hi,h i he hi]
  calc
    σ = (σ * swap a t) * swap a t := by simp [mul_assoc]
    _ = swap a t := by rw [h',one_mul]

lemma pair_switch_bip_live {m : ℕ} [NeZero (2*m)] [NeZero m] (hm : 3 ≤ m)
    (side : Fin 2) (x y : Fin m) (hxy : x ≠ y) (a b : Fin m) :
    let r := finRotate m
    GeoPossible m (bipLayout (by omega) side (r.symm * swap x y))
      {tiles m (by omega) side (a,false),tiles m (by omega) side (b,true)} ↔
      (a=r.symm x ∧ b=x) ∨ (a=r.symm y ∧ b=y) := by
  dsimp only
  let r := finRotate m
  let q := r.symm * swap x y
  have hq : q⁻¹ = swap x y * r := by
    change (r⁻¹ * swap x y)⁻¹ = swap x y * r
    simp [mul_inv_rev]
  have hn (i : Fin m) : r i ≠ i := (rot_ne m hm i).1
  constructor
  · intro hp
    let σ := scanPermutation a b
    have hσ : σ a=b := scanPermutation_at a b
    rw [← hσ,bip_live (by omega) side q σ a (scanPermutation_shape a b)] at hp
    let Shift (i : Fin m) := i ≠ a ∧ σ i=r.symm i
    have hc (i : Fin m) (hi : Shift i) : i=x ∨ i=y := by
      by_contra! H
      exact scan_no_overlap (by omega) q σ hp i (by
        rw [hi.2,show q i = r.symm (swap x y i) from rfl,swap_apply_of_ne_of_ne H.1 H.2])
    have hf (i : Fin m) (hi : i ≠ a) (ht : ¬ Shift i) : σ i=i :=
      (scanPermutation_shape a b i hi).resolve_right (fun H => ht ⟨hi,H⟩)
    have hd (i : Fin m) (hi : Shift i) :
        r.symm i=a ∨ Shift (r.symm i) := by
      by_cases he : r.symm i=a
      · exact Or.inl he
      · refine Or.inr ⟨he,?_⟩
        rcases scanPermutation_shape a b (r.symm i) he with h | h
        · exfalso
          have H := σ.injective (h.trans hi.2.symm)
          exact hn (r.symm i) ((r.apply_symm_apply i).trans H.symm)
        · exact h
    by_cases hx : Shift x
    · by_cases hy : Shift y
      · exfalso
        have hpx : (q⁻¹*σ) x=y := by simp [Perm.mul_apply,hq,hx.2]
        have hpy : (q⁻¹*σ) y=x := by simp [Perm.mul_apply,hq,hy.2]
        have H := flat_closed _ hp (fun i => i=x ∨ i=y) (by
          intro i hi
          rcases hi with rfl | rfl
          · exact Or.inr hpx
          · exact Or.inl hpy) x a (Or.inl rfl)
        exact H.elim (fun h => hx.1 h.symm) (fun h => hy.1 h.symm)
      · have he : r.symm x=a := (hd x hx).resolve_right (fun H => by
          rcases hc _ H with h | h
          · exact hn (r.symm x) (by simpa [h] using r.apply_symm_apply x)
          · exact hy (h ▸ H))
        have hs := permutation_eq_swap_of_except σ a x (hx.2.trans he)
          (fun i hi hix => hf i hi (fun H => (hc _ H).elim hix (fun h => hy (h ▸ H))))
        exact Or.inl ⟨he.symm, hσ.symm.trans (by rw [hs,swap_apply_left])⟩
    · by_cases hy : Shift y
      · have he : r.symm y=a := (hd y hy).resolve_right (fun H => by
          rcases hc _ H with h | h
          · exact hx (h ▸ H)
          · exact hn (r.symm y) (by simpa [h] using r.apply_symm_apply y))
        have hs := permutation_eq_swap_of_except σ a y (hy.2.trans he)
          (fun i hi hiy => hf i hi (fun H => (hc _ H).elim (fun h => hx (h ▸ H)) hiy))
        exact Or.inr ⟨he.symm, hσ.symm.trans (by rw [hs,swap_apply_left])⟩
      · have hs := permutation_eq_id_of_except σ a
          (fun i hi => hf i hi (fun H => (hc _ H).elim (fun h => hx (h ▸ H)) (fun h => hy (h ▸ H))))
        rw [hs,mul_one,hq] at hp
        exact (split_flat_false r (flat_rot m) x y hxy hp).elim
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · subst a
      subst b
      have H := bip_live (by omega : 2 ≤ m) side q (swap (r.symm x) x) (r.symm x)
        (fun i hi => by
          by_cases hx : i=x
          · subst i
            exact Or.inr (swap_apply_right _ _)
          · exact Or.inl (swap_apply_of_ne_of_ne hi hx))
      rw [swap_apply_left,hq] at H
      exact H.2 (moved_vertex_flat r (flat_rot m) x y hxy (hn x))
    · subst a
      subst b
      have H := bip_live (by omega : 2 ≤ m) side q (swap (r.symm y) y) (r.symm y)
        (fun i hi => by
          by_cases hy : i=y
          · subst i
            exact Or.inr (swap_apply_right _ _)
          · exact Or.inl (swap_apply_of_ne_of_ne hi hy))
      rw [swap_apply_left,hq,swap_comm x y] at H
      exact H.2 (moved_vertex_flat r (flat_rot m) y x hxy.symm (hn y))

abbrev BasisIndex (m : ℕ) := Fin 2 ⊕ (Fin (m-2) × Fin m)

def baseOffset {m : ℕ} (hm : 2 ≤ m) (b : Fin 2) : Fin m :=
  ⟨if b.val=0 then 0 else m-1,by split <;> omega⟩

def middleOffset {m : ℕ} (k : Fin (m-2)) : Fin m :=
  ⟨k.val+1,by have := k.isLt; omega⟩

lemma baseOffset_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (baseOffset hm) := by
  intro b c h
  have h' := congrArg Fin.val h
  apply Fin.ext
  change (if b.val=0 then 0 else m-1) = (if c.val=0 then 0 else m-1) at h'
  split_ifs at h' <;> have := b.isLt <;> have := c.isLt <;> omega

lemma middleOffset_injective {m : ℕ} : Function.Injective (@middleOffset m) := by
  intro i j h
  apply Fin.ext
  have h' := congrArg Fin.val h
  change i.val+1=j.val+1 at h'
  omega

lemma offset_disjoint {m : ℕ} (hm : 2 ≤ m) (b : Fin 2) (k : Fin (m-2)) :
    baseOffset hm b ≠ middleOffset k := by
  intro h
  have H := congrArg Fin.val h
  change (if b.val=0 then 0 else m-1) = k.val+1 at H
  have := k.isLt
  split_ifs at H <;> omega

lemma offset_cases {m : ℕ} (hm : 2 ≤ m) (d : Fin m) :
    (∃ b, d=baseOffset hm b) ∨ (∃ k, d=middleOffset k) := by
  have hd := d.isLt
  by_cases h₀ : d.val=0
  · exact Or.inl ⟨0,Fin.ext (by simpa [baseOffset])⟩
  by_cases h₁ : d.val=m-1
  · exact Or.inl ⟨1,Fin.ext (by simpa [baseOffset])⟩
  exact Or.inr ⟨⟨d.val-1,by omega⟩,Fin.ext (by change d.val=d.val-1+1; omega)⟩

def onDiagonal {m : ℕ} [NeZero m] (d i : Fin m) : Coord m := (i,i+d)

def offset {m : ℕ} [NeZero m] (e : Coord m) : Fin m := e.2-e.1

@[simp] lemma offset_onDiagonal {m : ℕ} [NeZero m] (d i : Fin m) :
    offset (onDiagonal d i) = d := by simp [offset,onDiagonal,add_comm]

@[simp] lemma onDiagonal_offset {m : ℕ} [NeZero m] (e : Coord m) :
    onDiagonal (offset e) e.1 = e := by
  rcases e with ⟨i,j⟩
  simp [onDiagonal,offset,add_comm]

lemma diagonal_image {m : ℕ} [NeZero m] (d : Fin m) :
    diagonal m d.val = univ.map ⟨onDiagonal d,fun _ _ h => congrArg Prod.fst h⟩ := by
  ext ⟨i,j⟩
  rw [mem_map]
  simp only [diagonal,mem_filter,mem_univ,true_and]
  change j.val=(i.val+d.val)%m ↔ ∃ a, onDiagonal d a=(i,j)
  change j.val=(i+d).val ↔ _
  constructor
  · intro h
    exact ⟨i,Prod.ext rfl (Fin.ext h.symm)⟩
  · rintro ⟨a,h⟩
    have ha : a=i := congrArg Prod.fst h
    subst a
    exact congrArg Fin.val (congrArg Prod.snd h).symm

def middleVector {m : ℕ} [NeZero m] (k : Fin (m-2)) (j i : Fin m) : ℤ :=
  if (middleOffset k).val = 1 ∨ (middleOffset k).val = m-2 then
    starVector (0 : Fin m) 1 2 j i
  else if i=j then 1 else 0

lemma middle_basis {m : ℕ} [NeZero m] (k : Fin (m-2)) (v : Fin m → ℤ) :
    ((middleOffset k).val = 1 ∨ (middleOffset k).val = m-2 → Even (∑ i, v i)) ↔
    ∃! c : Fin m → ℤ, ∀ i, v i = ∑ j, c j * middleVector k j i := by
  have hk := k.isLt
  have hm : 3 ≤ m := by omega
  unfold middleVector
  split_ifs with h
  · simp only [h,true_implies]
    apply star_basis
    · intro he
      have H := congrArg Fin.val he
      have hh : m=1 := by simpa using H
      omega
    · intro he
      have H := congrArg Fin.val he
      change 0 = 2 % m at H
      rw [Nat.mod_eq_of_lt (by omega : 2 < m)] at H
      omega
    · intro he
      have H := congrArg Fin.val he
      change 1 % m = 2 % m at H
      rw [Nat.mod_eq_of_lt (by omega : 1 < m),Nat.mod_eq_of_lt (by omega : 2 < m)] at H
      omega
  · simp only [h,false_implies,true_iff]
    have H (c : Fin m → ℤ) (i : Fin m) :
        (∑ j, c j * if i=j then (1:ℤ) else 0) = c i := by
      rw [sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    simp_rw [H]
    exact ⟨v,fun _ => rfl,fun c hc => funext (fun i => (hc i).symm)⟩

def templateVector {m : ℕ} [NeZero m] (hm : 2 ≤ m) (j : BasisIndex m) (e : Coord m) : ℤ :=
  match j with
  | Sum.inl b => if offset e=baseOffset hm b then 1 else 0
  | Sum.inr (k,i) => if offset e=middleOffset k then middleVector k i e.1 else 0

lemma template_sum_base {m : ℕ} [NeZero m] (hm : 2 ≤ m) (b : Fin 2) (i : Fin m)
    (c : BasisIndex m → ℤ) :
    (∑ j, c j * templateVector hm j (onDiagonal (baseOffset hm b) i)) = c (Sum.inl b) := by
  rw [Fintype.sum_sum_type]
  have h (k : Fin (m-2) × Fin m) :
      templateVector hm (Sum.inr k) (onDiagonal (baseOffset hm b) i) = 0 := by
    rcases k with ⟨k,j⟩
    simp only [templateVector,offset_onDiagonal,if_neg (offset_disjoint hm b k)]
  simp only [h,mul_zero,sum_const_zero,add_zero]
  rw [sum_eq_single b]
  · simp [templateVector]
  · intro j _ hj
    have hne : baseOffset hm b ≠ baseOffset hm j := fun h => hj ((baseOffset_injective hm h).symm)
    simp [templateVector,hne]
  · simp

lemma template_sum_middle {m : ℕ} [NeZero m] (hm : 2 ≤ m) (k : Fin (m-2)) (i : Fin m)
    (c : BasisIndex m → ℤ) :
    (∑ j, c j * templateVector hm j (onDiagonal (middleOffset k) i)) =
      ∑ j, c (Sum.inr (k,j)) * middleVector k j i := by
  rw [Fintype.sum_sum_type]
  simp only [templateVector,offset_onDiagonal,Ne.symm (offset_disjoint hm _ _),if_false,
    mul_zero,sum_const_zero,zero_add]
  rw [Fintype.sum_prod_type,sum_eq_single k]
  · simp [onDiagonal]
  · intro l _ hl
    have hne : middleOffset k ≠ middleOffset l := fun h => hl ((middleOffset_injective h).symm)
    simp [onDiagonal,hne]
  · simp

lemma admissible_blocks {m : ℕ} [NeZero m] (hm : 2 ≤ m) (v : Coord m → ℤ) :
    Admissible v ↔
      (∀ b : Fin 2, ∀ i, v (onDiagonal (baseOffset hm b) i) =
          v (onDiagonal (baseOffset hm b) 0)) ∧
      (∀ k : Fin (m-2), ((middleOffset k).val = 1 ∨ (middleOffset k).val = m-2) →
          Even (∑ i, v (onDiagonal (middleOffset k) i))) := by
  classical
  have H (d : Fin m) : ∑ e ∈ diagonal m d.val, v e = ∑ i, v (onDiagonal d i) := by
    rw [diagonal_image,sum_map]
    rfl
  constructor
  · rintro ⟨hb,he⟩
    constructor
    · intro b i
      apply hb (baseOffset hm b).val
      · simp only [baseOffset,mem_insert,mem_singleton]
        split <;> simp
      · rw [diagonal_image]
        exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
      · rw [diagonal_image]
        exact mem_map.mpr ⟨0,mem_univ _,rfl⟩
    · intro k hk
      rw [← H]
      exact he (by have := k.isLt; omega) _ (by simpa using hk)
  · rintro ⟨hb,he⟩
    constructor
    · intro d hd x hx y hy
      have hd' : d = 0 ∨ d = m-1 := by simpa using hd
      obtain ⟨b,h⟩ : ∃ b : Fin 2, (baseOffset hm b).val=d := by
        rcases hd' with rfl | rfl
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
      rw [← h,diagonal_image] at hx hy
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := mem_map.mp hy
      exact (hb b i).trans (hb b j).symm
    · intro h₃ d hd
      have hd' : d = 1 ∨ d = m-2 := by simpa using hd
      have hmid : d < m-1 ∧ 0 < d := by rcases hd' with rfl | rfl <;> omega
      let k : Fin (m-2) := ⟨d-1,by omega⟩
      have hk : (middleOffset k).val=d := by change d-1+1=d; omega
      rw [← hk,H]
      exact he k (by rwa [hk])

lemma template_basis {m : ℕ} [NeZero m] (hm : 2 ≤ m) (v : Coord m → ℤ) :
    Admissible v ↔ ∃! c : BasisIndex m → ℤ, ∀ e, v e = ∑ j, c j * templateVector hm j e := by
  classical
  rw [admissible_blocks hm]
  constructor
  · rintro ⟨hb,he⟩
    have hmid (k : Fin (m-2)) := (middle_basis k (fun i => v (onDiagonal (middleOffset k) i))).1 (he k)
    let u (k : Fin (m-2)) := (hmid k).choose
    let c : BasisIndex m → ℤ := Sum.elim (fun b => v (onDiagonal (baseOffset hm b) 0))
      (fun ji => u ji.1 ji.2)
    have hc : ∀ e, v e=∑ j, c j*templateVector hm j e := by
      intro e
      rw [← onDiagonal_offset e]
      rcases offset_cases hm (offset e) with ⟨b,hb'⟩ | ⟨k,hk⟩
      · rw [hb',template_sum_base]
        exact hb b e.1
      · rw [hk,template_sum_middle]
        exact (hmid k).choose_spec.1 e.1
    refine ⟨c,hc,fun c' hc' => ?_⟩
    funext j
    rcases j with b | ⟨k,i⟩
    · simpa only [template_sum_base,c,Sum.elim_inl] using (hc' (onDiagonal (baseOffset hm b) 0)).symm
    · have hu' : (fun i => c' (Sum.inr (k,i))) = u k :=
        (hmid k).choose_spec.2 _ (fun i => by rw [hc',template_sum_middle])
      exact congrFun hu' i
  · rintro ⟨c,hc,_⟩
    constructor
    · intro b i
      rw [hc (onDiagonal (baseOffset hm b) i),hc (onDiagonal (baseOffset hm b) 0)]
      simp only [template_sum_base]
    · intro k hk
      suffices h : ∃! c' : Fin m → ℤ, ∀ i, v (onDiagonal (middleOffset k) i) =
          ∑ j, c' j * middleVector k j i by
        exact (middle_basis k _).2 h hk
      have h₁ : ∀ i, v (onDiagonal (middleOffset k) i) =
          ∑ j, c (Sum.inr (k,j)) * middleVector k j i := fun i => by
            rw [hc,template_sum_middle]
      have h₂ : Even (∑ i, v (onDiagonal (middleOffset k) i)) := by
        have hm' : 3 ≤ m := by have := k.isLt; omega
        unfold middleVector at h₁
        simp_rw [if_pos hk] at h₁
        have h0 : (0 : Fin m).val = 0 := rfl
        have h1 : (1 : Fin m).val = 1 := by
          change 1%m=1
          exact Nat.mod_eq_of_lt (by omega)
        have h2 : (2 : Fin m).val = 2 := by
          change 2%m=2
          exact Nat.mod_eq_of_lt (by omega)
        apply star_even_of_rep 0 1 2 (v := fun i => v (onDiagonal (middleOffset k) i))
          (u := fun j => c (Sum.inr (k,j))) <;>
          first | exact h₁ | (intro h; have hv := congrArg Fin.val h; omega)
      exact (middle_basis k _).1 (fun _ => h₂)

lemma pred_val_of_pos {m : ℕ} [NeZero m] (i : Fin m) (hi : 0 < i.val) :
    ((finRotate m).symm i).val = i.val-1 :=
  coe_finRotate_symm_of_ne_zero (fun h => by subst i; simp at hi)

lemma pred_val_of_zero {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    ((finRotate m).symm (0 : Fin m)).val = m-1 := by
  have he : finRotate m (⟨m-1,by omega⟩ : Fin m) = 0 := by
    apply Fin.ext
    rw [rotate_val hm]
    change (m-1+1)%m=0
    rw [show m-1+1=m by omega,Nat.mod_self]
  have h := (finRotate m).symm_apply_eq.mpr he.symm
  exact congrArg Fin.val h

lemma origin_scan_values {m : ℕ} [NeZero m] (d i : Fin m) :
    (scanPermutation 0 d i).val = if i.val=0 then d.val else
      if i.val≤d.val then i.val-1 else i.val := by
  have h0 : scanPermutation 0 d = d.cycleRange.symm := by
    ext x
    simp [scanPermutation]
  rw [h0]
  by_cases hi : i.val=0
  · have he : i=0 := Fin.ext hi
    subst i
    simp only [Fin.val_zero,if_pos rfl]
    exact congrArg Fin.val (d.cycleRange.symm_apply_eq.mpr (Fin.cycleRange_self d).symm)
  · rw [if_neg hi]
    by_cases hd : i.val≤d.val
    · rw [if_pos hd]
      have hj : ((finRotate m).symm i).val=i.val-1 := pred_val_of_pos i (by omega)
      have hv : (finRotate m).symm i < d := by
        change ((finRotate m).symm i).val<d.val
        omega
      have he : d.cycleRange.symm i=(finRotate m).symm i := by
        apply d.cycleRange.symm_apply_eq.mpr
        apply Fin.ext
        rw [Fin.coe_cycleRange_of_lt hv,hj]
        omega
      rw [he,hj]
    · rw [if_neg hd]
      have hv : d < i := by exact Nat.lt_of_not_ge hd
      rw [d.cycleRange.symm_apply_eq.mpr (Fin.cycleRange_of_gt hv).symm]

def longMap {m : ℕ} (d : Fin m) (i : Fin m) : ℕ :=
  if i.val=1 then m-1 else if i.val=d.val+1 then 1 else
    if i.val≤d.val then i.val else i.val-1

def longPermutation {m : ℕ} (d : Fin m) (hd : 2 ≤ d.val) (hm : d.val+3 ≤ m) :
    Perm (Fin m) := by
  let f (i : Fin m) : Fin m := ⟨longMap d i,by
    have := i.isLt
    unfold longMap
    split_ifs <;> omega⟩
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨by
      intro i j h
      have h' : longMap d i=longMap d j := congrArg Fin.val h
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      unfold longMap at h'
      split_ifs at h' <;> omega, rfl⟩)

lemma long_at_origin {m : ℕ} [NeZero m] (d : Fin m) (hd : 2 ≤ d.val) (hm : d.val+3 ≤ m) :
    Flat ((longPermutation d hd hm)⁻¹ * scanPermutation 0 d) := by
  let q := longPermutation d hd hm
  let σ := scanPermutation 0 d
  let P := q⁻¹ * σ
  apply (flat_test P).2
  intro f hf a b
  have he (i j : Fin m) (h : longMap d j=(σ i).val) : f j=f i := by
    have hh : q j=σ i := Fin.ext h
    have hj : P i=j := by change q.symm (σ i)=j; rw [← hh,symm_apply_apply]
    simpa only [hj] using hf i
  let z (i : ℕ) (hi : i < m) : Fin m := ⟨i,hi⟩
  have h₀ : f d=f (z 0 (by omega)) := he _ _ (by
    rw [origin_scan_values]
    change (if d.val=1 then m-1 else if d.val=d.val+1 then 1 else if d.val≤d.val then d.val else d.val-1)=d.val
    split_ifs <;> omega)
  have hdown (k : ℕ) (hk : 2 ≤ k) (hk' : k≤d.val) :
      f (z k (by omega))=f d := by
    have H (l : ℕ) (hl : l+2 ≤ d.val) :
        f (z (d.val-l) (by omega))=f d := by
      induction l with
      | zero => rfl
      | succ l ih =>
        rw [← ih (by omega)]
        apply he
        rw [origin_scan_values]
        change longMap d (z (d.val-(l+1)) (by omega)) =
          if d.val-l=0 then d.val else if d.val-l≤d.val then d.val-l-1 else d.val-l
        unfold longMap
        change (if d.val-(l+1)=1 then m-1 else if d.val-(l+1)=d.val+1 then 1 else
          if d.val-(l+1)≤d.val then d.val-(l+1) else d.val-(l+1)-1) = _
        split_ifs <;> omega
    have hh := H (d.val-k) (by omega)
    have hz : z (d.val-(d.val-k)) (by omega) = z k (by omega) :=
      Fin.ext (by change d.val-(d.val-k)=k; omega)
    rwa [hz] at hh
  have hfirst : f (z (d.val+1) (by omega))=f (z 2 (by omega)) := he _ _ (by
    rw [origin_scan_values]
    change (if d.val+1=1 then m-1 else if d.val+1=d.val+1 then 1 else
      if d.val+1≤d.val then d.val+1 else d.val+1-1) =
      if (2:Nat)=0 then d.val else if 2 ≤ d.val then 2-1 else 2
    simp only [if_neg (show d.val+1≠1 by omega),if_pos rfl,if_neg (by decide : (2:Nat)≠0),if_pos hd,if_true])
  have hup (l : ℕ) (hl : d.val+1+l<m) :
      f (z (d.val+1+l) hl)=f d := by
    induction l with
    | zero =>
      exact hfirst.trans (hdown 2 (by omega) hd)
    | succ l ih =>
      rw [← ih (by omega)]
      apply he
      rw [origin_scan_values]
      unfold longMap
      change (if d.val+1+(l+1)=1 then m-1 else if d.val+1+(l+1)=d.val+1 then 1 else
        if d.val+1+(l+1)≤d.val then d.val+1+(l+1) else d.val+1+(l+1)-1) =
        if d.val+1+l=0 then d.val else if d.val+1+l≤d.val then d.val+1+l-1 else d.val+1+l
      split_ifs <;> omega
  have hlast : f (z 1 (by omega))=f (z (m-1) (by omega)) := he _ _ (by
    rw [origin_scan_values]
    unfold longMap
    change (if 1=1 then m-1 else _) = if m-1=0 then d.val else
      if m-1≤d.val then m-1-1 else m-1
    split_ifs <;> omega)
  have H (i : Fin m) : f i=f d := by
    have hi := i.isLt
    by_cases h : i.val=0
    · have hh : i=z 0 (by omega) := Fin.ext h
      rw [hh,← h₀]
    by_cases h' : i.val=1
    · have hh : i=z 1 (by omega) := Fin.ext h'
      rw [hh,hlast]
      have ht := hup (m-1-(d.val+1)) (by omega)
      have hz : z (d.val+1+(m-1-(d.val+1))) (by omega) = z (m-1) (by omega) :=
        Fin.ext (by change d.val+1+(m-1-(d.val+1))=m-1; omega)
      rwa [hz] at ht
    by_cases h'' : i.val≤d.val
    · exact hdown i.val (by omega) h''
    · have ht := hup (i.val-(d.val+1)) (by omega)
      have hz : z (d.val+1+(i.val-(d.val+1))) (by omega) = i :=
        Fin.ext (by change d.val+1+(i.val-(d.val+1))=i.val; omega)
      rwa [hz] at ht
  exact (H a).trans (H b).symm

lemma long_flat_only {m : ℕ} [NeZero m] (d : Fin m) (hd : 2 ≤ d.val) (hm : d.val+3 ≤ m)
    (a b : Fin m) (h : Flat ((longPermutation d hd hm)⁻¹ * scanPermutation a b)) :
    a=0 ∧ b=d := by
  let q := longPermutation d hd hm
  let σ := scanPermutation a b
  let r := finRotate m
  let t : Fin m := ⟨m-1,by omega⟩
  let u : Fin m := ⟨d.val+1,by omega⟩
  let o : Fin m := ⟨1,by omega⟩
  let two : Fin m := ⟨2,by omega⟩
  have hq (i : Fin m) : (q i).val=longMap d i := rfl
  have hit (i j : Fin m) (he : (σ i).val=longMap d j) : (q⁻¹*σ) i=j := by
    have hh : σ i=q j := Fin.ext he
    change q.symm (σ i)=j
    rw [hh,symm_apply_apply]
  have hf (i : Fin m) (hi : i≠a) (hq' : q i=i) : σ i=r.symm i :=
    (scanPermutation_shape a b i hi).resolve_left (fun e =>
      scan_no_overlap (by omega) q σ h i (e.trans hq'.symm))
  have hg (i : Fin m) (hi : i≠a) (hq' : q i=r.symm i) : σ i=i :=
    (scanPermutation_shape a b i hi).resolve_right (fun e =>
      scan_no_overlap (by omega) q σ h i (e.trans hq'.symm))
  have hqt : q t = r.symm t := by
    apply Fin.ext
    rw [hq,pred_val_of_pos t (by change 0<m-1; omega)]
    unfold longMap
    change (if m-1=1 then m-1 else if m-1=d.val+1 then 1 else
      if m-1≤d.val then m-1 else m-1-1)=m-1-1
    split_ifs <;> omega
  have hq0 : q 0=0 := by
    apply Fin.ext
    rw [hq]
    simp [longMap]
  have ht0 : r.symm (0 : Fin m)=t := Fin.ext (pred_val_of_zero (by omega))
  have ha : a=0 ∨ a=t := by
    by_contra! H
    have h₀ := hf 0 H.1.symm hq0
    have h₁ := hg t H.2.symm hqt
    have he : (0 : Fin m)=t := σ.injective ((h₀.trans ht0).trans h₁.symm)
    have hv := congrArg Fin.val he
    change 0=m-1 at hv
    omega
  have hfixed (i : Fin m) (hi : 2 ≤ i.val) (hi' : i.val≤d.val) : q i=i := by
    apply Fin.ext
    rw [hq]
    unfold longMap
    split_ifs <;> omega
  have hshift (i : Fin m) (hi : 2 ≤ i.val) (hi' : i.val≤d.val) :
      (σ i).val=i.val-1 := by
    have hn : i≠a := by
      intro H
      rw [H] at hi hi'
      rcases ha with h₀ | h₁
      · rw [h₀] at hi
        simp at hi
      · rw [h₁] at hi'
        change m-1≤d.val at hi'
        omega
    rw [hf i hn (hfixed i hi hi'),pred_val_of_pos i (by omega)]
  have hso : (σ o).val=0 := by
    have hn : o≠a := by
      intro H
      have hv := congrArg Fin.val H
      rcases ha with h₀ | h₁
      · rw [h₀] at hv
        change 1=0 at hv
        omega
      · rw [h₁] at hv
        change 1=m-1 at hv
        omega
    rcases scanPermutation_shape a b o hn with he | he
    · have h₂ : σ two=o := Fin.ext (hshift two (by change 2 ≤ 2; decide) (by exact hd))
      have hv := congrArg Fin.val (σ.injective (h₂.trans he.symm))
      change 2=1 at hv
      omega
    · rw [he,pred_val_of_pos o (by change 0 < 1; decide)]
      rfl
  have ha0 : a=0 := by
    rcases ha with h₀ | h₁
    · exact h₀
    exfalso
    have hn : (0 : Fin m)≠a := by
      rw [h₁]
      intro H
      have hv := congrArg Fin.val H
      change 0=m-1 at hv
      omega
    have h0 : (q⁻¹*σ) 0=o := by
      apply hit
      rw [hf 0 hn hq0,ht0]
      rfl
    have h1 : (q⁻¹*σ) o=0 := by
      apply hit
      rw [hso,← hq,hq0]
      rfl
    have hc := flat_closed _ h (fun i => i=0 ∨ i=o) (by
      intro i hi
      rcases hi with rfl | rfl
      · exact Or.inr h0
      · exact Or.inl h1) 0 two (Or.inl rfl)
    rcases hc with hc | hc
    · have hv := congrArg Fin.val hc
      change 2=0 at hv
      omega
    · have hv := congrArg Fin.val hc
      change 2=1 at hv
      omega
  have hu : σ u=u := by
    have hnu : u≠a := by
      rw [ha0]
      intro H
      have hv := congrArg Fin.val H
      change d.val+1=0 at hv
      omega
    rcases scanPermutation_shape a b u hnu with he | he
    · exact he
    exfalso
    have H (i : Fin m) (hi : 2 ≤ i.val ∧ i.val≤d.val+1) :
        ((σ i).val)=i.val-1 := by
      by_cases ht : i.val=d.val+1
      · have ht' : i=u := Fin.ext ht
        rw [ht',he,pred_val_of_pos u (by change 0<d.val+1; omega)]
      · exact hshift i hi.1 (by omega)
    have hc := flat_closed _ h (fun i => 2 ≤ i.val ∧ i.val≤d.val+1) (by
      intro i hi
      by_cases ht : i.val=2
      · have hp : (q⁻¹*σ) i=u := by
          apply hit
          rw [H i hi,ht]
          unfold longMap
          change 2-1=(if d.val+1=1 then m-1 else if d.val+1=d.val+1 then 1 else _)
          split_ifs <;> omega
        rw [hp]
        change 2 ≤ d.val+1 ∧ d.val+1≤d.val+1
        omega
      · let j : Fin m := ⟨i.val-1,by have := i.isLt; omega⟩
        have hp : (q⁻¹*σ) i=j := by
          apply hit
          rw [H i hi,← hq,hfixed j (by change 2 ≤ i.val-1; omega) (by change i.val-1≤d.val; omega)]
        rw [hp]
        change 2 ≤ i.val-1 ∧ i.val-1≤d.val+1
        omega) two 0 (by change 2 ≤ 2 ∧ 2 ≤ d.val+1; omega)
    have hn := hc.1
    change 2 ≤ 0 at hn
    omega
  refine ⟨ha0,?_⟩
  obtain ⟨i,hi⟩ := σ.surjective d
  have hi0 : i=0 := by
    by_contra H
    have hv := congrArg Fin.val hi
    by_cases H1 : i.val=1
    · rw [show i=o from Fin.ext H1,hso] at hv
      omega
    by_cases H2 : i.val≤d.val
    · have hp : 2 ≤ i.val := by
        by_contra! hn
        have h0 : i.val≠0 := fun he => H (Fin.ext he)
        omega
      rw [hshift i hp H2] at hv
      omega
    by_cases H3 : i.val=d.val+1
    · rw [show i=u from Fin.ext H3,hu] at hv
      change d.val+1=d.val at hv
      omega
    have Hq : q i=r.symm i := by
      apply Fin.ext
      rw [hq,pred_val_of_pos i (by omega)]
      unfold longMap
      split_ifs <;> omega
    rw [hg i (by rwa [ha0]) Hq] at hv
    omega
  rw [hi0] at hi
  have H : σ a=b := scanPermutation_at a b
  rw [ha0] at H
  exact H.symm.trans hi

lemma endpoints_side_zero {m : ℕ} [NeZero (2*m)] (hm : 2 ≤ m) (i j : Fin m) :
    endpoints (i,j) = {tiles m (by omega) 0 (i,false), tiles m (by omega) 0 (j,true)} := by
  rw [endpoints_pts,tiles_val m hm,tiles_val m hm]
  rfl

lemma endpoints_side_one {m : ℕ} [NeZero (2*m)] (hm : 2 ≤ m) (i j : Fin m) :
    endpoints (finRotate m i,j) =
      {tiles m (by omega) 1 (j,false), tiles m (by omega) 1 (i,true)} := by
  rw [endpoints_pts,tiles_val m hm,tiles_val m hm,Finset.pair_comm]
  have he := endpoints_base_one hm i
  rw [endpoints_pts,tiles_val m hm,tiles_val m hm,Finset.pair_comm] at he
  have hv : pt (2*m) (2*(finRotate m i).val) = pt (2*m) (2*i.val+2) := by
    apply Fin.ext
    change (2*(finRotate m i).val)%(2*m) = (2*i.val+2)%(2*m)
    rw [Nat.mod_eq_of_lt (by have := (finRotate m i).isLt; omega),rotate_val hm]
    have hi := i.isLt
    by_cases h : i.val+1<m
    · rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega : 2*i.val+2<2*m)]
      omega
    · rw [show i.val+1=m by omega,Nat.mod_self,show 2*i.val+2=2*m by omega,Nat.mod_self]
  rw [hv]
  rfl

lemma row_pair {m : ℕ} [NeZero m] [NeZero (2*m)] (hm : 3 ≤ m)
    (d x y : Fin m) (hxy : x ≠ y) (hd : d.val=1 ∨ d.val=m-2) :
    ∃ w : Fin (2*m) → Fin m, paired w ∧ ∀ e : Coord m,
      response w e = if offset e=d ∧ (e.1=x ∨ e.1=y) then 1 else 0 := by
  let r := finRotate m
  rcases hd with h | h
  · have hd' : d=(1 : Fin m) := Fin.ext (by
      rw [h]; exact (Nat.mod_eq_of_lt (by omega : 1<m)).symm)
    refine ⟨bipLayout (by omega) 0 (r.symm * swap (r x) (r y)),
      bip_paired (by omega) 0 _,?_⟩
    intro ⟨a,b⟩
    have hf : offset (a,b)=d ↔ b=r a := by
      rw [hd',offset,finRotate_apply]
      change b-a=1 ↔ b=a+1
      rw [sub_eq_iff_eq_add,add_comm]
    have H := pair_switch_bip_live hm 0 (r x) (r y) (r.injective.ne hxy) a b
    dsimp only at H
    unfold response
    rw [endpoints_side_zero (by omega : 2 ≤ m)]
    change (if GeoPossible m (bipLayout _ 0 ((finRotate m).symm * swap (r x) (r y))) _ then _ else _) = _
    simp only [H,hf,Prod.fst,show finRotate m = r from rfl, symm_apply_apply]
    have hiff : (a = x ∧ b = r x ∨ a = y ∧ b = r y) ↔ b = r a ∧ (a = x ∨ a = y) := by
      constructor
      · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
        · exact ⟨hb.trans (congrArg r ha).symm,Or.inl ha⟩
        · exact ⟨hb.trans (congrArg r ha).symm,Or.inr ha⟩
      · rintro ⟨hb,ha | ha⟩
        · exact Or.inl ⟨ha,hb.trans (congrArg r ha)⟩
        · exact Or.inr ⟨ha,hb.trans (congrArg r ha)⟩
    apply if_congr _ rfl rfl
    refine H.trans ?_
    simpa only [show finRotate m = r from rfl, symm_apply_apply] using hiff
  · have hd' : d=-(2 : Fin m) := by
      apply Fin.ext
      rw [h]
      have htwo : (2 : Fin m).val=2 := Nat.mod_eq_of_lt (by omega : 2<m)
      rw [Fin.val_neg',htwo,Nat.mod_eq_of_lt (by omega : m-2<m)]
    refine ⟨bipLayout (by omega) 1 (r.symm * swap (r.symm x) (r.symm y)),
      bip_paired (by omega) 1 _,?_⟩
    intro ⟨i,a⟩
    obtain ⟨b,rfl⟩ := r.surjective i
    have hf : offset (r b,a)=d ↔ a=r.symm b := by
      rw [offset,hd',finRotate_apply,finRotate_symm_apply]
      change a-(b+1) = -(2 : Fin m) ↔ a=b-1
      rw [sub_eq_iff_eq_add]
      have H : -(2 : Fin m)+(b+1)=b-1 := by
        have htwo : (2 : Fin m)=1+1 := by
          apply Fin.ext
          change 2 % m = ((1 % m) + (1 % m)) % m
          rw [Nat.mod_eq_of_lt (by omega : 1 < m)]
        rw [htwo]
        abel
      rw [H]
    have H := pair_switch_bip_live hm 1 (r.symm x) (r.symm y) (r.symm.injective.ne hxy) a b
    dsimp only at H
    unfold response
    rw [endpoints_side_one (by omega : 2 ≤ m) b a]
    change (if GeoPossible m (bipLayout _ 1 ((finRotate m).symm * swap (r.symm x) (r.symm y))) _ then _ else _) = _
    simp only [H,hf,Prod.fst,show finRotate m = r from rfl]
    have hx : b = r.symm x ↔ r b = x := (Equiv.apply_eq_iff_eq_symm_apply r).symm
    have hy : b = r.symm y ↔ r b = y := (Equiv.apply_eq_iff_eq_symm_apply r).symm
    simp only [← hx, ← hy]
    have hiff : (a = r.symm (r.symm x) ∧ b = r.symm x ∨
        a = r.symm (r.symm y) ∧ b = r.symm y) ↔
        a = r.symm b ∧ (b = r.symm x ∨ b = r.symm y) := by
      constructor
      · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩) <;> simp [ha,hb]
      · rintro ⟨ha,hb | hb⟩ <;> simp [ha,hb]
    apply if_congr _ rfl rfl
    refine H.trans ?_
    simpa only [show finRotate m = r from rfl, symm_apply_apply] using hiff

lemma row_base {m : ℕ} [NeZero m] [NeZero (2*m)] (hm : 2 ≤ m) (j : Fin 2) :
    ∃ w : Fin (2*m) → Fin m, paired w ∧ ∀ e, response w e = templateVector hm (Sum.inl j) e := by
  let r := finRotate m
  refine ⟨bipLayout (by omega) j r.symm,bip_paired (by omega) j _,?_⟩
  intro ⟨a,b⟩
  have hj : j=0 ∨ j=1 := by
    have := j.isLt
    rcases Nat.eq_zero_or_pos j.val with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by change j.val=1; omega))
  rcases hj with rfl | rfl
  · rw [response,endpoints_side_zero hm,base_bip_live hm]
    simp [templateVector,baseOffset,offset,sub_eq_zero,eq_comm]
  · obtain ⟨i,rfl⟩ := r.surjective a
    have H : offset (r i,b)=baseOffset hm 1 ↔ b=i := by
      have H' : offset (r i,b)=baseOffset hm (1 : Fin 2) ↔
          (r i,b) ∈ diagonal m (m-1) := by
        change b-r i=baseOffset hm (1 : Fin 2) ↔ _
        rw [sub_eq_iff_eq_add,add_comm]
        simp only [diagonal,mem_filter,mem_univ,true_and]
        rw [Fin.ext_iff]
        rfl
      rw [H',diagonal_prev hm]
      change r i = r b ↔ b=i
      exact ⟨fun h => (r.injective h).symm,fun h => congrArg r h.symm⟩
    unfold response
    rw [endpoints_side_one hm i b]
    change (if GeoPossible m (bipLayout _ 1 (finRotate m).symm) _ then _ else _) = _
    simp only [base_bip_live hm,templateVector,H,eq_comm]

lemma flat_transport {I : Type*} [Fintype I] (e : I ≃ I) (p q : Perm I)
    (h : ∀ x, e (p x) = q (e x)) : Flat p ↔ Flat q := by
  constructor
  · intro hp a b
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    exact (cycle_transfer e p q h a b).1 (hp a b)
  · intro hp a b
    exact (cycle_transfer e p q h a b).2 (hp _ _)

lemma row_long {m : ℕ} [NeZero m] [NeZero (2*m)] (d a : Fin m)
    (hd : 2 ≤ d.val) (hm : d.val+3 ≤ m) :
    ∃ w : Fin (2*m) → Fin m, paired w ∧ ∀ e,
      response w e = if e=onDiagonal d a then 1 else 0 := by
  let q := longPermutation d hd hm
  let e := Equiv.addRight a
  let Q := e.permCongr q
  refine ⟨bipLayout (by omega) 0 Q,bip_paired (by omega) 0 _,?_⟩
  rintro ⟨i,j⟩
  let i' := i-a
  let j' := j-a
  have eI : e i'=i := sub_add_cancel _ _
  have eJ : e j'=j := sub_add_cancel _ _
  have hσ (x : Fin m) : e (scanPermutation i' j' x) = scanPermutation i j (e x) := by
    simp only [scanPermutation,Equiv.permCongr_apply]
    change ((j'-i').cycleRange.symm (x + -i')) + i' + a =
      ((j-i).cycleRange.symm ((x+a) + -i)) + i
    have h₁ : j'-i'=j-i := by dsimp [i',j']; abel
    have h₂ : x + -i' = x+a + -i := by dsimp [i']; abel
    rw [h₁,h₂,add_assoc,show i'+a=i from eI]
  have hflat : Flat (q⁻¹ * scanPermutation i' j') ↔ Flat (Q⁻¹ * scanPermutation i j) := by
    apply flat_transport e
    intro x
    change e (q.symm (scanPermutation i' j' x)) =
      Q.symm (scanPermutation i j (e x))
    apply Q.injective
    rw [Q.apply_symm_apply,← hσ]
    simp [Q]
  have hff : Flat (Q⁻¹ * scanPermutation i j) ↔ i'=0 ∧ j'=d := by
    rw [← hflat]
    constructor
    · exact long_flat_only d hd hm i' j'
    · rintro ⟨hi,hj⟩
      rw [hi,hj]
      exact long_at_origin d hd hm
  have hs := bip_live (by omega : 2≤m) 0 Q (scanPermutation i j) i (scanPermutation_shape i j)
  rw [scanPermutation_at,hff] at hs
  rw [response,endpoints_side_zero (by omega),hs]
  congr 1
  apply propext
  change (i-a=0 ∧ j-a=d) ↔ (i,j)=(a,a+d)
  simp [sub_eq_zero,sub_eq_iff_eq_add,Prod.mk.injEq,add_comm]

lemma all_templates {m : ℕ} [NeZero m] [NeZero (2*m)] (hm : 2 ≤ m) (j : BasisIndex m) :
    ∃ w : Fin (2*m) → Fin m, paired w ∧ ∀ e, response w e = templateVector hm j e := by
  rcases j with b | ⟨k,i⟩
  · exact row_base hm b
  have hk := k.isLt
  have h₃ : 3 ≤ m := by omega
  let d := middleOffset k
  have hv : d.val=k.val+1 := rfl
  by_cases hs : d.val=1 ∨ d.val=m-2
  · have h0 : (0 : Fin m).val=0 := rfl
    have h1 : (1 : Fin m).val=1 := Nat.mod_eq_of_lt (by omega : 1 < m)
    have h2 : (2 : Fin m).val=2 := Nat.mod_eq_of_lt (by omega : 2 < m)
    by_cases hi : i=0
    · subst i
      obtain ⟨w,hw,he⟩ := row_pair h₃ d 1 2 (fun h => by
        have H := congrArg Fin.val h
        omega) hs
      refine ⟨w,hw,fun e => ?_⟩
      rw [he]
      by_cases H : offset e=d <;> simp [templateVector,starVector,middleVector,d] at hs H ⊢ <;> simp [hs,H]
    · obtain ⟨w,hw,he⟩ := row_pair h₃ d 0 i (Ne.symm hi) hs
      refine ⟨w,hw,fun e => ?_⟩
      rw [he]
      by_cases H : offset e=d <;> simpa [templateVector,starVector,middleVector,hs,hi,H,d]
  · obtain ⟨w,hw,he⟩ := row_long d i (by omega) (by omega)
    refine ⟨w,hw,fun e => ?_⟩
    rw [he]
    have H : e=onDiagonal d i ↔ offset e=d ∧ e.1=i := by
      constructor
      · rintro rfl
        simp [onDiagonal,offset,add_comm]
      · rintro ⟨h₁,h₂⟩
        conv_lhs => rw [← onDiagonal_offset e]
        rw [h₁,h₂]
    simp_rw [H]
    have hs' : ¬ ((middleOffset k).val=1 ∨ (middleOffset k).val=m-2) := hs
    by_cases hb : offset e=middleOffset k <;> simp [templateVector,middleVector,hs',hb,d]

lemma singleton_basis :
    ∃ W : Fin ((1-1)^2+1) → (Fin (2*1) → Fin 1), (∀ j, paired (W j)) ∧
      ∀ v : Coord 1 → ℤ, Admissible v ↔
        ∃! c : Fin ((1-1)^2+1) → ℤ, ∀ e, v e = ∑ j, c j * response (W j) e := by
  let w : Fin 2 → Fin 1 := fun _ => 0
  have hw : paired w := by
    intro a
    have ha : a=0 := Subsingleton.elim _ _
    simp [w,ha]
  have hl : GeoPossible 1 w (endpoints (0,0)) := by
    let P : Fin (1+1) → Finset (Fin (2*1)) := fun j => {j}
    have hc : ∀ x, ∃! j, x ∈ P j := by
      intro x
      exact ⟨x,by simp [P],fun j hj => (mem_singleton.mp hj).symm⟩
    refine ⟨P,⟨fun j => Or.inl (by simp [P]),?_,?_⟩,?_⟩
    · intro x
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have ha' : x = a := by simpa only [mem_filter, mem_univ, true_and, P, mem_singleton] using ha
      have hb' : x = b := by simpa only [mem_filter, mem_univ, true_and, P, mem_singleton] using hb
      exact ha'.symm.trans hb'
    · apply (dist_iff hw hc).2
      intro D hd he
      by_contra hn
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
      have h := he x
      have H : D ∩ P x = {x} := by ext y; simp [P,hx]
      simp [H] at h
    · ext x
      have H : x.val=0 ∨ x.val=1 := by have := x.isLt; omega
      have h0 : x.val=0 ↔ x=0 := ⟨fun h => Fin.ext h,fun h => by simp [h]⟩
      simp only [singles,endpoints,mem_filter,mem_univ,true_and,Fin.val_zero, Nat.mul_zero,
        Nat.zero_add, H]
      exact iff_true_intro ⟨x,rfl⟩
  have hr (e : Coord 1) : response w e=1 := by
    rw [show e=(0,0) from Subsingleton.elim _ _]
    simp [response,hl]
  refine ⟨fun _ => w,fun _ => hw,fun v => ?_⟩
  constructor
  · intro _
    have he (e : Coord 1) : v e=v (0,0) := congrArg v (Subsingleton.elim _ _)
    refine ⟨fun _ => v (0,0),fun e => by simp [hr,he e],?_⟩
    intro c hc
    funext j
    change Fin 1 at j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    simpa [hr] using (hc (0,0)).symm
  · intro _
    constructor
    · intros
      exact congrArg v (Subsingleton.elim _ _)
    · omega

lemma physical_basis (m : ℕ) (hm : 0 < m) :
    ∃ W : Fin ((m-1)^2+1) → (Fin (2*m) → Fin m), (∀ j, paired (W j)) ∧
      ∀ v : Coord m → ℤ, Admissible v ↔
        ∃! c : Fin ((m-1)^2+1) → ℤ, ∀ e, v e = ∑ j, c j * response (W j) e := by
  by_cases H : m=1
  · subst m
    exact singleton_basis
  have h₂ : 2 ≤ m := by omega
  letI : NeZero m := ⟨by omega⟩
  letI : NeZero (2*m) := ⟨by omega⟩
  have hcard : Fintype.card (Fin ((m-1)^2+1)) = Fintype.card (BasisIndex m) := by
    simp only [BasisIndex,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod]
    obtain ⟨k,rfl⟩ : ∃ k, m=k+2 := ⟨m-2,by omega⟩
    simp only [Nat.add_sub_cancel]
    have h : k+2-1=k+1 := by omega
    rw [h]
    ring
  let E := Fintype.equivOfCardEq hcard
  choose W hw hW using all_templates h₂
  refine ⟨fun j => W (E j),fun j => hw (E j),fun v => ?_⟩
  rw [template_basis h₂]
  have rep (c : BasisIndex m → ℤ) (e : Coord m) :
      (∑ j, c j * templateVector h₂ j e) =
        ∑ j, c (E j) * response (W (E j)) e := by
    apply (sum_equiv E (by simp) _).symm
    intro j _
    rw [hW]
  constructor
  · rintro ⟨c,hc,huniq⟩
    refine ⟨c ∘ E,fun e => (hc e).trans (rep c e),fun c' hc' => ?_⟩
    have H : c' ∘ E.symm = c := huniq _ (fun e => by
      rw [rep]
      simpa [Function.comp_apply] using hc' e)
    funext i
    simpa [Function.comp_apply] using congrFun H (E i)
  · rintro ⟨c,hc,huniq⟩
    have he (e : Coord m) : v e = ∑ j, (c ∘ E.symm) j * templateVector h₂ j e := by
      rw [rep]
      simpa [Function.comp_apply] using hc e
    refine ⟨c ∘ E.symm,he,fun c' h' => ?_⟩
    have H := huniq (c' ∘ E) (fun e => (h' e).trans (rep c' e))
    funext i
    simpa [Function.comp_apply] using congrFun H (E.symm i)

end
end PEqualNP.Outside.L_lib_1972

namespace PEqualNP.Outside.L_lib_1972

open Finset
open scoped BigOperators
noncomputable section

def queryRun {X V G : Type*} (eval : V → X → G) (ask : List G → X) (u : V)
    (k : ℕ) : List G :=
  (List.range k).foldl (fun hist _ => eval u (ask hist) :: hist) []

lemma queryRun_succ {X V G : Type*} (eval : V → X → G) (ask : List G → X) (u : V)
    (k : ℕ) :
    queryRun eval ask u (k+1) =
      eval u (ask (queryRun eval ask u k)) :: queryRun eval ask u k := by
  simp [queryRun, List.range_succ, List.foldl_append]

lemma queryRun_length {X V G : Type*} (eval : V → X → G) (ask : List G → X) (u : V)
    (k : ℕ) : (queryRun eval ask u k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [queryRun_succ, ih]

lemma queryRun_zero {X V G : Type*} [Zero G] (eval : V → X → G) (ask : List G → X)
    (u : V) (k : ℕ) (hu : ∀ t < k, eval u (ask (List.replicate t 0)) = 0) :
    queryRun eval ask u k = List.replicate k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [queryRun_succ, ih (fun t ht => hu t (by omega)), hu k (by omega)]
    rfl

lemma queryRun_bank {X V G : Type*} (eval : V → X → G) (fallback : X)
    {k : ℕ} (bank : Fin k → X) (u v : V) :
    let ask := fun hist : List G =>
      if h : hist.length < k then bank ⟨hist.length,h⟩ else fallback
    queryRun eval ask u k = queryRun eval ask v k →
      ∀ j, eval u (bank j) = eval v (bank j) := by
  intro ask h j
  suffices H : ∀ t ≤ k, queryRun eval ask u t = queryRun eval ask v t →
      ∀ i < t, ∀ hi : i < k, eval u (bank ⟨i,hi⟩) = eval v (bank ⟨i,hi⟩) by
    exact H k le_rfl h j.val j.isLt j.isLt
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro ht he i hi hik
    rw [queryRun_succ, queryRun_succ, List.cons.injEq] at he
    by_cases hit : i < t
    · exact ih (by omega) he.2 i hit hik
    · obtain rfl : i = t := by omega
      simpa [ask, queryRun_length, hik] using he.1

lemma queryCost {X V G B : Type*} [AddCommGroup V] [AddCommGroup G]
    [Fintype B] (row : X → V →+ G) (fallback : X) (W : B → X)
    (S : AddSubgroup G) [Fintype S] (hS : 1 < Fintype.card S)
    (expand : ∀ x, ∃ c : B → ℤ, ∀ u, row x u = ∑ b, c b • row (W b) u)
    (realize : ∀ y : B → S, ∃ u : V, ∀ b, row (W b) u = y b)
    (k : ℕ) :
    ((∃ ask : List G → X, ∀ u v,
        queryRun (fun z x => row x z) ask u k = queryRun (fun z x => row x z) ask v k →
        ∀ x, row x u = row x v) ↔ Fintype.card B ≤ k) ∧
    (Fintype.card B ≤ k → ∃ bank : Fin k → X, ∀ u v,
        (∀ j, row (bank j) u = row (bank j) v) → ∀ x, row x u = row x v) := by
  classical
  have bankExists (hk : Fintype.card B ≤ k) :
      ∃ bank : Fin k → X, ∀ u v,
        (∀ j, row (bank j) u = row (bank j) v) → ∀ x, row x u = row x v := by
    let e := Fintype.equivFin B
    let bank (i : Fin k) := if h : i.val < Fintype.card B then W (e.symm ⟨i.val,h⟩)
      else fallback
    refine ⟨bank,fun u v h x => ?_⟩
    obtain ⟨c,hc⟩ := expand x
    rw [hc, hc]
    apply sum_congr rfl
    intro b _
    have H := h ⟨(e b).val,lt_of_lt_of_le (e b).isLt hk⟩
    simpa [bank,(e b).isLt] using congrArg (fun z : G => c b • z) H
  refine ⟨⟨?_,?_⟩,bankExists⟩
  · rintro ⟨ask,exactRead⟩
    choose lift hlift using realize
    let f (y : B → S) (j : Fin k) : S :=
      ⟨row (ask (List.replicate j.val 0)) (lift y), by
        obtain ⟨c,hc⟩ := expand (ask (List.replicate j.val 0))
        rw [hc]
        exact S.sum_mem (fun b _ => S.zsmul_mem (hlift y b ▸ (y b).property) _)⟩
    have hf : Function.Injective f := by
      intro y z hyz
      let d := lift y - lift z
      have hd (t : ℕ) (ht : t < k) :
          row (ask (List.replicate t 0)) d = 0 := by
        simp only [d,map_sub,sub_eq_zero]
        exact congrArg Subtype.val (congrFun hyz ⟨t,ht⟩)
      have hz (t : ℕ) (_ : t < k) : row (ask (List.replicate t 0)) (0 : V) = 0 :=
        map_zero _
      have hrun := (queryRun_zero (fun z x => row x z) ask d k hd).trans
        (queryRun_zero (fun z x => row x z) ask 0 k hz).symm
      funext b
      apply Subtype.ext
      have h := exactRead d 0 hrun (W b)
      simpa [d,hlift,sub_eq_zero] using h
    have hc := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fun, Fintype.card_fin] at hc
    exact (pow_le_pow_iff_right₀ hS).mp hc
  · intro hk
    obtain ⟨bank,hbank⟩ := bankExists hk
    refine ⟨fun h => if hh : h.length < k then bank ⟨h.length,hh⟩ else fallback,?_⟩
    intro u v h
    exact hbank u v (queryRun_bank (fun z x => row x z) fallback bank u v h)

end
end PEqualNP.Outside.L_lib_1972

namespace PEqualNP.Outside.L_lib_1972

open Finset Equiv
open scoped BigOperators Classical
noncomputable section

abbrev RingLayout (m : ℕ) := {w : Fin (2*m) → Fin m // paired w}

def dot {A G : Type*} [Fintype A] [AddCommGroup G] (v : A → ℤ) : (A → G) →+ G where
  toFun u := ∑ i, v i • u i
  map_zero' := by simp
  map_add' u w := by simp [Pi.add_apply, zsmul_add, sum_add_distrib]

lemma dot_combination {A B G : Type*} [Fintype A] [Fintype B] [AddCommGroup G]
    (v : B → A → ℤ) (c : B → ℤ) (u : A → G) :
    dot (fun i => ∑ b, c b * v b i) u = ∑ b, c b • dot (v b) u := by
  change (∑ i, (∑ b, c b * v b i) • u i) = ∑ b, c b • ∑ i, v b i • u i
  simp_rw [sum_smul, mul_zsmul, smul_sum]
  exact sum_comm

abbrev physicalRead {m : ℕ} (G : Type*) [AddCommGroup G] (w : RingLayout m) :=
  dot (G := G) (response w.val)

def switchBlock {m : ℕ} (k : Fin (m-2)) : Prop :=
  (middleOffset k).val = 1 ∨ (middleOffset k).val = m-2

def blockEquiv {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    ((Fin 2 ⊕ Fin (m-2)) × Fin m) ≃ Coord m := by
  let d := Sum.elim (baseOffset hm) (@middleOffset m)
  have hd : Function.Injective d := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (baseOffset_injective hm h)
      | inr b => exact False.elim (offset_disjoint hm a b h)
    | inr a =>
      cases b with
      | inl b => exact False.elim (offset_disjoint hm b a h.symm)
      | inr b => exact congrArg Sum.inr (middleOffset_injective h)
  refine Equiv.ofBijective (fun x => onDiagonal (d x.1) x.2) ⟨?_,?_⟩
  · intro a b h
    apply Prod.ext
    · apply hd
      simpa using congrArg offset h
    · exact congrArg Prod.fst h
  · intro e
    rcases offset_cases hm (offset e) with ⟨b,h⟩ | ⟨k,h⟩
    · exact ⟨(Sum.inl b,e.1),by change onDiagonal (baseOffset hm b) e.1 = e; rw [← h,onDiagonal_offset]⟩
    · exact ⟨(Sum.inr k,e.1),by change onDiagonal (middleOffset k) e.1 = e; rw [← h,onDiagonal_offset]⟩

lemma blockEquiv_apply {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (x : (Fin 2 ⊕ Fin (m-2)) × Fin m) :
    blockEquiv hm x = onDiagonal (Sum.elim (baseOffset hm) (@middleOffset m) x.1) x.2 :=
  rfl

lemma template_dot_base {G : Type*} [AddCommGroup G] {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (b : Fin 2) (u : Coord m → G) :
    dot (templateVector hm (Sum.inl b)) u = ∑ i, u (onDiagonal (baseOffset hm b) i) := by
  change (∑ e, templateVector hm (Sum.inl b) e • u e) = _
  rw [← (blockEquiv hm).sum_comp, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Function.comp_apply, blockEquiv_apply, Sum.elim_inl, Sum.elim_inr,
    templateVector, offset_onDiagonal, Ne.symm (offset_disjoint hm _ _), if_false,
    zero_zsmul, sum_const_zero, add_zero]
  rw [sum_eq_single b]
  · simp
  · intro a _ hab
    simp [show baseOffset hm a ≠ baseOffset hm b from fun h => hab (baseOffset_injective hm h)]
  · simp

lemma template_dot_middle {G : Type*} [AddCommGroup G] {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (k : Fin (m-2)) (j : Fin m) (u : Coord m → G) :
    dot (templateVector hm (Sum.inr (k,j))) u =
      ∑ i, middleVector k j i • u (onDiagonal (middleOffset k) i) := by
  change (∑ e, templateVector hm (Sum.inr (k,j)) e • u e) = _
  rw [← (blockEquiv hm).sum_comp, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Function.comp_apply, blockEquiv_apply, Sum.elim_inl, Sum.elim_inr,
    templateVector, offset_onDiagonal, offset_disjoint hm, if_false,
    zero_zsmul, sum_const_zero, zero_add]
  rw [sum_eq_single k]
  · simp [onDiagonal]
  · intro l _ hlk
    simp [show middleOffset l ≠ middleOffset k from fun h => hlk (middleOffset_injective h)]
  · simp

lemma star_dot {I G : Type*} [Fintype I] [AddCommGroup G] (a b c : I)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (j : I) (x : I → G) :
    (∑ i, starVector a b c j i • x i) =
      if j = a then x b + x c else x a + x j := by
  classical
  have pair (v w : I) (hvw : v ≠ w) :
      (∑ i : I, (if i=v ∨ i=w then (1:ℤ) else 0) • x i) = x v + x w := by
    rw [← sum_filter_add_sum_filter_not univ (fun i : I => i=v ∨ i=w)]
    have hs : univ.filter (fun i : I => i=v ∨ i=w) = {v,w} := by ext i; simp
    have hp : (∑ i ∈ univ.filter (fun i : I => i=v ∨ i=w),
        (if i=v ∨ i=w then (1:ℤ) else 0) • x i) =
          ∑ i ∈ univ.filter (fun i : I => i=v ∨ i=w), x i := by
      exact sum_congr rfl (fun i hi => by simp [(mem_filter.mp hi).2])
    have hn : (∑ i ∈ univ.filter (fun i : I => ¬(i=v ∨ i=w)),
        (if i=v ∨ i=w then (1:ℤ) else 0) • x i) = 0 := by
      apply sum_eq_zero
      intro i hi
      simp [(mem_filter.mp hi).2]
    rw [hp, hn, add_zero, hs]
    simp [hvw]
  by_cases h : j=a
  · simpa [starVector,h] using pair b c hbc
  · simpa [starVector,h] using pair a j (Ne.symm h)

lemma small_digits {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    (0 : Fin m) ≠ 1 ∧ (0 : Fin m) ≠ 2 ∧ (1 : Fin m) ≠ 2 := by
  have h0 : (0 : Fin m).val = 0 := rfl
  have h1 : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < m)
  have h2 : (2 : Fin m).val = 2 := Nat.mod_eq_of_lt (by omega : 2 < m)
  exact ⟨fun h => by have := congrArg Fin.val h; omega,
    fun h => by have := congrArg Fin.val h; omega,
    fun h => by have := congrArg Fin.val h; omega⟩

lemma middle_dot {G : Type*} [AddCommGroup G] {m : ℕ} [NeZero m] (k : Fin (m-2))
    (j : Fin m) (x : Fin m → G) :
    (∑ i, middleVector k j i • x i) =
      if switchBlock k then (if j=0 then x 1 + x 2 else x 0 + x j) else x j := by
  have hm : 3 ≤ m := by have := k.isLt; omega
  by_cases h : (middleOffset k).val = 1 ∨ (middleOffset k).val = m-2
  · obtain ⟨h01,h02,h12⟩ := small_digits hm
    by_cases hj : j=0 <;> simpa [middleVector, switchBlock, h, hj] using star_dot 0 1 2 h01 h02 h12 j x
  · simp only [middleVector, switchBlock, h, if_false]
    rw [sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp

end
end PEqualNP.Outside.L_lib_1972

namespace PEqualNP.Outside.L_lib_1972

open Finset Equiv
open scoped BigOperators Classical
noncomputable section

def dropped {m : ℕ} [NeZero m] (binary : Bool) : BasisIndex m → Prop
  | Sum.inl _ => False
  | Sum.inr (k,j) => binary = true ∧ switchBlock k ∧ j = 0

abbrev Kept (m : ℕ) [NeZero m] (binary : Bool) :=
  {b : BasisIndex m // ¬ dropped binary b}

lemma expand_restrict {X V G A B : Type*} [AddCommGroup G] [Fintype A] [Fintype B]
    (eval : X → V → G) (W : A → X) (W' : B → X)
    (h : ∀ x, ∃ c : A → ℤ, ∀ u, eval x u = ∑ a, c a • eval (W a) u)
    (h' : ∀ a, ∃ c : B → ℤ, ∀ u, eval (W a) u = ∑ b, c b • eval (W' b) u) :
    ∀ x, ∃ c : B → ℤ, ∀ u, eval x u = ∑ b, c b • eval (W' b) u := by
  classical
  choose f hf using h'
  intro x
  obtain ⟨c,hc⟩ := h x
  refine ⟨fun b => ∑ a, c a * f a b,fun u => ?_⟩
  simp_rw [hc u, hf, smul_sum, ← mul_zsmul, sum_smul]
  exact sum_comm

lemma template_expand {m : ℕ} [NeZero m] [NeZero (2*m)] (hm : 2 ≤ m)
    {G : Type*} [AddCommGroup G] (W : BasisIndex m → RingLayout m)
    (hW : ∀ b, response (W b).val = templateVector hm b)
    (binary : Bool) (hbin : binary = true → ∀ x : G, x + x = 0) :
    ∀ w : RingLayout m, ∃ c : Kept m binary → ℤ, ∀ u : Coord m → G,
      physicalRead G w u = ∑ b, c b • physicalRead G (W b.val) u := by
  apply expand_restrict (fun w u => physicalRead G w u) W (fun b : Kept m binary => W b.val)
  · intro w
    obtain ⟨c,hc,_⟩ := (template_basis hm _).mp (response_admissible (by omega) w.val w.property)
    refine ⟨c,fun u => ?_⟩
    change dot (response w.val) u = _
    rw [funext hc,dot_combination]
    simp_rw [physicalRead,hW]
  · intro b
    by_cases hb : dropped binary b
    · rcases b with b | ⟨k,j⟩
      · exact False.elim hb
      obtain ⟨hb,hs,rfl⟩ := hb
      obtain ⟨h01,h02,h12⟩ := small_digits (m := m) (by have := k.isLt; omega)
      let p : Kept m binary := ⟨Sum.inr (k,1),fun h => h01 h.2.2.symm⟩
      let r : Kept m binary := ⟨Sum.inr (k,2),fun h => h02 h.2.2.symm⟩
      refine ⟨fun a => (if a=p then 1 else 0) + (if a=r then 1 else 0),fun u => ?_⟩
      simp_rw [add_zsmul,sum_add_distrib]
      have unitSum (a : Kept m binary) :
          (∑ z : Kept m binary, (if z=a then (1:ℤ) else 0) • physicalRead G (W z.val) u)
            = physicalRead G (W a.val) u := by
        rw [sum_eq_single a]
        · simp
        · intro z _ hz
          simp [hz]
        · simp
      rw [unitSum,unitSum]
      change dot (response (W (Sum.inr (k,0))).val) u =
        dot (response (W (Sum.inr (k,1))).val) u + dot (response (W (Sum.inr (k,2))).val) u
      simp only [hW,template_dot_middle,middle_dot,hs,if_true,h01.symm,h02.symm,if_false]
      rw [add_add_add_comm, hbin hb, zero_add]
    · let a : Kept m binary := ⟨b,hb⟩
      refine ⟨fun z => if z=a then 1 else 0,fun u => ?_⟩
      rw [sum_eq_single a]
      · simp [a]
      · intro z _ hz
        simp [hz]
      · simp

lemma template_realize {m : ℕ} [NeZero m] (hm : 2 ≤ m) {G : Type*} [AddCommGroup G]
    (W : BasisIndex m → RingLayout m)
    (hW : ∀ b, response (W b).val = templateVector hm b)
    (binary : Bool) (S : AddSubgroup G)
    (hhalf : binary = false → ∀ s : S, ∃ x : G, x+x = s)
    (y : Kept m binary → S) :
    ∃ u : Coord m → G, ∀ b : Kept m binary, physicalRead G (W b.val) u = y b := by
  let z (b : BasisIndex m) : S := if hb : ¬ dropped binary b then y ⟨b,hb⟩ else 0
  let v (k : Fin (m-2)) (i : Fin m) := z (Sum.inr (k,i))
  let center (k : Fin (m-2)) : G :=
    if hb : binary = false then (hhalf hb (v k 1 + v k 2 - v k 0)).choose else 0
  have hc (k : Fin (m-2)) (hb : binary = false) :
      center k + center k = (v k 1 : G) + v k 2 - v k 0 := by
    simp only [center,dif_pos hb]
    exact (hhalf hb _).choose_spec
  let base (b : Fin 2) (i : Fin m) : G := if i=0 then z (Sum.inl b) else 0
  let mid (k : Fin (m-2)) (i : Fin m) : G :=
    if switchBlock k then if i=0 then center k else (v k i : G) - center k else v k i
  let x (p : (Fin 2 ⊕ Fin (m-2)) × Fin m) := Sum.elim (fun b => base b p.2)
    (fun k => mid k p.2) p.1
  let u : Coord m → G := x ∘ (blockEquiv hm).symm
  have hu (p : (Fin 2 ⊕ Fin (m-2)) × Fin m) : u (blockEquiv hm p) = x p := by
    simp [u]
  refine ⟨u,?_⟩
  rintro ⟨b,hb⟩
  have hy : (z b : G) = y ⟨b,hb⟩ := by simp [z,hb]
  rw [← hy]
  change dot (response (W b).val) u = _
  rw [hW]
  rcases b with b | ⟨k,j⟩
  · rw [template_dot_base]
    have H (i : Fin m) : u (onDiagonal (baseOffset hm b) i) = base b i := hu (Sum.inl b,i)
    simp [H,base]
  · rw [template_dot_middle]
    have H (i : Fin m) : u (onDiagonal (middleOffset k) i) = mid k i := hu (Sum.inr k,i)
    simp_rw [H]
    rw [middle_dot]
    by_cases hs : switchBlock k
    · obtain ⟨h01,h02,_⟩ := small_digits (m := m) (by have := k.isLt; omega)
      by_cases hj : j=0
      · subst j
        have hh : binary = false := by
          cases binary with
          | false => rfl
          | true => exact False.elim (hb ⟨rfl,hs,rfl⟩)
        simp only [hs,if_true,mid,h01.symm,h02.symm,if_false]
        have he := hc k hh
        change (v k 1 : G) - center k + ((v k 2 : G) - center k) = v k 0
        rw [show (v k 1 : G) - center k + ((v k 2 : G) - center k) =
            (v k 1 : G) + v k 2 - (center k + center k) by abel, he]
        abel
      · simp [mid,hs,hj,v]
    · simp [mid,hs,v]

end
end PEqualNP.Outside.L_lib_1972

namespace PEqualNP.Outside.L_lib_1972

open Finset Equiv
open scoped BigOperators Classical
noncomputable section

lemma switch_count {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    Fintype.card {k : Fin (m-2) // switchBlock k} =
      if m < 3 then 0 else if m = 3 then 1 else 2 := by
  by_cases hl : m < 3
  · have he : m-2=0 := by omega
    haveI : IsEmpty (Fin (m-2)) := he.symm ▸ Fin.isEmpty
    simp [hl,Fintype.card_eq_zero]
  · let a : Fin (m-2) := ⟨0,by omega⟩
    let b : Fin (m-2) := ⟨m-3,by omega⟩
    have hmem (x : Fin (m-2)) : x ∈ ({a,b} : Finset _) ↔ switchBlock x := by
      simp only [mem_insert,mem_singleton, switchBlock]
      change x = a ∨ x = b ↔ x.val+1=1 ∨ x.val+1=m-2
      simp only [Fin.ext_iff]
      change x.val=0 ∨ x.val=m-3 ↔ x.val+1=1 ∨ x.val+1=m-2
      omega
    rw [Fintype.card_of_subtype {a,b} hmem, if_neg hl]
    by_cases he : m=3
    · have hab : a=b := Fin.ext (by change 0=m-3; omega)
      simp [hab,he]
    · have hab : a≠b := by intro h; have H := congrArg Fin.val h; change 0=m-3 at H; omega
      simp [hab,he]

lemma kept_count {m : ℕ} [NeZero m] (hm : 2 ≤ m) (binary : Bool) :
    Fintype.card (Kept m binary) =
      if binary then ((m-1)^2+1) - (if m < 3 then 0 else if m = 3 then 1 else 2)
      else (m-1)^2+1 := by
  have hcard : Fintype.card (BasisIndex m) = (m-1)^2+1 := by
    simp only [BasisIndex,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod]
    obtain ⟨k,rfl⟩ : ∃ k, m=k+2 := ⟨m-2,by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [show k+2-1=k+1 by omega]
    ring
  change Fintype.card {b : BasisIndex m // ¬ dropped binary b} = _
  rw [Fintype.card_subtype_compl,hcard]
  cases binary
  · letI : IsEmpty {b : BasisIndex m // dropped false b} :=
      ⟨fun ⟨b,h⟩ => by rcases b with b | ⟨k,j⟩ <;> simp [dropped] at h⟩
    simp
  · let e : {b : BasisIndex m // dropped true b} ≃ {k : Fin (m-2) // switchBlock k} := {
      toFun b := by
        rcases b with ⟨b,h⟩
        rcases b with b | ⟨k,j⟩
        · exact False.elim h
        · exact ⟨k,h.2.1⟩
      invFun k := ⟨Sum.inr (k.val,0),rfl, k.property,rfl⟩
      left_inv := by
        rintro ⟨b,h⟩
        rcases b with b | ⟨k,j⟩
        · exact False.elim h
        · have hj : j=0 := h.2.2
          subst j
          rfl
      right_inv := by intro k; rfl }
    rw [Fintype.card_congr e,switch_count hm]
    rfl

def queryNeed (m q : ℕ) :=
  if q = 1 then 0
  else if q = 2 then ((m-1)^2+1) - (if m < 3 then 0 else if m = 3 then 1 else 2)
  else (m-1)^2+1

lemma singleton_unit : ∃ w : RingLayout 1, ∀ e, response w.val e = 1 := by
  obtain ⟨W,hW,span⟩ := singleton_basis
  let e : Coord 1 := (0,0)
  have ha : Admissible (fun _ : Coord 1 => 1) := ⟨by intros; rfl, by omega⟩
  obtain ⟨c,hc,_⟩ := (span _).mp ha
  have hn : response (W 0) e ≠ 0 := by
    intro h
    have he := hc e
    change (1 : ℤ) = ∑ j : Fin 1, c j * response (W j) e at he
    simpa [Fin.sum_univ_one,h] using he
  refine ⟨⟨W 0,hW 0⟩,fun j => ?_⟩
  rw [show j=e from Subsingleton.elim _ _]
  unfold response at hn ⊢
  split_ifs at hn ⊢ <;> simp_all

lemma query_ring_cost (m q k : ℕ) (hm : 0 < m) (hq : 0 < q) :
    ((∃ ask : List (ZMod q) → RingLayout m, ∀ (u v : Coord m → ZMod q),
        queryRun (fun z w => physicalRead (ZMod q) w z) ask u k =
        queryRun (fun z w => physicalRead (ZMod q) w z) ask v k →
        ∀ w, physicalRead (ZMod q) w u = physicalRead (ZMod q) w v) ↔ queryNeed m q ≤ k) ∧
    (queryNeed m q ≤ k → ∃ bank : Fin k → RingLayout m, ∀ (u v : Coord m → ZMod q),
      (∀ j, physicalRead (ZMod q) (bank j) u = physicalRead (ZMod q) (bank j) v) →
      ∀ w, physicalRead (ZMod q) w u = physicalRead (ZMod q) w v) := by
  letI : NeZero m := ⟨by omega⟩
  letI : NeZero q := ⟨by omega⟩
  letI : NeZero (2*m) := ⟨by omega⟩
  have layout : Nonempty (RingLayout m) := by
    obtain ⟨W,hW,_⟩ := physical_basis m hm
    exact ⟨⟨W 0,hW 0⟩⟩
  let fallback := Classical.choice layout
  by_cases hq1 : q=1
  · haveI : Subsingleton (ZMod q) := ZMod.subsingleton_iff.mpr hq1
    simp only [queryNeed,hq1,if_true,Nat.zero_le,iff_true,true_implies]
    exact ⟨⟨fun _ => fallback,by intros; apply Subsingleton.elim⟩,
      ⟨fun _ => fallback,by intros; apply Subsingleton.elim⟩⟩
  by_cases hm1 : m=1
  · subst m
    obtain ⟨w,hw⟩ := singleton_unit
    let S : AddSubgroup (ZMod q) := ⊤
    have h01 : (1 : ZMod q) ≠ 0 := by
      rw [← Nat.cast_one,ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_one]
      exact hq1
    letI : Nontrivial S := ⟨⟨⟨1,by simp [S]⟩,0,fun h => h01 (congrArg Subtype.val h)⟩⟩
    have h := queryCost (physicalRead (ZMod q)) w (fun _ : Fin 1 => w) S Fintype.one_lt_card
      (fun a => ⟨fun _ => response a.val (0,0), fun u => by
        change (∑ e, response a.val e • u e) = _
        simp only [Fin.sum_univ_one, physicalRead, dot, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          hw, one_zsmul]
        have H (e : Coord 1) : e = (0,0) := Subsingleton.elim _ _
        simp_rw [H]
        simp⟩)
      (fun y => ⟨fun _ => y 0, fun b => by
        have hb : b=0 := Subsingleton.elim _ _
        subst b
        change (∑ e, response w.val e • (y 0 : ZMod q)) = _
        simp [hw]⟩) k
    simpa [queryNeed,hq1] using h
  have hm2 : 2 ≤ m := by omega
  choose W hW using fun b => all_templates hm2 b
  let bank (b : BasisIndex m) : RingLayout m := ⟨W b,(hW b).1⟩
  have hb (b : BasisIndex m) : response (bank b).val = templateVector hm2 b :=
    funext (hW b).2
  let binary := decide (q=2)
  let S : AddSubgroup (ZMod q) :=
    if q=2 then ⊤ else (nsmulAddMonoidHom (α := ZMod q) 2).range
  have hS : 1 < Fintype.card S := by
    have hn : ∃ x : S, x ≠ 0 := by
      by_cases ht : q=2
      · have h01 : (1 : ZMod q) ≠ 0 := by
          rw [← Nat.cast_one,ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_one]
          exact hq1
        exact ⟨⟨1,by simp [S,ht]⟩,fun h => h01 (congrArg Subtype.val h)⟩
      · have h02 : (2 : ZMod q) ≠ 0 := by
          change ((2 : ℕ) : ZMod q) ≠ 0
          rw [ne_eq,ZMod.natCast_eq_zero_iff,
            Nat.dvd_prime Nat.prime_two]
          exact not_or.mpr ⟨hq1,ht⟩
        refine ⟨⟨2,?_⟩,fun h => h02 (congrArg Subtype.val h)⟩
        simpa [S,ht] using (show (2 : ZMod q) ∈ (nsmulAddMonoidHom (α := ZMod q) 2).range from
          ⟨1, by simp⟩)
    obtain ⟨x,hx⟩ := hn
    letI : Nontrivial S := ⟨⟨x,0,hx⟩⟩
    exact Fintype.one_lt_card
  have hbin (ht : binary = true) (a : ZMod q) : a+a=0 := by
    have hq2 : q=2 := of_decide_eq_true ht
    subst q
    rw [← two_mul,show (2 : ZMod 2)=0 from ZMod.natCast_self 2,zero_mul]
  have hhalf (ht : binary = false) (a : S) : ∃ x : ZMod q, x+x=a := by
    have hq2 : q≠2 := of_decide_eq_false ht
    let z : ZMod q := a
    have ha : z ∈ S := a.property
    rw [show S = (nsmulAddMonoidHom (α := ZMod q) 2).range by simp [S,hq2]] at ha
    obtain ⟨t,ht⟩ := ha
    exact ⟨t,by change t+t = z; simpa [two_mul] using ht⟩
  have hcard : Fintype.card (Kept m binary) = queryNeed m q := by
    rw [kept_count hm2]
    by_cases ht : q=2 <;> simp [binary,queryNeed,hq1,ht]
  simpa only [hcard] using
    queryCost (physicalRead (ZMod q)) fallback (fun b : Kept m binary => bank b.val)
      S hS (template_expand hm2 bank hb binary hbin) (template_realize hm2 bank hb binary S hhalf) k

lemma physicalRead_filter {m q : ℕ} (w : RingLayout m) (u : Coord m → ZMod q) :
    physicalRead (ZMod q) w u =
      ∑ e ∈ (Finset.univ : Finset (Coord m)).filter (fun e => GeoPossible m w.val (endpoints e)), u e := by
  rw [Finset.sum_filter]
  change (∑ e, response w.val e • u e) = _
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : GeoPossible m w.val (endpoints e) <;> simp [response,h]

end
end PEqualNP.Outside.L_lib_1972

theorem PEqualNP.Outside.L_lib_1972 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (m q k : Nat), 0 < m → 0 < q →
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
  let possible := fun (w : Fin n → Fin m) (S : Col) =>
    ∃ P, works w P ∧ (Finset.univ.filter (fun x : Fin n => ∃ j, P j = {x})) = S
  let E := Fin m × Fin m
  let live := fun (w : Fin n → Fin m) (e : E) => possible w
    (Finset.univ.filter (fun z : Fin n => z.val = 2*e.1.val ∨ z.val = 2*e.2.val+1))
  let Layout := {w : Fin n → Fin m // paired w}
  let eval := fun (u : E → ZMod q) (w : Layout) =>
    ∑ e ∈ (Finset.univ : Finset E).filter (fun e => live w.val e), u e
  let agree := fun u v : E → ZMod q => ∀ w : Layout, eval u w = eval v w
  let D := (m-1)^2+1
  let r := if m < 3 then 0 else if m = 3 then 1 else 2
  let need := if q = 1 then 0 else if q = 2 then D-r else D
  ((∃ ask : List (ZMod q) → Layout,
      let run := fun u : E → ZMod q => (List.range k).foldl
        (fun hist _ => eval u (ask hist) :: hist) ([] : List (ZMod q))
      ∀ u v, run u = run v → agree u v) ↔ need ≤ k) ∧
    (need ≤ k → ∃ bank : Fin k → Layout, ∀ u v,
      (∀ j, eval u (bank j) = eval v (bank j)) → agree u v) := by
  dsimp only
  intro m q k hm hq
  have h := PEqualNP.Outside.L_lib_1972.query_ring_cost m q k hm hq
  simp only [PEqualNP.Outside.L_lib_1972.queryNeed, PEqualNP.Outside.L_lib_1972.queryRun,
    PEqualNP.Outside.L_lib_1972.physicalRead_filter] at h
  unfold PEqualNP.Outside.L_lib_1972.RingLayout PEqualNP.Outside.L_lib_1972.paired
    PEqualNP.Outside.L_lib_1972.GeoPossible PEqualNP.Outside.L_lib_1972.Disj
    PEqualNP.Outside.L_lib_1972.Dist PEqualNP.Outside.L_lib_1972.singles
    PEqualNP.Outside.L_lib_1972.endpoints at h
  convert h using 1 <;> congr! <;> apply Subsingleton.elim

