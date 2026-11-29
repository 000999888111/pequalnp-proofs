import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.BigOperators

namespace PEqualNP.Outside.L_lib_2790_aux

private theorem preservesColorClasses {α : Type} (f h : α → Fin 3)
    (hf : Function.Surjective f)
    (hsep : ∀ a b, f a ≠ f b → h a ≠ h b)
    {a b : α} (hab : f a = f b) : h a = h b := by
  let x : Fin 3 := f a + 1
  let y : Fin 3 := f a + 2
  have hx : f a ≠ x := by
    intro hh
    have he := congrArg Fin.val hh
    change (f a).val = ((f a).val + 1) % 3 at he
    omega
  have hy : f a ≠ y := by
    intro hh
    have he := congrArg Fin.val hh
    change (f a).val = ((f a).val + 2) % 3 at he
    omega
  have hxy : x ≠ y := by
    intro hh
    have he := congrArg Fin.val hh
    change ((f a).val + 1) % 3 = ((f a).val + 2) % 3 at he
    omega
  obtain ⟨s, hs⟩ := hf x
  obtain ⟨t, ht⟩ := hf y
  have has : h a ≠ h s := hsep a s (by simpa [hs] using hx)
  have hat : h a ≠ h t := hsep a t (by simpa [ht] using hy)
  have hbs : h b ≠ h s := hsep b s (by simpa [← hab, hs] using hx)
  have hbt : h b ≠ h t := hsep b t (by simpa [← hab, ht] using hy)
  have hst : h s ≠ h t := hsep s t (by simpa [hs, ht] using hxy)
  apply Fin.ext
  have hval (i j : α) (hh : h i ≠ h j) : (h i).val ≠ (h j).val := fun e => hh (Fin.ext e)
  have := hval a s has
  have := hval a t hat
  have := hval b s hbs
  have := hval b t hbt
  have := hval s t hst
  omega

private theorem liftMask {n p : ℕ}
    {F : (Fin p → ℤ) → Prop}
    {u v : {ij : Fin n × Fin n // ij.1 < ij.2} → Fin p}
    (hrep : ∀ X : Finset {ij : Fin n × Fin n // ij.1 < ij.2},
      (∃ H, F H ∧ ∀ e, H (u e) = H (v e) → e ∈ X) ↔
        ∃ f : Fin n → Fin 3, ∀ e : {ij : Fin n × Fin n // ij.1 < ij.2},
          f e.val.1 = f e.val.2 → e ∈ X)
    (f : Fin n → Fin 3) (hf : Function.Surjective f) :
    ∃ H, F H ∧ ∀ e, H (u e) = H (v e) ↔ f e.val.1 = f e.val.2 := by
  classical
  let X : Finset {ij : Fin n × Fin n // ij.1 < ij.2} := Finset.univ.filter
    fun e => f e.val.1 = f e.val.2
  obtain ⟨H, hH, hX⟩ := (hrep X).mpr ⟨f, fun e he => by simp [X, he]⟩
  let Y : Finset {ij : Fin n × Fin n // ij.1 < ij.2} := Finset.univ.filter
    fun e => H (u e) = H (v e)
  obtain ⟨q, hq⟩ := (hrep Y).mp ⟨H, hH, fun e he => by simp [Y, he]⟩
  have hle (e : {ij : Fin n × Fin n // ij.1 < ij.2}) :
      q e.val.1 = q e.val.2 → f e.val.1 = f e.val.2 := by
    intro h
    have he : H (u e) = H (v e) := by simpa [Y] using hq e h
    simpa [X] using hX e he
  have hsep (a b : Fin n) (h : f a ≠ f b) : q a ≠ q b := by
    intro hq'
    rcases lt_trichotomy a b with hl | rfl | hh
    · exact h (hle ⟨(a,b), hl⟩ hq')
    · exact h rfl
    · exact h (hle ⟨(b,a), hh⟩ hq'.symm).symm
  refine ⟨H, hH, fun e => ⟨fun he => ?_, fun he => ?_⟩⟩
  · simpa [X] using hX e he
  · simpa [Y] using hq e (preservesColorClasses f q hf hsep he)

private theorem parityOfMask {a b : ℤ} (h : |b-a| ≤ 1) :
    (if a = b then 1 else 0 : ZMod 2) = 1 + ((b-a : ℤ) : ZMod 2) := by
  have h₁ := (abs_le.mp h).1
  have h₂ := (abs_le.mp h).2
  have cases : b-a = -1 ∨ b-a = 0 ∨ b-a = 1 := by omega
  rcases cases with h₃ | h₃ | h₃
  · have hne : a ≠ b := by omega
    simp [hne, h₃]
    decide
  · have he : a = b := by omega
    simp [he]
  · have hne : a ≠ b := by omega
    rw [ite_eq_right hne, h₃]
    decide

private theorem maskDifference {p : ℕ} {α : Type} (u v : α → Fin p)
    (h h' : Fin p → ℤ)
    (hbound : ∀ e, |h (v e) - h (u e)| ≤ 1)
    (hbound' : ∀ e, |h' (v e) - h' (u e)| ≤ 1)
    (e : α) :
    (if h (u e) = h (v e) then 1 else 0 : ZMod 2) -
    (if h' (u e) = h' (v e) then 1 else 0 : ZMod 2) =
      ((h (v e) - h' (v e) : ℤ) : ZMod 2) -
      ((h (u e) - h' (u e) : ℤ) : ZMod 2) := by
  rw [parityOfMask (hbound e), parityOfMask (hbound' e)]
  push_cast
  ring

private theorem spareColors {n : ℕ} (hn : 5 ≤ n) (i j : Fin n) :
    ∃ f : Fin n → Fin 3, ∀ x : Fin 3, ∃ a, a ≠ i ∧ a ≠ j ∧ f a = x := by
  classical
  let S := (Finset.univ : Finset (Fin n)).erase i |>.erase j
  have hS : 3 ≤ S.card := by
    have h₁ : n - 1 ≤ ((Finset.univ : Finset (Fin n)).erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
      simp
    by_cases hj : j ∈ (Finset.univ : Finset (Fin n)).erase i
    · dsimp [S]
      rw [Finset.card_erase_of_mem hj]
      omega
    · dsimp [S]
      rw [Finset.erase_eq_of_notMem hj]
      omega
  obtain ⟨T, hTS, hcard⟩ := Finset.exists_subset_card_eq hS
  let e : Fin 3 ≃ T := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let s : Fin 3 → Fin n := fun x => (e x).val
  have hs : Function.Injective s := fun a b hab => e.injective (Subtype.ext hab)
  let f : Fin n → Fin 3 := fun a => if ha : ∃ x, s x = a then Classical.choose ha else 0
  refine ⟨f, fun x => ⟨s x, ?_, ?_, ?_⟩⟩
  · have h := hTS (e x).property
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1
  · have h := hTS (e x).property
    exact (Finset.mem_erase.mp h).1
  · have he : ∃ y, s y = s x := ⟨x, rfl⟩
    unfold f
    rw [dite_eq_left he]
    exact hs (Classical.choose_spec he)

private def colorBit {n : ℕ} (f : Fin n → Fin 3)
    (e : {ij : Fin n × Fin n // ij.1 < ij.2}) : ZMod 2 :=
  if f e.val.1 = f e.val.2 then 1 else 0

private theorem mixedColorBit {n : ℕ} {i j : Fin n} (hij : i < j)
    (f : Fin n → Fin 3) (e : {ij : Fin n × Fin n // ij.1 < ij.2}) :
    let paint := fun (a b : Fin 3) (x : Fin n) => if x = i then a else if x = j then b else f x
    colorBit (paint 0 0) e - colorBit (paint 0 2) e -
      colorBit (paint 1 0) e + colorBit (paint 1 2) e =
      if e = ⟨(i,j), hij⟩ then 1 else 0 := by
  classical
  obtain ⟨⟨x,y⟩,hxy⟩ := e
  have hne : i ≠ j := ne_of_lt hij
  have hxyne : x ≠ y := ne_of_lt hxy
  dsimp only
  unfold colorBit
  dsimp only
  by_cases hx : x = i
  · subst x
    by_cases hy : y = j
    · subst y
      simp [hne.symm]
    · have hyi : y ≠ i := hxyne.symm
      have he : (⟨(i,y), hxy⟩ : {ij : Fin n × Fin n // ij.1 < ij.2}) ≠ ⟨(i,j),hij⟩ :=
        fun eq => hy (congrArg (fun e => e.val.2) eq)
      simp [hy, hyi, he]
      ring_nf <;> simp [show (2 : ZMod 2) = 0 by decide]
  · have he : (⟨(x,y), hxy⟩ : {ij : Fin n × Fin n // ij.1 < ij.2}) ≠ ⟨(i,j),hij⟩ :=
      fun eq => hx (congrArg (fun e => e.val.1) eq)
    by_cases hxj : x = j
    · subst x
      have hyi : y ≠ i := fun h => (not_lt_of_ge hij.le) (h ▸ hxy)
      simp [hne.symm, hyi, hxyne.symm, he]
      ring_nf <;> simp [show (2 : ZMod 2) = 0 by decide]
    · by_cases hy : y = i
      · subst y
        simp [hx, hxj, he]
        ring_nf <;> simp [show (2 : ZMod 2) = 0 by decide]
      · by_cases hyj : y = j
        · subst y
          simp [hx, hxj, hne.symm, he]
          ring_nf <;> simp [show (2 : ZMod 2) = 0 by decide]
        · simp [hx, hxj, hy, hyj, he]
          ring_nf <;> simp [show (2 : ZMod 2) = 0 by decide]

private theorem singletonParityWitness {n p c : ℕ} (hn : 5 ≤ n)
    {F : (Fin p → ℤ) → Prop}
    (u v : {ij : Fin n × Fin n // ij.1 < ij.2} → Fin p) (g : Fin p → Fin c)
    (hlip : ∀ h, F h → ∀ e, |h (v e) - h (u e)| ≤ 1)
    (hpar : ∀ h h', F h → F h' → ∀ i j, g i = g j →
      (h j - h i) % 2 = (h' j - h' i) % 2)
    (hrep : ∀ X : Finset {ij : Fin n × Fin n // ij.1 < ij.2},
      (∃ H, F H ∧ ∀ e, H (u e) = H (v e) → e ∈ X) ↔
        ∃ f : Fin n → Fin 3, ∀ e : {ij : Fin n × Fin n // ij.1 < ij.2},
          f e.val.1 = f e.val.2 → e ∈ X)
    (e₀ : {ij : Fin n × Fin n // ij.1 < ij.2}) :
    ∃ φ : Fin c → ZMod 2, ∀ e,
      φ (g (v e)) - φ (g (u e)) = if e = e₀ then 1 else 0 := by
  classical
  let i := e₀.val.1
  let j := e₀.val.2
  obtain ⟨f, hf⟩ := spareColors hn i j
  let paint := fun (a b : Fin 3) (x : Fin n) => if x = i then a else if x = j then b else f x
  have onto (a b : Fin 3) : Function.Surjective (paint a b) := by
    intro z
    obtain ⟨x, hi, hj, hz⟩ := hf z
    exact ⟨x, by simp [paint, hi, hj, hz]⟩
  obtain ⟨h00, p00, e00⟩ := liftMask hrep (paint 0 0) (onto _ _)
  obtain ⟨h01, p01, e01⟩ := liftMask hrep (paint 0 2) (onto _ _)
  obtain ⟨h10, p10, e10⟩ := liftMask hrep (paint 1 0) (onto _ _)
  obtain ⟨h11, p11, e11⟩ := liftMask hrep (paint 1 2) (onto _ _)
  let d (x : Fin p) : ZMod 2 := ((h00 x - h01 x : ℤ) : ZMod 2) +
    ((h11 x - h10 x : ℤ) : ZMod 2)
  have equalOnFiber (x y : Fin p) (he : g x = g y) : d x = d y := by
    have h₁ := (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr (hpar h00 h01 p00 p01 x y he)
    have h₂ := (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr (hpar h11 h10 p11 p10 x y he)
    dsimp [d]
    push_cast at *
    linear_combination -h₁ - h₂
  let φ (a : Fin c) : ZMod 2 := if ha : ∃ x, g x = a then d (Classical.choose ha) else 0
  have hφ (x : Fin p) : φ (g x) = d x := by
    have hx : ∃ y, g y = g x := ⟨x, rfl⟩
    dsimp only [φ]
    rw [dite_eq_left hx]
    exact equalOnFiber _ _ (Classical.choose_spec hx)
  refine ⟨φ, fun e => ?_⟩
  rw [hφ, hφ]
  have left := maskDifference u v h00 h01 (hlip _ p00) (hlip _ p01) e
  have right := maskDifference u v h11 h10 (hlip _ p11) (hlip _ p10) e
  rw [if_congr (e00 e) rfl rfl, if_congr (e01 e) rfl rfl] at left
  rw [if_congr (e11 e) rfl rfl, if_congr (e10 e) rfl rfl] at right
  have hw := mixedColorBit e₀.property f e
  change colorBit (paint 0 0) e - colorBit (paint 0 2) e -
    colorBit (paint 1 0) e + colorBit (paint 1 2) e = _ at hw
  unfold colorBit at hw
  dsimp only [d]
  linear_combination hw - left - right

private theorem parityBounds {E A : Type} [Fintype E] [Fintype A] [DecidableEq E] [DecidableEq A]
    (a₀ : A) (u v : E → A)
    (h : ∀ i : E, ∃ φ : A → ZMod 2, ∀ e,
      φ (v e) - φ (u e) = if e = i then 1 else 0) :
    Fintype.card E + 1 ≤ Fintype.card A ∧
      ∀ S : Finset E, S.Nonempty → ∃ a : A,
        Odd ((S.filter (fun e => u e = a)).card + (S.filter (fun e => v e = a)).card) := by
  classical
  choose φ hφ using h
  constructor
  · let Ψ (q : A → ZMod 2) : (E → ZMod 2) × ZMod 2 :=
      (fun e => q (v e) - q (u e), q a₀)
    have hsurj : Function.Surjective Ψ := by
      rintro ⟨f,z⟩
      let base (a : A) : ZMod 2 := ∑ i : E, f i * φ i a
      refine ⟨fun a => base a + (z - base a₀), Prod.ext ?_ (by dsimp [Ψ]; ring)⟩
      funext e
      change base (v e) + (z - base a₀) - (base (u e) + (z - base a₀)) = f e
      rw [add_sub_add_right_eq_sub]
      dsimp only [base]
      rw [← Finset.sum_sub_distrib]
      simp_rw [← mul_sub, hφ, mul_ite, mul_one, mul_zero]
      simp
    have hcard := Fintype.card_le_of_surjective Ψ hsurj
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_succ] at hcard
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hcard
  · intro S hS
    obtain ⟨i, hi⟩ := hS
    by_contra! hn
    have negID (x : ZMod 2) : -x = x := by
      calc
        -x = -(1 : ZMod 2) * x := by ring
        _ = x := by rw [show -(1 : ZMod 2) = 1 by decide, one_mul]
    have fiber (f : E → A) :
        ∑ e ∈ S, φ i (f e) =
          ∑ a : A, ((S.filter (fun e => f e = a)).card : ZMod 2) * φ i a := by
      rw [← Finset.sum_fiberwise' S f (φ i)]
      simp [nsmul_eq_mul]
    have hsum : ∑ e ∈ S, (φ i (v e) - φ i (u e)) = 0 := by
      rw [Finset.sum_sub_distrib, fiber v, fiber u, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero
      intro a _
      rw [sub_eq_add_neg, negID, ← add_mul, ← Nat.cast_add, add_comm ((S.filter fun e => v e = a).card)]
      rw [show ((↑((S.filter fun e => u e = a).card + (S.filter fun e => v e = a).card)) : ZMod 2) = 0
        from (hn a).natCast_zmod_two]
      rw [zero_mul]
    simp [hφ, hi] at hsum

private theorem cardOrderedPairs (n : ℕ) :
    Fintype.card {ij : Fin n × Fin n // ij.1 < ij.2} = n.choose 2 := by
  classical
  let f : {ij : Fin n × Fin n // ij.1 < ij.2} → {e : Sym2 (Fin n) // ¬e.IsDiag} :=
    fun ⟨⟨i,j⟩,h⟩ => ⟨s(i,j), by simpa using ne_of_lt h⟩
  have hI : Function.Injective f := by
    rintro ⟨⟨a,b⟩,hab⟩ ⟨⟨x,y⟩,hxy⟩ he
    have he' : s(a,b) = s(x,y) := congrArg Subtype.val he
    rcases (Sym2.mk_eq_mk_iff (p := (a,b)) (q := (x,y))).mp he' with h | h
    · exact Subtype.ext h
    · change (a,b) = (y,x) at h
      cases Prod.mk.inj h with
      | intro h1 h2 =>
        subst y
        subst x
        exact (not_lt_of_ge hab.le hxy).elim
  have hS : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b =>
      rcases lt_trichotomy a b with h | rfl | h
      · exact ⟨⟨(a,b),h⟩, rfl⟩
      · exact (he (by simp)).elim
      · exact ⟨⟨(b,a),h⟩, Subtype.ext (by exact Sym2.eq_swap)⟩
  rw [Fintype.card_congr (Equiv.ofBijective f ⟨hI,hS⟩)]
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

end PEqualNP.Outside.L_lib_2790_aux

open PEqualNP.Outside.L_lib_2790_aux in
theorem PEqualNP.Outside.L_lib_2790 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n p c : ℕ, 5 ≤ n →
  let V := Fin p
  let E := {ij : Fin n × Fin n // ij.1 < ij.2}
  ∀ (F : (V → ℤ) → Prop) (u v : E → V) (g : V → Fin c),
    (∀ h, F h → ∀ e, |h (v e) - h (u e)| ≤ 1) →
    (∀ h h', F h → F h' → ∀ i j, g i = g j →
      (h j - h i) % 2 = (h' j - h' i) % 2) →
    (∀ X : Finset E,
      (∃ h, F h ∧ ∀ e, h (u e) = h (v e) → e ∈ X) ↔
        ∃ f : Fin n → Fin 3, ∀ e : E, f e.val.1 = f e.val.2 → e ∈ X) →
    Nat.choose n 2 + 1 ≤ c ∧
      ∀ S : Finset E, S.Nonempty → ∃ a : Fin c,
        Odd ((S.filter (fun e => g (u e) = a)).card + (S.filter (fun e => g (v e) = a)).card)) := by

  classical
  dsimp only
  intro n p c hn F u v g h₁ h₂ h₃
  let E := {ij : Fin n × Fin n // ij.1 < ij.2}
  let e₀ : E := ⟨(⟨0, by omega⟩,⟨1, by omega⟩), by change 0 < 1; omega⟩
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have hw (i : E) : ∃ φ : Fin c → ZMod 2, ∀ e : E,
      φ (g (v e)) - φ (g (u e)) = if e = i then 1 else 0 := by
    obtain ⟨φ, hφ⟩ := singletonParityWitness hn u v g h₁ h₂ h₃ i
    refine ⟨φ, fun e => ?_⟩
    by_cases hi : e = i <;> simpa [hi] using hφ e
  have h := parityBounds (g (u e₀)) (g ∘ u) (g ∘ v) hw
  refine ⟨?_, h.2⟩
  have hc : Fintype.card E = n.choose 2 := by
    simpa only [← Nat.card_eq_fintype_card] using cardOrderedPairs n
  have hb : Fintype.card E + 1 ≤ Fintype.card (Fin c) := h.1
  simpa only [hc, Fintype.card_fin] using hb
