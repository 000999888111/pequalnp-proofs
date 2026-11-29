import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3281
open Finset

private theorem countQuot {k n : ℕ} (S : Submodule (ZMod 2) (Fin k → ZMod 2))
    (f : (Fin k → ZMod 2) → Fin (2 ^ n))
    (hf : ∀ x y, f x = f y → x - y ∈ S) :
    Module.finrank (ZMod 2) ((Fin k → ZMod 2) ⧸ S) ≤ n ∧
    (Module.finrank (ZMod 2) ((Fin k → ZMod 2) ⧸ S) = n →
      ∀ x y, f x = f y ↔ x - y ∈ S) := by
  classical
  let g (i : Fin (2 ^ n)) : (Fin k → ZMod 2) ⧸ S :=
    if hi : ∃ x, f x = i then S.mkQ hi.choose else 0
  have hg (x) : g (f x) = S.mkQ x := by
    have he : ∃ y, f y = f x := ⟨x, rfl⟩
    simp only [g, dite_eq_left he]
    exact (Submodule.Quotient.eq S).2 (hf _ _ he.choose_spec)
  have hs : Function.Surjective g := by
    intro z
    obtain ⟨x, rfl⟩ := S.mkQ_surjective z
    exact ⟨f x, hg x⟩
  let := Fintype.ofFinite ((Fin k → ZMod 2) ⧸ S)
  have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := (Fin k → ZMod 2) ⧸ S)
  rw [ZMod.card] at hc
  constructor
  · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
    simpa only [hc, Fintype.card_fin] using Fintype.card_le_of_surjective g hs
  · intro hn x y
    have hi : Function.Injective g :=
      (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by simp [hc, hn]))).2 hs
    exact ⟨hf x y, fun hm => hi (by rw [hg, hg]; exact (Submodule.Quotient.eq S).2 hm)⟩

theorem cosets (k a b : ℕ) (hab : a + b = k) (l : (Fin k → ZMod 2) → Fin (2 ^ a)) (r : (Fin k → ZMod 2) → Fin (2 ^ b))
    (p : (Fin k → ZMod 2) → Fin (2 ^ b) → ZMod 2) (q : (Fin k → ZMod 2) → Fin (2 ^ a) → ZMod 2)
    (h : ∀ x y : Fin k → ZMod 2, ∑ i, x i * y i = p x (r y) + q y (l x)) :
    ∃ A B : Submodule (ZMod 2) (Fin k → ZMod 2), Module.finrank (ZMod 2) A = b ∧ Module.finrank (ZMod 2) B = a ∧
      (∀ x x', l x = l x' ↔ x - x' ∈ A) ∧ ∀ y y', r y = r y' ↔ y - y' ∈ B := by
  classical
  let D : Set (Fin k → ZMod 2) := {z | ∃ x x', l x = l x' ∧ z = x - x'}
  let A := Submodule.span (ZMod 2) D
  let e := dotProductEquiv (ZMod 2) (Fin k)
  let B := A.dualAnnihilator.map e.symm.toLinearMap
  have hl (x x') (hx : l x = l x') : x - x' ∈ A :=
    Submodule.subset_span (show x - x' ∈ D from ⟨x, x', hx, rfl⟩)
  have hr (y y') (hy : r y = r y') : y - y' ∈ B := by
    refine ⟨e (y - y'), ?_, e.symm_apply_apply _⟩
    apply (Submodule.mem_dualAnnihilator _).2
    suffices hs : A ≤ (e (y - y')).ker from fun w hw => hs hw
    apply Submodule.span_le.mpr
    rintro z ⟨x, x', hx, rfl⟩
    change dotProduct (y - y') (x - x') = 0
    rw [dotProduct_comm, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    simp only [dotProduct, h, hx, hy]
    abel
  obtain ⟨h₁, h₂⟩ := countQuot A l hl
  obtain ⟨h₃, h₄⟩ := countQuot B r hr
  have ha := A.finrank_quotient_add_finrank
  have hb := B.finrank_quotient_add_finrank
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq A
  have he := (e.symm.submoduleMap A.dualAnnihilator).finrank_eq
  change Module.finrank (ZMod 2) A.dualAnnihilator = Module.finrank (ZMod 2) B at he
  rw [Module.finrank_fin_fun] at ha hb hd
  exact ⟨A, B, by omega, by omega, h₂ (by omega), h₄ (by omega)⟩

end PEqualNP.Outside.L_lib_3281

namespace PEqualNP.Outside.L_lib_3281
open Finset

section
variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W] [DecidableEq W]
private abbrev space (P : Submodule (ZMod 2) W) (S : Finset W) :=
  Submodule.span (ZMod 2) (S : Set W) ⊔ P
private noncomputable abbrev dim (P : Submodule (ZMod 2) W) := Module.finrank (ZMod 2) P
private noncomputable abbrev rankAt (P : Submodule (ZMod 2) W) (S : Finset W) := dim (space P S)
private abbrev bound (E : Finset W) (P Q : Submodule (ZMod 2) W) (m : ℕ) :=
  ∀ X ⊆ E, dim P + dim Q + m ≤ rankAt P X + rankAt Q (E \ X)
private lemma subRank (P : Submodule (ZMod 2) W) (S T : Finset W) :
    rankAt P (S ∪ T) + rankAt P (S ∩ T) ≤ rankAt P S + rankAt P T := by
  have hu : space P (S ∪ T) = space P S ⊔ space P T := by
    simp [space, Submodule.span_union, sup_assoc, sup_left_comm, sup_comm]
  have mono : Monotone (space P) := fun _ _ h => sup_le_sup_right (Submodule.span_mono h) _
  have hi := Submodule.finrank_mono (le_inf (mono (inter_subset_left (s₁ := S) (s₂ := T))) (mono (inter_subset_right (s₁ := S) (s₂ := T))))
  unfold rankAt dim
  rw [hu, ← Submodule.finrank_sup_add_finrank_inf_eq (space P S) (space P T)]
  exact Nat.add_le_add_left hi _
private abbrev extendBy (P : Submodule (ZMod 2) W) (e : W) :=
  P ⊔ Submodule.span (ZMod 2) {e}
omit [FiniteDimensional (ZMod 2) W] in
private lemma rankIns (P : Submodule (ZMod 2) W) (e : W) (S : Finset W) :
    rankAt P (insert e S) = rankAt (extendBy P e) S := by
  simp [rankAt, space, extendBy, Submodule.span_insert, sup_left_comm, sup_comm]
end

theorem inter {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W] [DecidableEq W] (E : Finset W) :
    ∀ (P Q : Submodule (ZMod 2) W) (m : ℕ),
      (∀ X ⊆ E, Module.finrank (ZMod 2) P + Module.finrank (ZMod 2) Q + m ≤
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (X : Set W) ⊔ P : Submodule (ZMod 2) W) +
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ((E \ X : Finset W) : Set W) ⊔ Q : Submodule (ZMod 2) W)) →
      ∃ J ⊆ E, J.card = m ∧ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (J : Set W) ⊔ P : Submodule (ZMod 2) W) = Module.finrank (ZMod 2) P + m ∧
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (J : Set W) ⊔ Q : Submodule (ZMod 2) W) = Module.finrank (ZMod 2) Q + m := by
  classical
  induction E using Finset.strongInduction with
  | H E ih =>
    intro P Q m h
    change bound E P Q m at h
    cases m with
    | zero =>
      have h0 : Submodule.span (ZMod 2) ((∅ : Finset W) : Set W) = ⊥ := by
        rw [Finset.coe_empty, Submodule.span_empty]
      refine ⟨∅, empty_subset _, rfl, ?_, ?_⟩ <;> rw [h0, bot_sup_eq, Nat.add_zero]
    | succ k =>
      have pick : ∃ e ∈ E, e ∉ P ∧ e ∉ Q := by
        by_contra! bad
        let X := E.filter (fun x => x ∈ P)
        have a : space P X = P := sup_eq_right.mpr (Submodule.span_le.mpr (fun x hx => (mem_filter.mp hx).2))
        have b : space Q (E \ X) = Q := by
          apply sup_eq_right.mpr
          apply Submodule.span_le.mpr
          intro x hx
          obtain ⟨hxE, hxX⟩ := mem_sdiff.mp hx
          exact bad x hxE (fun hxP => hxX (mem_filter.mpr ⟨hxE, hxP⟩))
        have hh := h X (filter_subset _ _)
        unfold rankAt at hh
        rw [a, b] at hh
        omega
      obtain ⟨e, he, hp, hq⟩ := pick
      let D := E.erase e
      have hd : D ⊂ E := erase_ssubset he
      by_cases del : bound D P Q (k+1)
      · obtain ⟨J, hj, hr⟩ := ih D hd P Q _ del
        exact ⟨J, hj.trans hd.le, hr⟩
      have dp : dim (extendBy P e) = dim P + 1 := Submodule.finrank_sup_span_singleton hp
      have dq : dim (extendBy Q e) = dim Q + 1 := Submodule.finrank_sup_span_singleton hq
      have con : bound D (extendBy P e) (extendBy Q e) k := by
        by_contra fail
        unfold bound at del fail
        push Not at del fail
        obtain ⟨X, hx, bx⟩ := del
        obtain ⟨Y, hy, byy⟩ := fail
        have eq1 : insert e (D \ Y) = E \ Y := by
          ext z
          have := @hy z
          simp_all only [D, mem_insert, mem_sdiff, mem_erase]
          grind
        rw [dp, dq, ← rankIns, ← rankIns, eq1] at byy
        have p := subRank P X (insert e Y)
        have q := subRank Q (D \ X) (E \ Y)
        have ex : e ∉ X := fun h => (mem_erase.mp (hx h)).1 rfl
        have u : X ∪ insert e Y = insert e (X ∪ Y) := by ext; simp
        have i : X ∩ insert e Y = X ∩ Y := by ext; simp; grind
        have v : (D \ X) ∪ (E \ Y) = E \ (X ∩ Y) := by
          ext z
          have := @hy z
          simp_all only [D, mem_union, mem_inter, mem_sdiff, mem_erase]
          grind
        have j : (D \ X) ∩ (E \ Y) = E \ insert e (X ∪ Y) := by
          ext z
          simp only [D, mem_inter, mem_sdiff, mem_erase, mem_insert, mem_union]
          tauto
        rw [u, i] at p
        rw [v, j] at q
        have h₁ := h (X ∩ Y) ((show X ∩ Y ⊆ X from inter_subset_left).trans (hx.trans hd.le))
        have h₂ := h (insert e (X ∪ Y)) (insert_subset he (union_subset (hx.trans hd.le) (hy.trans hd.le)))
        omega
      obtain ⟨J, hj, hc, ha, hb⟩ := ih D hd _ _ k con
      have hn : e ∉ J := fun h => (mem_erase.mp (hj h)).1 rfl
      refine ⟨insert e J, insert_subset he (hj.trans hd.le), by rw [card_insert_of_notMem hn, hc], ?_, ?_⟩
      · change rankAt P (insert e J) = dim P + (k+1)
        change rankAt (extendBy P e) J = dim (extendBy P e) + k at ha
        rw [rankIns, ha, dp]
        omega
      · change rankAt Q (insert e J) = dim Q + (k+1)
        change rankAt (extendBy Q e) J = dim (extendBy Q e) + k at hb
        rw [rankIns, hb, dq]
        omega

end PEqualNP.Outside.L_lib_3281

namespace PEqualNP.Outside.L_lib_3281
open Finset

theorem ext_inj {n : ℕ} (S : Finset ℕ) (hN : S.card ≤ n) (C : Finset ℕ) (hC : C ⊆ S) (g : ℕ → Fin n) (hg : Set.InjOn g C) :
    ∃ ψ : ℕ → Fin n, Set.InjOn ψ (S) ∧ ∀ x ∈ C, ψ x = g x := by
  classical
  have key : ∀ F : Finset ℕ, F ⊆ S → Disjoint F C → ∃ ψ : ℕ → Fin n, Set.InjOn ψ ((C ∪ F : Finset ℕ) : Set ℕ) ∧ ∀ x ∈ C, ψ x = g x := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _ _; exact ⟨g, by simpa using hg, fun _ _ => rfl⟩
    | @insert a F ha ih =>
      intro hF hd
      obtain ⟨ψ, h1, h2⟩ := ih (fun x hx => hF (mem_insert_of_mem hx)) (disjoint_of_subset_left (subset_insert _ _) hd)
      have haC : a ∉ C := disjoint_left.1 hd (mem_insert_self _ _)
      have haU : a ∉ C ∪ F := by rw [mem_union, not_or]; exact ⟨haC, ha⟩
      have hlt : ((C ∪ F).image ψ).card < Fintype.card (Fin n) := by
        refine lt_of_le_of_lt card_image_le ?_
        have : (insert a (C ∪ F)).card ≤ (S).card := card_le_card (insert_subset (hF (mem_insert_self _ _)) (union_subset hC fun x hx => hF (mem_insert_of_mem hx)))
        rw [card_insert_of_notMem haU] at this
        rw [Fintype.card_fin]; omega
      obtain ⟨z, hz⟩ : ∃ z, z ∉ (C ∪ F).image ψ := by
        by_contra hall
        push Not at hall
        have : (univ : Finset (Fin n)).card ≤ _ := card_le_card fun z _ => hall z
        rw [card_univ] at this; omega
      refine ⟨Function.update ψ a z, ?_, fun x hx => ?_⟩
      · intro x hx y hy e
        have mx : x = a ∨ x ∈ C ∪ F := by
          have := mem_coe.1 hx
          rw [union_insert] at this; exact mem_insert.1 this
        have my : y = a ∨ y ∈ C ∪ F := by
          have := mem_coe.1 hy
          rw [union_insert] at this; exact mem_insert.1 this
        have ne : ∀ x ∈ C ∪ F, x ≠ a := fun x hx e => haU (e ▸ hx)
        rcases mx with mx | mx <;> rcases my with my | my
        · rw [mx, my]
        · rw [mx, Function.update_self, Function.update_of_ne (ne y my)] at e
          exact absurd (mem_image.2 ⟨y, my, e.symm⟩) hz
        · rw [my, Function.update_self, Function.update_of_ne (ne x mx)] at e
          exact absurd (mem_image.2 ⟨x, mx, e⟩) hz
        · rw [Function.update_of_ne (ne x mx), Function.update_of_ne (ne y my)] at e
          exact h1 (mem_coe.2 mx) (mem_coe.2 my) e
      · rw [Function.update_of_ne (fun e => haC (by rw [← e]; exact hx))]; exact h2 x hx
  obtain ⟨ψ, h1, h2⟩ := key (S \ C) sdiff_subset sdiff_disjoint
  refine ⟨ψ, ?_, h2⟩
  rwa [union_sdiff_of_subset hC] at h1

theorem good_iff {n : ℕ} (D : Finset (Fin n × Fin n)) (s t : Fin n) (len : ℕ) (hodd : len % 2 = 1) (f : Bool → ℕ → Fin n ⊕ Fin n)
    (inj : ∀ j p j' p', p ≤ len → p' ≤ len → f j p = f j' p' → j = j' ∧ p = p')
    (hs : f false 0 = Sum.inl s) (jt : Bool) (ht : f jt len = Sum.inr t)
    (hadj : ∀ j p, p < len → ∃ x ∈ D, (f j p = Sum.inl x.1 ∧ f j (p + 1) = Sum.inr x.2) ∨ (f j p = Sum.inr x.2 ∧ f j (p + 1) = Sum.inl x.1))
    (hcard : D.card ≤ 2 * len) :
    (∃ (c p : Fin 3) (l r : Fin n → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧ (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ x ∈ D, l x.1 ≠ r x.2) ↔ jt = true := by
  classical
  haveI : Nonempty (Fin n × Fin n) := ⟨(s, t)⟩
  choose! ed hed1 hed2 using hadj
  constructor
  · rintro ⟨c, p0, l, r, hcp, hls, hrt, hc, hD⟩
    by_contra hj
    have hj : jt = false := by simpa using hj
    subst hj
    let col : Fin n ⊕ Fin n → Fin 3 := Sum.elim l r
    have hcol : ∀ p ≤ len, (col (f false p) = p0) ↔ p % 2 = 1 := by
      intro p
      induction p with
      | zero => intro _; rw [hs]; simp [col, hls]
      | succ p ih =>
        intro hp
        have h1 := ih (by omega)
        have hne : col (f false p) ≠ col (f false (p + 1)) := by
          rcases hed2 false p (by omega) with ⟨a, b⟩ | ⟨a, b⟩
          · rw [a, b]; exact hD _ (hed1 false p (by omega))
          · rw [a, b]; exact (hD _ (hed1 false p (by omega))).symm
        have nc : ∀ v, col v ≠ c := by intro v; cases v <;> simp [col, hc]
        have n1 := nc (f false p); have n2 := nc (f false (p + 1))
        generalize col (f false p) = a at *
        generalize col (f false (p + 1)) = b at *
        by_cases hpo : p % 2 = 1
        · have := h1.2 hpo
          subst this
          constructor
          · intro e; exact absurd e.symm hne
          · intro e; omega
        · have ha : a ≠ p0 := fun e => hpo (h1.1 e)
          have : b = p0 := by
            clear nc h1 ih hls hrt hc hD
            revert hcp hne n1 n2 ha
            revert a b c p0
            decide
          exact ⟨fun _ => by omega, fun _ => this⟩
    have := (hcol len le_rfl).2 hodd
    rw [ht] at this
    exact hrt this
  · intro hj
    subst hj
    let P1 : Finset (Fin n ⊕ Fin n) := ((range (len + 1)).filter fun p => p % 2 = 1).image (f false) ∪ ((range (len + 1)).filter fun p => p % 2 = 0).image (f true)
    have mP : ∀ j p, p ≤ len → (f j p ∈ P1 ↔ (p % 2 = 1 ↔ j = false)) := by
      intro j p hp
      simp only [P1, mem_union, mem_image, mem_filter, mem_range]
      constructor
      · rintro (⟨p', ⟨h1, h2⟩, e⟩ | ⟨p', ⟨h1, h2⟩, e⟩)
        · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) hp e
          subst e1; subst e2; simp [h2]
        · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) hp e
          subst e1; subst e2; simp [h2]
      · intro h
        cases j
        · left; exact ⟨p, ⟨by omega, by simpa using h⟩, rfl⟩
        · right; refine ⟨p, ⟨by omega, ?_⟩, rfl⟩
          have : ¬ p % 2 = 1 := by simpa using h
          omega
    have all : ∀ x ∈ D, ∃ j p, p < len ∧ ed j p = x := by
      let I : Finset (Bool × ℕ) := univ ×ˢ range len
      have hinj : Set.InjOn (fun z : Bool × ℕ => ed z.1 z.2) I := by
        rintro ⟨j, p⟩ hz ⟨j', p'⟩ hz' e
        have hp : p < len := by simpa [I] using hz
        have hp' : p' < len := by simpa [I] using hz'
        dsimp only at e
        have q1 := hed2 j p hp
        have q2 := hed2 j' p' hp'
        rw [← e] at q2
        rcases q1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases q2 with ⟨a', b'⟩ | ⟨a', b'⟩
        · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) (by omega) (a.trans a'.symm)
          rw [e1, e2]
        · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) (by omega) (a.trans b'.symm)
          obtain ⟨e3, e4⟩ := inj _ _ _ _ (by omega) (by omega) (b.trans a'.symm)
          omega
        · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) (by omega) (a.trans b'.symm)
          obtain ⟨e3, e4⟩ := inj _ _ _ _ (by omega) (by omega) (b.trans a'.symm)
          omega
        · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) (by omega) (a.trans a'.symm)
          rw [e1, e2]
      have hsub : I.image (fun z => ed z.1 z.2) ⊆ D := by
        intro x hx
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
        exact hed1 _ _ (by simpa [I] using hz)
      have hc : (I.image fun z => ed z.1 z.2).card = 2 * len := by
        rw [card_image_of_injOn hinj]; simp [I]
      have heq := eq_of_subset_of_card_le hsub (by rw [hc]; exact hcard)
      intro x hx
      rw [← heq] at hx
      obtain ⟨z, hz, e⟩ := mem_image.1 hx
      exact ⟨z.1, z.2, by simpa [I] using hz, e⟩
    refine ⟨2, 1, fun i => if Sum.inl i ∈ P1 then 1 else 0, fun i => if Sum.inr i ∈ P1 then 1 else 0, by decide, ?_, ?_, fun i => ⟨?_, ?_⟩, fun x hx => ?_⟩
    · have := mP false 0 (by omega)
      rw [hs] at this
      dsimp only
      rw [if_neg (fun h => by have := this.1 h; simp at this)]; decide
    · have := mP true len le_rfl
      rw [ht] at this
      dsimp only
      rw [if_neg (fun h => by have := this.1 h; simp [hodd] at this)]; decide
    · dsimp only; split_ifs <;> decide
    · dsimp only; split_ifs <;> decide
    · obtain ⟨j, p, hp, rfl⟩ := all x hx
      have m1 := mP j p (by omega)
      have m2 := mP j (p + 1) (by omega)
      have hx : (f j p ∈ P1) ↔ ¬ (f j (p + 1) ∈ P1) := by
        rw [m1, m2]
        cases j <;> simp <;> omega
      rcases hed2 j p hp with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b] at hx
        dsimp only
        by_cases h : Sum.inl (ed j p).1 ∈ P1
        · rw [if_pos h, if_neg (hx.1 h)]; decide
        · rw [if_neg h, if_pos (by by_contra h'; exact h (hx.2 h'))]; decide
      · rw [a, b] at hx
        dsimp only
        by_cases h : Sum.inr (ed j p).2 ∈ P1
        · rw [if_pos h, if_neg (hx.1 h)]; decide
        · rw [if_neg h, if_pos (by by_contra h'; exact h (hx.2 h'))]; decide

theorem path_card {n : ℕ} (D : Finset (Fin n × Fin n)) (s t : Fin n) (len : ℕ) (f : Bool → ℕ → Fin n ⊕ Fin n)
    (inj : ∀ j p j' p', p ≤ len → p' ≤ len → f j p = f j' p' → j = j' ∧ p = p')
    (hadj : ∀ j p, p < len → ∃ x ∈ D, (f j p = Sum.inl x.1 ∧ f j (p + 1) = Sum.inr x.2) ∨ (f j p = Sum.inr x.2 ∧ f j (p + 1) = Sum.inl x.1)) :
    2 * len ≤ D.card := by
  haveI : Nonempty (Fin n × Fin n) := ⟨(s, t)⟩
  choose! ed hed1 hed2 using hadj
  let I : Finset (Bool × ℕ) := univ ×ˢ range len
  have hinj : Set.InjOn (fun z : Bool × ℕ => ed z.1 z.2) I := by
    rintro ⟨j, p⟩ hz ⟨j', p'⟩ hz' e
    have hp : p < len := by simpa [I] using hz
    have hp' : p' < len := by simpa [I] using hz'
    dsimp only at e
    have q1 := hed2 j p hp
    have q2 := hed2 j' p' hp'
    rw [← e] at q2
    rcases q1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases q2 with ⟨a', b'⟩ | ⟨a', b'⟩
    · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) (by omega) (a.trans a'.symm)
      rw [e1, e2]
    · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) (by omega) (a.trans b'.symm)
      obtain ⟨e3, e4⟩ := inj _ _ _ _ (by omega) (by omega) (b.trans a'.symm)
      omega
    · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) (by omega) (a.trans b'.symm)
      obtain ⟨e3, e4⟩ := inj _ _ _ _ (by omega) (by omega) (b.trans a'.symm)
      omega
    · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) (by omega) (a.trans a'.symm)
      rw [e1, e2]
  have hc : (I.image fun z => ed z.1 z.2).card = 2 * len := by
    rw [card_image_of_injOn hinj]; simp [I]
  rw [← hc]
  refine card_le_card fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
  exact hed1 _ _ (by simpa [I] using hz)

def sdB : List Bool := [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false]
def hB : List (ℕ × ℕ) := [(0, 14), (15, 14), (15, 16), (4, 16), (1, 17), (8, 17), (9, 2), (19, 18), (19, 20), (21, 20), (21, 22), (23, 22), (23, 24), (25, 24), (25, 26), (27, 26), (27, 28), (29, 28), (29, 30), (31, 30), (31, 32), (33, 32), (33, 3), (5, 10), (35, 34), (35, 36), (37, 36), (37, 38), (39, 38), (39, 40), (41, 40), (41, 42), (43, 42), (43, 44), (45, 44), (45, 6), (12, 7), (46, 11), (46, 47), (13, 47)]
def enB (b : Bool) : ℕ := if b then 34 else 18
def sgB : Bool → Bool → Bool → List ℕ
  | false, false, false => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 3, 1, 17, 8, 10, 5, 7, 12]
  | false, false, true => [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 6, 4, 16, 15, 14, 0, 2, 9, 11, 46, 47, 13]
  | false, true, false => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 3, 1, 17, 8, 11, 46, 47, 13]
  | false, true, true => [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 6, 4, 16, 15, 14, 0, 2, 9, 10, 5, 7, 12]
  | true, false, false => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 3, 0, 14, 15, 16, 4, 7, 12]
  | true, false, true => [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 6, 5, 10, 8, 17, 1, 2, 9, 11, 46, 47, 13]
  | true, true, false => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 3, 0, 14, 15, 16, 4, 7, 12]
  | true, true, true => [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 6, 5, 10, 9, 2, 1, 17, 8, 11, 46, 47, 13]

def nb (b : Bool) : ℕ := if b then 1 else 0
theorem nb_lt (b : Bool) : nb b < 2 := by cases b <;> decide
theorem nb_inj {a b : Bool} (h : nb a = nb b) : a = b := by revert h; cases a <;> cases b <;> decide

theorem B_len : ∀ x y b, (sgB x y b).length = 24 := by decide
theorem B_lt : ∀ x y b, ∀ r < 24, (sgB x y b).getD r 0 < 48 := by decide
theorem B_inj : ∀ x y b b', ∀ r < 24, ∀ r' < 24, (sgB x y b).getD r 0 = (sgB x y b').getD r' 0 → b = b' ∧ r = r' := by decide +kernel
theorem B_first : ∀ x y b, (sgB x y b).getD 0 0 = enB b := by decide
theorem B_last : ∀ x y b, (sgB x y b).getD 23 0 = 12 + nb (xor b (!x && y)) := by decide
theorem B_adj : ∀ x y b, ∀ r < 23, let u := (sgB x y b).getD r 0; let v := (sgB x y b).getD (r + 1) 0
    sdB.getD v false = !(sdB.getD u false) ∧ let a := if sdB.getD u false then u else v; let c := if sdB.getD u false then v else u
    ((a, c) ∈ hB ∨ ∃ q < 3, ∃ ε : Bool, a = 4 * q + nb ε ∧ c = 4 * q + 2 + nb (xor ε (if q = 2 then y else x))) := by decide +kernel
theorem hB_c : ∀ z ∈ hB, z.1 < 48 ∧ z.2 < 48 ∧ ¬ (z.1 < 12 ∧ z.2 < 12 ∧ z.1 / 4 = z.2 / 4) := by decide
theorem enB_c : ∀ b, 12 ≤ enB b ∧ enB b < 48 ∧ sdB.getD (enB b) false = false := by decide
theorem sd_port : ∀ b, sdB.getD (12 + nb b) false = true := by decide

end PEqualNP.Outside.L_lib_3281

namespace PEqualNP.Outside.L_lib_3281
open Finset

def off (i : ℕ) : ℕ := 2 + 48 * i
def pt (i : ℕ) (b : Bool) : ℕ := if i = 0 then nb b else off (i - 1) + (12 + nb b)
def fl (k q : ℕ) (b : Bool) : ℕ := off k + (2 * q + nb b)
theorem xor_cancel {a b c : Bool} (h : xor a c = xor b c) : a = b := by revert h; cases a <;> cases b <;> cases c <;> decide

theorem B_side : ∀ c < 3, ∀ e : Bool, sdB.getD (4 * c + nb e) false = true ∧ sdB.getD (4 * c + 2 + nb e) false = false := by decide
theorem hB_sd : ∀ z ∈ hB, sdB.getD z.1 false = true ∧ sdB.getD z.2 false = false := by decide

def fe (k q : ℕ) (b : Bool) : ℕ × ℕ := if q % 2 = 0 then (fl k (q + 1) b, fl k q b) else (fl k q b, fl k (q + 1) b)

def hE (k M : ℕ) : Finset (ℕ × ℕ) :=
  ((range k).biUnion fun i => hB.toFinset.image (fun z => (off i + z.1, off i + z.2)) ∪ univ.image fun b => (pt i b, off i + enB b)) ∪
  ((univ.image fun b => (pt k b, fl k 0 b)) ∪ (range (M - 1) ×ˢ (univ : Finset Bool)).image fun z => fe k z.1 z.2)

theorem hE_card (k M : ℕ) (hM : 0 < M) : (hE k M).card ≤ 42 * k + 2 * M := by
  have hb : hB.toFinset.card ≤ 40 := by decide
  have hu : ∀ g : Bool → ℕ × ℕ, ((univ : Finset Bool).image g).card ≤ 2 := fun g => card_image_le.trans (by rw [card_univ, Fintype.card_bool])
  unfold hE
  have a1 : ((range k).biUnion fun i => hB.toFinset.image (fun z => (off i + z.1, off i + z.2)) ∪ univ.image fun b => (pt i b, off i + enB b)).card ≤ 42 * k := by
    refine card_biUnion_le.trans ?_
    have : ∀ i ∈ range k, (hB.toFinset.image (fun z => (off i + z.1, off i + z.2)) ∪ univ.image fun b => (pt i b, off i + enB b)).card ≤ 42 := fun i _ =>
      (card_union_le _ _).trans (add_le_add (card_image_le.trans hb) (hu _))
    have := sum_le_sum this
    rw [sum_const, card_range, smul_eq_mul] at this
    omega
  have a2 : ((range (M - 1) ×ˢ (univ : Finset Bool)).image fun z => fe k z.1 z.2).card ≤ (M - 1) * 2 := by
    refine card_image_le.trans ?_
    rw [card_product, card_range, card_univ, Fintype.card_bool]
  have a3 := hu fun b => (pt k b, fl k 0 b)
  refine (card_union_le _ _).trans ((add_le_add a1 ((card_union_le _ _).trans (add_le_add a3 a2))).trans ?_)
  omega

def lid (T : ℕ) (ε : Bool) : ℕ := off (T / 3) + (4 * (T % 3) + nb ε)
def rid (T : ℕ) (ε : Bool) : ℕ := off (T / 3) + (4 * (T % 3) + 2 + nb ε)

theorem hE_cases (k M : ℕ) (z : ℕ × ℕ) (hz : z ∈ hE k M) :
    (∃ i < k, ∃ y ∈ hB, z = (off i + y.1, off i + y.2)) ∨ (∃ i < k, ∃ b, z = (pt i b, off i + enB b)) ∨ (∃ b, z = (pt k b, fl k 0 b)) ∨ ∃ q < M - 1, ∃ b, z = fe k q b := by
  unfold hE at hz
  rcases mem_union.1 hz with h | h
  · obtain ⟨i, hi, h⟩ := mem_biUnion.1 h
    rcases mem_union.1 h with h | h
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      exact Or.inl ⟨i, mem_range.1 hi, y, List.mem_toFinset.1 hy, rfl⟩
    · obtain ⟨b, _, rfl⟩ := mem_image.1 h
      exact Or.inr (Or.inl ⟨i, mem_range.1 hi, b, rfl⟩)
  · rcases mem_union.1 h with h | h
    · obtain ⟨b, _, rfl⟩ := mem_image.1 h
      exact Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      exact Or.inr (Or.inr (Or.inr ⟨y.1, mem_range.1 (mem_product.1 hy).1, y.2, rfl⟩))

theorem pt_no (i j v : ℕ) (b : Bool) (hv : v < 12) : pt i b ≠ off j + v := by
  have := nb_lt b
  unfold pt off; split_ifs <;> omega

theorem hE_not (k M : ℕ) (z : ℕ × ℕ) (hz : z ∈ hE k M) (T : ℕ) (hT : T < 3 * k) (a b : Bool) : z ≠ (lid T a, rid T b) := by
  intro e
  have na := nb_lt a; have nbb := nb_lt b
  have hm : T % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have e1 : z.1 = lid T a := by rw [e]
  have e2 : z.2 = rid T b := by rw [e]
  rcases hE_cases k M z hz with ⟨i, hi, y, hy, rfl⟩ | ⟨i, hi, c, rfl⟩ | ⟨c, rfl⟩ | ⟨q, hq, c, rfl⟩
  · obtain ⟨c1, c2, c3⟩ := hB_c y hy
    unfold lid off at e1; unfold rid off at e2
    dsimp only at e1 e2
    have : i = T / 3 := by omega
    subst this
    exact c3 (by omega)
  · exact pt_no i (T / 3) (4 * (T % 3) + nb a) c (by omega) e1
  · exact pt_no k (T / 3) (4 * (T % 3) + nb a) c (by omega) e1
  · unfold fe fl off at e1; unfold lid off at e1
    split_ifs at e1 <;> dsimp only at e1 <;> omega

theorem pt_lt (k i : ℕ) (hi : i ≤ k) (b : Bool) : pt i b < 2 + 48 * k := by
  have := nb_lt b
  unfold pt off; split_ifs <;> omega

theorem hE_lt (k M : ℕ) (hM : 0 < M) (z : ℕ × ℕ) (hz : z ∈ hE k M) : z.1 < 2 + 48 * k + 2 * M ∧ z.2 < 2 + 48 * k + 2 * M := by
  rcases hE_cases k M z hz with ⟨i, hi, y, hy, rfl⟩ | ⟨i, hi, c, rfl⟩ | ⟨c, rfl⟩ | ⟨q, hq, c, rfl⟩
  · obtain ⟨c1, c2, c3⟩ := hB_c y hy
    unfold off; dsimp only; omega
  · obtain ⟨c1, c2, _⟩ := enB_c c
    have := pt_lt k i hi.le c
    unfold off; dsimp only; omega
  · have := pt_lt k k le_rfl c
    have := nb_lt c
    unfold fl off; dsimp only; omega
  · have := nb_lt c
    unfold fe fl off
    split_ifs <;> dsimp only <;> omega

section Path
variable (k : ℕ) (x y : ℕ → Bool)

def sw : ℕ → Bool
  | 0 => false
  | i + 1 => xor (sw i) (!(x i) && y i)

def gid (j : Bool) (p : ℕ) : ℕ :=
  if p = 0 then nb j else if (p - 1) / 24 < k then
    off ((p - 1) / 24) + (sgB (x ((p - 1) / 24)) (y ((p - 1) / 24)) (xor j (sw x y ((p - 1) / 24)))).getD ((p - 1) % 24) 0
  else fl k (p - 1 - 24 * k) (xor j (sw x y k))

def sdG (id : ℕ) : Bool := if id < 2 then true else if (id - 2) / 48 < k then sdB.getD ((id - 2) % 48) false else decide ((id - off k) / 2 % 2 = 1)

theorem sdG_B (i v : ℕ) (hi : i < k) (hv : v < 48) : sdG k (off i + v) = sdB.getD v false := by
  unfold sdG off
  have h1 : (2 + 48 * i + v - 2) / 48 = i := by omega
  have h2 : (2 + 48 * i + v - 2) % 48 = v := by omega
  rw [h1, h2, if_neg (by omega), if_pos hi]

theorem sdG_F (q : ℕ) (b : Bool) : sdG k (fl k q b) = decide (q % 2 = 1) := by
  have := nb_lt b
  unfold sdG fl off
  have h1 : ¬ (2 + 48 * k + (2 * q + nb b) - 2) / 48 < k := by omega
  have h2 : (2 + 48 * k + (2 * q + nb b) - (2 + 48 * k)) / 2 = q := by omega
  rw [if_neg (by omega), if_neg h1, h2]

theorem gid_B (j : Bool) (i r : ℕ) (hi : i < k) (hr : r < 24) : gid k x y j (1 + 24 * i + r) = off i + (sgB (x i) (y i) (xor j (sw x y i))).getD r 0 := by
  unfold gid
  have h1 : (1 + 24 * i + r - 1) / 24 = i := by omega
  have h2 : (1 + 24 * i + r - 1) % 24 = r := by omega
  rw [if_neg (by omega), h1, h2, if_pos hi]

theorem gid_F (j : Bool) (q : ℕ) : gid k x y j (1 + 24 * k + q) = fl k q (xor j (sw x y k)) := by
  unfold gid
  have h1 : ¬ (1 + 24 * k + q - 1) / 24 < k := by omega
  have h2 : 1 + 24 * k + q - 1 - 24 * k = q := by omega
  rw [if_neg (by omega), if_neg h1, h2]

theorem gid_0 (j : Bool) : gid k x y j 0 = nb j := by simp [gid]

theorem pos_cases (p : ℕ) : p = 0 ∨ (∃ i r, i < k ∧ r < 24 ∧ p = 1 + 24 * i + r) ∨ ∃ q, p = 1 + 24 * k + q := by
  rcases Nat.eq_zero_or_pos p with h | h
  · exact Or.inl h
  · by_cases hk : (p - 1) / 24 < k
    · exact Or.inr (Or.inl ⟨(p - 1) / 24, (p - 1) % 24, hk, Nat.mod_lt _ (by norm_num), by omega⟩)
    · exact Or.inr (Or.inr ⟨p - 1 - 24 * k, by omega⟩)

theorem gid_lt (M : ℕ) (j : Bool) (p : ℕ) (hp : p < 1 + 24 * k + M) : gid k x y j p < 2 + 48 * k + 2 * M := by
  rcases pos_cases k p with h | ⟨i, r, hi, hr, h⟩ | ⟨q, h⟩
  · rw [h, gid_0]; have := nb_lt j; omega
  · rw [h, gid_B k x y j i r hi hr]
    have := B_lt (x i) (y i) (xor j (sw x y i)) r hr
    unfold off; omega
  · rw [h, gid_F]
    have := nb_lt (xor j (sw x y k))
    unfold fl off; omega

theorem gid_inj (j j' : Bool) (p p' : ℕ) (h : gid k x y j p = gid k x y j' p') : j = j' ∧ p = p' := by
  have nj := nb_lt j; have nj' := nb_lt j'
  have ns := nb_lt (xor j (sw x y k)); have ns' := nb_lt (xor j' (sw x y k))
  rcases pos_cases k p with a | ⟨i, r, hi, hr, a⟩ | ⟨q, a⟩ <;> rcases pos_cases k p' with a' | ⟨i', r', hi', hr', a'⟩ | ⟨q', a'⟩
  · rw [a, a', gid_0, gid_0] at h; exact ⟨nb_inj h, a.trans a'.symm⟩
  · rw [a, a', gid_0, gid_B _ _ _ _ _ _ hi' hr'] at h; unfold off at h; omega
  · rw [a, a', gid_0, gid_F] at h; unfold fl off at h; omega
  · rw [a, a', gid_0, gid_B _ _ _ _ _ _ hi hr] at h; unfold off at h; omega
  · rw [a, a', gid_B _ _ _ _ _ _ hi hr, gid_B _ _ _ _ _ _ hi' hr'] at h
    have b1 := B_lt (x i) (y i) (xor j (sw x y i)) r hr
    have b2 := B_lt (x i') (y i') (xor j' (sw x y i')) r' hr'
    have hii : i = i' := by unfold off at h; omega
    subst hii
    obtain ⟨c1, c2⟩ := B_inj _ _ _ _ r hr r' hr' (Nat.add_left_cancel h)
    exact ⟨xor_cancel c1, by omega⟩
  · rw [a, a', gid_B _ _ _ _ _ _ hi hr, gid_F] at h
    have b1 := B_lt (x i) (y i) (xor j (sw x y i)) r hr
    unfold fl off at h; omega
  · rw [a, a', gid_0, gid_F] at h; unfold fl off at h; omega
  · rw [a, a', gid_B _ _ _ _ _ _ hi' hr', gid_F] at h
    have b1 := B_lt (x i') (y i') (xor j' (sw x y i')) r' hr'
    unfold fl off at h; omega
  · rw [a, a', gid_F, gid_F] at h
    unfold fl at h
    have e1 : q = q' := by omega
    have e2 : nb (xor j (sw x y k)) = nb (xor j' (sw x y k)) := by omega
    exact ⟨xor_cancel (nb_inj e2), by omega⟩

def bt (T : ℕ) : Bool := if T % 3 = 2 then y (T / 3) else x (T / 3)

def Ed (M a c : ℕ) : Prop := (a, c) ∈ hE k M ∨ ∃ T < 3 * k, ∃ ε : Bool, a = lid T ε ∧ c = rid T (xor ε (bt x y T))

theorem gid_adj (M : ℕ) (j : Bool) (p : ℕ) (hp : p + 1 < 1 + 24 * k + M) :
    sdG k (gid k x y j (p + 1)) = !(sdG k (gid k x y j p)) ∧
    Ed k x y M (if sdG k (gid k x y j p) then gid k x y j p else gid k x y j (p + 1))
      (if sdG k (gid k x y j p) then gid k x y j (p + 1) else gid k x y j p) := by
  have entry : ∀ i, i ≤ k → gid k x y j (24 * i) = pt i (xor j (sw x y i)) ∧ sdG k (gid k x y j (24 * i)) = true := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      rw [Nat.mul_zero, gid_0]
      refine ⟨by simp [pt, sw], ?_⟩
      unfold sdG; rw [if_pos (nb_lt j)]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have e : 24 * (i' + 1) = 1 + 24 * i' + 23 := by omega
      rw [e, gid_B k x y j i' 23 (by omega) (by omega), B_last]
      have ex : xor (xor j (sw x y i')) (!(x i') && y i') = xor j (sw x y (i' + 1)) := by
        simp only [sw]; cases j <;> cases sw x y i' <;> cases (!(x i') && y i') <;> rfl
      rw [ex]
      refine ⟨by unfold pt; rw [if_neg (by omega), Nat.add_sub_cancel], ?_⟩
      have := nb_lt (xor j (sw x y (i' + 1)))
      rw [sdG_B k i' _ (by omega) (by omega)]
      exact sd_port _
  have first : ∀ i, i ≤ k → ∃ v, gid k x y j (24 * i + 1) = v ∧ sdG k v = false ∧ (pt i (xor j (sw x y i)), v) ∈ hE k M := by
    intro i hi
    rcases lt_or_eq_of_le hi with h | h
    · refine ⟨off i + enB (xor j (sw x y i)), ?_, ?_, ?_⟩
      · have := gid_B k x y j i 0 h (by omega)
        rw [B_first] at this
        rw [← this]; congr 1; omega
      · obtain ⟨_, c2, c3⟩ := enB_c (xor j (sw x y i))
        rw [sdG_B k i _ h c2]; exact c3
      · unfold hE
        exact mem_union_left _ (mem_biUnion.2 ⟨i, mem_range.2 h, mem_union_right _ (mem_image.2 ⟨_, mem_univ _, rfl⟩)⟩)
    · subst h
      refine ⟨fl i 0 (xor j (sw x y i)), ?_, ?_, ?_⟩
      · rw [← gid_F]; congr 1; omega
      · rw [sdG_F]; rfl
      · unfold hE
        exact mem_union_right _ (mem_union_left _ (mem_image.2 ⟨_, mem_univ _, rfl⟩))
  rcases pos_cases k (p + 1) with h | ⟨i, r, hi, hr, h⟩ | ⟨q, h⟩
  · omega
  · rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · have hp' : p = 24 * i := by omega
      subst hp'
      obtain ⟨e1, e2⟩ := entry i hi.le
      obtain ⟨v, f1, f2, f3⟩ := first i hi.le
      rw [e2, if_pos rfl, if_pos rfl, f1, f2, e1]
      exact ⟨rfl, Or.inl f3⟩
    · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have e1 : p = 1 + 24 * i + r := by omega
      rw [h, e1, gid_B k x y j i r hi (by omega), gid_B k x y j i (r + 1) hi (by omega)]
      have b1 := B_lt (x i) (y i) (xor j (sw x y i)) r (by omega)
      have b2 := B_lt (x i) (y i) (xor j (sw x y i)) (r + 1) (by omega)
      rw [sdG_B k i _ hi b1, sdG_B k i _ hi b2]
      obtain ⟨a1, a2⟩ := B_adj (x i) (y i) (xor j (sw x y i)) r (by omega)
      generalize (sgB (x i) (y i) (xor j (sw x y i))).getD r 0 = u at *
      generalize (sgB (x i) (y i) (xor j (sw x y i))).getD (r + 1) 0 = v at *
      refine ⟨a1, ?_⟩
      have q1 : (if sdB.getD u false = true then off i + u else off i + v) = off i + (if sdB.getD u false = true then u else v) := by split_ifs <;> rfl
      have q2 : (if sdB.getD u false = true then off i + v else off i + u) = off i + (if sdB.getD u false = true then v else u) := by split_ifs <;> rfl
      rw [q1, q2]
      rcases a2 with h | ⟨q, hq, ε, h1, h2⟩
      · left
        unfold hE
        exact mem_union_left _ (mem_biUnion.2 ⟨i, mem_range.2 hi, mem_union_left _ (mem_image.2 ⟨_, List.mem_toFinset.2 h, rfl⟩)⟩)
      · right
        have d1 : (3 * i + q) / 3 = i := by omega
        have d2 : (3 * i + q) % 3 = q := by omega
        refine ⟨3 * i + q, by omega, ε, ?_, ?_⟩
        · unfold lid; rw [d1, d2, h1]
        · unfold rid bt; rw [d1, d2, h2]
  · rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · have hp' : p = 24 * k := by omega
      subst hp'
      obtain ⟨e1, e2⟩ := entry k le_rfl
      obtain ⟨v, f1, f2, f3⟩ := first k le_rfl
      rw [e2, if_pos rfl, if_pos rfl, f1, f2, e1]
      exact ⟨rfl, Or.inl f3⟩
    · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have e1 : p = 1 + 24 * k + q := by omega
      rw [h, e1, gid_F, gid_F, sdG_F, sdG_F]
      have hm : fe k q (xor j (sw x y k)) ∈ hE k M := by
        unfold hE
        exact mem_union_right _ (mem_union_right _ (mem_image.2 ⟨(q, _), mem_product.2 ⟨mem_range.2 (by omega), mem_univ _⟩, rfl⟩))
      unfold fe at hm
      rcases Nat.mod_two_eq_zero_or_one q with hq | hq
      · rw [if_pos hq] at hm
        have hq' : (q + 1) % 2 = 1 := by omega
        simp only [hq, hq']
        exact ⟨by decide, Or.inl hm⟩
      · rw [if_neg (by omega)] at hm
        have hq' : (q + 1) % 2 = 0 := by omega
        simp only [hq, hq']
        exact ⟨by decide, Or.inl hm⟩

theorem gid_side (M : ℕ) (j : Bool) (p : ℕ) (hp : p < 1 + 24 * k + M) : sdG k (gid k x y j p) = decide (p % 2 = 0) := by
  induction p with
  | zero => rw [gid_0]; unfold sdG; rw [if_pos (nb_lt j)]; rfl
  | succ p ih =>
    rw [(gid_adj k x y M j p hp).1, ih (by omega)]
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · have h' : (p + 1) % 2 = 1 := by omega
      simp [h, h']
    · have h' : (p + 1) % 2 = 0 := by omega
      simp [h, h']

end Path

def pe {k : ℕ} (π : Equiv.Perm (Fin k)) (i : ℕ) : ℕ := if h : i < k then (π ⟨i, h⟩).val else i
theorem pe_lt {k : ℕ} (π : Equiv.Perm (Fin k)) {i : ℕ} (h : i < k) : pe π i < k := by unfold pe; rw [dif_pos h]; exact (π _).isLt
theorem pe_inj {k : ℕ} (π : Equiv.Perm (Fin k)) {i j : ℕ} (hi : i < k) (hj : j < k) (h : pe π i = pe π j) : i = j := by
  unfold pe at h
  rw [dif_pos hi, dif_pos hj] at h
  have := π.injective (Fin.ext h)
  exact congrArg Fin.val this
theorem pe_surj {k : ℕ} (π : Equiv.Perm (Fin k)) {i : ℕ} (hi : i < k) : ∃ j < k, pe π j = i := by
  refine ⟨(π.symm ⟨i, hi⟩).val, (π.symm ⟨i, hi⟩).isLt, ?_⟩
  unfold pe
  rw [dif_pos (π.symm ⟨i, hi⟩).isLt]
  simp

def mv (k id : ℕ) : Prop := 2 ≤ id ∧ (id - 2) / 48 < k ∧ 8 ≤ (id - 2) % 48 ∧ (id - 2) % 48 < 12
instance (k id : ℕ) : Decidable (mv k id) := by unfold mv; infer_instance
def rl {k : ℕ} (π : Equiv.Perm (Fin k)) (id : ℕ) : ℕ := if mv k id then off (pe π ((id - 2) / 48)) + (id - 2) % 48 else id

theorem mv_iff (k id : ℕ) : mv k id ↔ ∃ i < k, ∃ v, 8 ≤ v ∧ v < 12 ∧ id = off i + v := by
  unfold mv off
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨_, h2, _, h3, h4, by omega⟩
  · rintro ⟨i, hi, v, h1, h2, rfl⟩
    omega

theorem rl_mv {k : ℕ} (π : Equiv.Perm (Fin k)) (i v : ℕ) (hi : i < k) (h1 : 8 ≤ v) (h2 : v < 12) : rl π (off i + v) = off (pe π i) + v := by
  unfold rl
  rw [if_pos ((mv_iff k _).2 ⟨i, hi, v, h1, h2, rfl⟩)]
  have e1 : (off i + v - 2) / 48 = i := by unfold off; omega
  have e2 : (off i + v - 2) % 48 = v := by unfold off; omega
  rw [e1, e2]

theorem rl_no {k : ℕ} (π : Equiv.Perm (Fin k)) (id : ℕ) (h : ¬ mv k id) : rl π id = id := by unfold rl; rw [if_neg h]

theorem rl_mem {k : ℕ} (π : Equiv.Perm (Fin k)) (id : ℕ) : mv k (rl π id) ↔ mv k id := by
  by_cases h : mv k id
  · refine ⟨fun _ => h, fun _ => ?_⟩
    obtain ⟨i, hi, v, h1, h2, rfl⟩ := (mv_iff k id).1 h
    rw [rl_mv π i v hi h1 h2]
    exact (mv_iff k _).2 ⟨_, pe_lt π hi, v, h1, h2, rfl⟩
  · rw [rl_no π id h]

theorem rl_inj {k : ℕ} (π : Equiv.Perm (Fin k)) : Function.Injective (rl π) := by
  intro a b h
  have hab : mv k a ↔ mv k b := by rw [← rl_mem π a, ← rl_mem π b, h]
  by_cases ha : mv k a
  · have hb := hab.1 ha
    obtain ⟨i, hi, v, h1, h2, rfl⟩ := (mv_iff k a).1 ha
    obtain ⟨i', hi', v', h1', h2', rfl⟩ := (mv_iff k b).1 hb
    rw [rl_mv π i v hi h1 h2, rl_mv π i' v' hi' h1' h2'] at h
    have e1 : v = v' := by unfold off at h; omega
    have e2 : pe π i = pe π i' := by unfold off at h; omega
    rw [e1, pe_inj π hi hi' e2]
  · rw [rl_no π a ha, rl_no π b (fun hb => ha (hab.2 hb))] at h
    exact h

theorem rl_lt {k : ℕ} (π : Equiv.Perm (Fin k)) (M id : ℕ) (h : id < 2 + 48 * k + 2 * M) : rl π id < 2 + 48 * k + 2 * M := by
  by_cases ha : mv k id
  · obtain ⟨i, hi, v, h1, h2, rfl⟩ := (mv_iff k id).1 ha
    rw [rl_mv π i v hi h1 h2]
    have := pe_lt π hi
    unfold off; omega
  · rw [rl_no π id ha]; exact h

theorem rl_sd {k : ℕ} (π : Equiv.Perm (Fin k)) (id : ℕ) : sdG k (rl π id) = sdG k id := by
  by_cases ha : mv k id
  · obtain ⟨i, hi, v, h1, h2, rfl⟩ := (mv_iff k id).1 ha
    rw [rl_mv π i v hi h1 h2, sdG_B k _ v (pe_lt π hi) (by omega), sdG_B k i v hi (by omega)]
  · rw [rl_no π id ha]

theorem rl_one {k : ℕ} (id : ℕ) : rl (1 : Equiv.Perm (Fin k)) id = id := by
  by_cases ha : mv k id
  · obtain ⟨i, hi, v, h1, h2, rfl⟩ := (mv_iff k id).1 ha
    rw [rl_mv _ i v hi h1 h2]
    unfold pe; rw [dif_pos hi]; rfl
  · exact rl_no _ id ha

def pT {k : ℕ} (π : Equiv.Perm (Fin k)) (T : ℕ) : ℕ := if T % 3 = 2 then 3 * pe π (T / 3) + 2 else T

theorem rl_ids {k : ℕ} (π : Equiv.Perm (Fin k)) (T : ℕ) (hT : T < 3 * k) (e : Bool) : rl π (lid T e) = lid (pT π T) e ∧ rl π (rid T e) = rid (pT π T) e := by
  have hn := nb_lt e
  have hm : T % 3 < 3 := Nat.mod_lt _ (by norm_num)
  unfold pT
  split_ifs with h
  · have d1 : (3 * pe π (T / 3) + 2) / 3 = pe π (T / 3) := by omega
    have d2 : (3 * pe π (T / 3) + 2) % 3 = 2 := by omega
    unfold lid rid
    rw [d1, d2, h]
    exact ⟨rl_mv π _ _ (by omega) (by omega) (by omega), rl_mv π _ _ (by omega) (by omega) (by omega)⟩
  · constructor
    · refine rl_no π _ fun hh => ?_
      obtain ⟨i, hi, v, h1, h2, hv⟩ := (mv_iff k _).1 hh
      unfold lid off at hv; omega
    · refine rl_no π _ fun hh => ?_
      obtain ⟨i, hi, v, h1, h2, hv⟩ := (mv_iff k _).1 hh
      unfold rid off at hv; omega

theorem pT_lt {k : ℕ} (π : Equiv.Perm (Fin k)) (T : ℕ) (hT : T < 3 * k) : pT π T < 3 * k ∧ pT π T % 3 = T % 3 := by
  unfold pT
  split_ifs with h
  · have := pe_lt π (show T / 3 < k by omega); omega
  · exact ⟨hT, rfl⟩

theorem pT_surj {k : ℕ} (π : Equiv.Perm (Fin k)) (T : ℕ) (hT : T < 3 * k) : ∃ T' < 3 * k, pT π T' = T := by
  by_cases h : T % 3 = 2
  · obtain ⟨j, hj, e⟩ := pe_surj π (show T / 3 < k by omega)
    refine ⟨3 * j + 2, by omega, ?_⟩
    unfold pT
    have d1 : (3 * j + 2) / 3 = j := by omega
    rw [if_pos (by omega), d1, e]; omega
  · exact ⟨T, hT, by unfold pT; rw [if_neg h]⟩

theorem touch : (hB.toFinset.filter fun z => (8 ≤ z.1 ∧ z.1 < 12) ∨ (8 ≤ z.2 ∧ z.2 < 12)).card ≤ 8 := by decide

theorem moved {k : ℕ} (M : ℕ) (i j : Fin k) : ((hE k M).filter fun z => rl (Equiv.swap i j) z.1 ≠ z.1 ∨ rl (Equiv.swap i j) z.2 ≠ z.2).card ≤ 16 := by
  have pf : ∀ b < k, pe (Equiv.swap i j) b ≠ b → b = i.val ∨ b = j.val := by
    intro b hb h
    by_contra hno
    push Not at hno
    refine h ?_
    unfold pe
    rw [dif_pos hb, Equiv.swap_apply_of_ne_of_ne (fun e => hno.1 (congrArg Fin.val e)) (fun e => hno.2 (congrArg Fin.val e))]
  have mvd : ∀ id, rl (Equiv.swap i j) id ≠ id → ∃ b v, (b = i.val ∨ b = j.val) ∧ 8 ≤ v ∧ v < 12 ∧ id = off b + v := by
    intro id h
    by_cases ha : mv k id
    · obtain ⟨b, hb, v, h1, h2, rfl⟩ := (mv_iff k id).1 ha
      refine ⟨b, v, pf b hb fun e => h ?_, h1, h2, rfl⟩
      rw [rl_mv _ b v hb h1 h2, e]
    · exact absurd (rl_no _ id ha) h
  have hsub : ((hE k M).filter fun z => rl (Equiv.swap i j) z.1 ≠ z.1 ∨ rl (Equiv.swap i j) z.2 ≠ z.2) ⊆
      ((hB.toFinset.filter fun z => (8 ≤ z.1 ∧ z.1 < 12) ∨ (8 ≤ z.2 ∧ z.2 < 12)).image fun z => (off i.val + z.1, off i.val + z.2)) ∪
      ((hB.toFinset.filter fun z => (8 ≤ z.1 ∧ z.1 < 12) ∨ (8 ≤ z.2 ∧ z.2 < 12)).image fun z => (off j.val + z.1, off j.val + z.2)) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    have key : ∃ b v, (b = i.val ∨ b = j.val) ∧ 8 ≤ v ∧ v < 12 ∧ (z.1 = off b + v ∨ z.2 = off b + v) := by
      rcases hz2 with h | h
      · obtain ⟨b, v, h1, h2, h3, h4⟩ := mvd _ h; exact ⟨b, v, h1, h2, h3, Or.inl h4⟩
      · obtain ⟨b, v, h1, h2, h3, h4⟩ := mvd _ h; exact ⟨b, v, h1, h2, h3, Or.inr h4⟩
    obtain ⟨b, v, hb, v1, v2, hv⟩ := key
    have hbk : b < k := by rcases hb with rfl | rfl; exacts [i.isLt, j.isLt]
    rcases hE_cases k M z hz1 with ⟨i0, hi, y, hy, rfl⟩ | ⟨i0, hi, c, rfl⟩ | ⟨c, rfl⟩ | ⟨q, hq, c, rfl⟩
    · obtain ⟨c1, c2, _⟩ := hB_c y hy
      dsimp only at hv
      have e : i0 = b := by unfold off at hv; omega
      have hy' : y ∈ hB.toFinset.filter fun z => (8 ≤ z.1 ∧ z.1 < 12) ∨ (8 ≤ z.2 ∧ z.2 < 12) :=
        mem_filter.2 ⟨List.mem_toFinset.2 hy, by unfold off at hv; omega⟩
      subst e
      rcases hb with rfl | rfl
      · exact mem_union_left _ (mem_image.2 ⟨y, hy', rfl⟩)
      · exact mem_union_right _ (mem_image.2 ⟨y, hy', rfl⟩)
    · exfalso
      rcases hv with hv | hv
      · exact pt_no _ _ _ _ v2 hv
      · obtain ⟨c1, c2, _⟩ := enB_c c
        unfold off at hv; dsimp only at hv; omega
    · exfalso
      rcases hv with hv | hv
      · exact pt_no _ _ _ _ v2 hv
      · unfold fl off at hv; dsimp only at hv; omega
    · exfalso
      unfold fe fl off at hv
      split_ifs at hv <;> dsimp only at hv <;> omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have := touch
  exact (add_le_add (card_image_le.trans this) (card_image_le.trans this)).trans (by norm_num)

end PEqualNP.Outside.L_lib_3281

namespace PEqualNP.Outside.L_lib_3281
open Finset

section Ms
variable {n : ℕ} (lc rc : ℕ → Bool → Fin n)

def Ms (I : Finset ℕ) (β : ℕ → Bool) : Finset (Fin n × Fin n) :=
  (I ×ˢ (univ : Finset Bool)).image fun z => (lc z.1 z.2, rc z.1 (xor z.2 (β z.1)))

theorem Ms_card (I : Finset ℕ) (β : ℕ → Bool) : (Ms lc rc I β).card ≤ 2 * I.card := by
  refine card_image_le.trans ?_
  rw [card_product, card_univ, Fintype.card_bool, Nat.mul_comm]

theorem Ms_inj (N : ℕ) (hl : ∀ T < N, ∀ T' < N, ∀ a b, lc T a = lc T' b → T = T' ∧ a = b) (hr : ∀ T < N, ∀ T' < N, ∀ a b, rc T a = rc T' b → T = T' ∧ a = b)
    (I : Finset ℕ) (hI : ∀ T ∈ I, T < N) (β β' : ℕ → Bool) (h : Ms lc rc I β = Ms lc rc I β') : ∀ T ∈ I, β T = β' T := by
  intro T hT
  have m : (lc T false, rc T (xor false (β T))) ∈ Ms lc rc I β := mem_image.2 ⟨(T, false), mem_product.2 ⟨hT, mem_univ _⟩, rfl⟩
  rw [h] at m
  obtain ⟨⟨T', a⟩, hz, e⟩ := mem_image.1 m
  simp only [Prod.mk.injEq] at e
  have hT' := (mem_product.1 hz).1
  obtain ⟨e1, e2⟩ := hl T' (hI _ hT') T (hI _ hT) a false e.1
  subst e1; subst e2
  have := (hr T' (hI _ hT') T' (hI _ hT') _ _ e.2).2
  simpa using this.symm
end Ms

def exN {k : ℕ} (x : Fin k → Bool) (i : ℕ) : Bool := if h : i < k then x ⟨i, h⟩ else false

def IX (k : ℕ) : Finset ℕ := (range (3 * k)).filter fun T => ¬ T % 3 = 2
def IY (k : ℕ) : Finset ℕ := (range (3 * k)).filter fun T => T % 3 = 2

theorem I_card (k : ℕ) : (IX k).card + (IY k).card = 3 * k := by
  have := card_filter_add_card_filter_not (s := range (3 * k)) (fun T => T % 3 = 2)
  rw [card_range] at this
  unfold IX IY; omega

theorem sw_sum {k : ℕ} (x y : ℕ → Bool) : ∀ i, (sw x y i = true ↔ (((range i).filter fun j => (!(x j) && y j) = true).card % 2) = 1) := by
  intro i
  induction i with
  | zero => simp [sw]
  | succ i ih =>
    rw [range_add_one, filter_insert]
    simp only [sw]
    by_cases h : (!(x i) && y i) = true
    · rw [if_pos h, card_insert_of_notMem (by simp), h]
      cases hs : sw x y i
      · rw [hs] at ih
        have : ¬ ((range i).filter fun j => (!(x j) && y j) = true).card % 2 = 1 := fun hh => absurd (ih.2 hh) (by decide)
        exact ⟨fun _ => by omega, fun _ => rfl⟩
      · rw [hs] at ih
        have := ih.1 rfl
        exact ⟨fun hh => absurd hh (by decide), fun hh => by omega⟩
    · rw [if_neg h]
      have : (!(x i) && y i) = false := by simpa using h
      rw [this, Bool.xor_false]; exact ih

theorem geo (k M : ℕ) (hM : 0 < M) (hpar : M % 2 = 1) (n : ℕ) (hn : n = 1 + 24 * k + M) (s l t r : Fin n) (hsl : s ≠ l) (htr : t ≠ r) :
    ∃ (X Y : (Fin k → Bool) → Finset (Fin n × Fin n)) (C : Equiv.Perm (Fin k) → Finset (Fin n × Fin n)), Function.Injective X ∧ Function.Injective Y ∧
      (∀ x y π, Disjoint (X x) (Y y) ∧ Disjoint (X x) (C π) ∧ Disjoint (Y y) (C π)) ∧
      (∀ i j, (C (Equiv.swap i j) \ C 1).card + (C 1 \ C (Equiv.swap i j)).card ≤ 64) ∧
      ∀ π x y, (X x ∪ Y y ∪ C π).card = 2 * (n - 1) ∧
        (∃ f : Bool → ℕ → Fin n ⊕ Fin n, (∀ j p j' p', p ≤ n - 1 → p' ≤ n - 1 → f j p = f j' p' → j = j' ∧ p = p') ∧
          f false 0 = Sum.inl s ∧ f true 0 = Sum.inl l ∧ ((f false (n - 1) = Sum.inr t ∧ f true (n - 1) = Sum.inr r) ∨ (f false (n - 1) = Sum.inr r ∧ f true (n - 1) = Sum.inr t)) ∧
          ∀ j p, p < n - 1 → ∃ z ∈ X x ∪ Y y ∪ C π, (f j p = Sum.inl z.1 ∧ f j (p + 1) = Sum.inr z.2) ∨ (f j p = Sum.inr z.2 ∧ f j (p + 1) = Sum.inl z.1)) ∧
        ((∃ (c p : Fin 3) (le ri : Fin n → Fin 3), c ≠ p ∧ le s ≠ p ∧ ri t ≠ p ∧ (∀ i, le i ≠ c ∧ ri i ≠ c) ∧ ∀ e ∈ X x ∪ Y y ∪ C π, le e.1 ≠ ri e.2) ↔
          (univ.filter fun i : Fin k => x i = true ∧ y (π i) = true).card % 2 = 1) := by
  classical
  have hN : 2 + 48 * k + 2 * M = 2 * n := by omega
  let z0 : ℕ → Bool := fun _ => false
  let Lf : Finset ℕ := (range (2 * n)).filter fun id => sdG k id = true
  let Rt : Finset ℕ := (range (2 * n)).filter fun id => sdG k id = false

  have surj : ∀ id < 2 * n, ∃ j p, p < n ∧ gid k z0 z0 j p = id := by
    let I : Finset (Bool × ℕ) := univ ×ˢ range n
    have hi : Set.InjOn (fun z : Bool × ℕ => gid k z0 z0 z.1 z.2) I := by
      rintro ⟨j, p⟩ _ ⟨j', p'⟩ _ e
      obtain ⟨e1, e2⟩ := gid_inj k z0 z0 j j' p p' e
      rw [e1, e2]
    have hs : I.image (fun z => gid k z0 z0 z.1 z.2) ⊆ range (2 * n) := by
      intro id hid
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hid
      have := gid_lt k z0 z0 M z.1 z.2 (by have := mem_range.1 (mem_product.1 hz).2; omega)
      exact mem_range.2 (by omega)
    have he := eq_of_subset_of_card_le hs (by rw [card_image_of_injOn hi]; simp [I])
    intro id hid
    have := mem_range.2 hid
    rw [← he] at this
    obtain ⟨z, hz, e⟩ := mem_image.1 this
    exact ⟨z.1, z.2, mem_range.1 (mem_product.1 hz).2, e⟩
  have half : ∀ (v : ℕ), v < 2 → (((range n).filter fun p => p % 2 = v).card) * 2 = n := by
    intro v hv
    have e : ((range n).filter fun p => p % 2 = v).card = (range (n / 2)).card := by
      refine card_bij' (fun p _ => p / 2) (fun q _ => 2 * q + v) ?_ ?_ ?_ ?_
      · intro p hp; obtain ⟨h1, h2⟩ := mem_filter.1 hp; have := mem_range.1 h1; exact mem_range.2 (by omega)
      · intro q hq; have := mem_range.1 hq; exact mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩
      · intro p hp; have := (mem_filter.1 hp).2; try dsimp only
        omega
      · intro q hq; try dsimp only
        omega
    rw [e, card_range]; omega
  have cnt : ∀ (S : Finset ℕ) (v : ℕ), v < 2 → (∀ id ∈ S, id < 2 * n ∧ sdG k id = decide (v = 0)) → S.card ≤ n := by
    intro S v hv hS
    have hsub : S ⊆ ((univ : Finset Bool) ×ˢ ((range n).filter fun p => p % 2 = v)).image fun z => gid k z0 z0 z.1 z.2 := by
      intro id hid
      obtain ⟨h1, h2⟩ := hS id hid
      obtain ⟨j, p, hp, e⟩ := surj id h1
      refine mem_image.2 ⟨(j, p), mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_range.2 hp, ?_⟩⟩, e⟩
      rw [← e, gid_side k z0 z0 M j p (by omega)] at h2
      have h3 : (p % 2 = 0) ↔ (v = 0) := by simpa using h2
      dsimp only; omega
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_product, card_univ, Fintype.card_bool]
    have := half v hv; omega
  have Lc : Lf.card ≤ n := cnt Lf 0 (by norm_num) fun id h => ⟨mem_range.1 (mem_filter.1 h).1, by simpa using (mem_filter.1 h).2⟩
  have Rc : Rt.card ≤ n := cnt Rt 1 (by norm_num) fun id h => ⟨mem_range.1 (mem_filter.1 h).1, by simpa using (mem_filter.1 h).2⟩
  have s01 : ∀ id < 2, sdG k id = true := fun id h => by unfold sdG; rw [if_pos h]
  obtain ⟨ψL, hψL, eL⟩ := ext_inj Lf Lc {0, 1} (by
      intro id hid
      simp only [mem_insert, mem_singleton] at hid
      rcases hid with rfl | rfl
      · exact mem_filter.2 ⟨mem_range.2 (by omega), s01 _ (by norm_num)⟩
      · exact mem_filter.2 ⟨mem_range.2 (by omega), s01 _ (by norm_num)⟩) (fun id => if id = 0 then s else l) (by
      intro a ha b hb e
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact absurd e (by simpa using hsl)
      · exact absurd e (by simpa using hsl.symm)
      · rfl)
  have Ls : ψL 0 = s := by rw [eL 0 (by simp)]; rfl
  have Ll : ψL 1 = l := by rw [eL 1 (by simp)]; rfl
  have endS : ∀ b, fl k (M - 1) b ∈ Rt := by
    intro b
    have := nb_lt b
    refine mem_filter.2 ⟨mem_range.2 (by unfold fl off; omega), ?_⟩
    rw [sdG_F]
    have : (M - 1) % 2 = 0 := by omega
    rw [this]; rfl
  have fne : fl k (M - 1) false ≠ fl k (M - 1) true := by unfold fl nb; simp
  obtain ⟨ψR, hψR, eR⟩ := ext_inj Rt Rc {fl k (M - 1) false, fl k (M - 1) true} (by
      intro id hid
      simp only [mem_insert, mem_singleton] at hid
      rcases hid with rfl | rfl
      · exact endS _
      · exact endS _) (fun id => if id = fl k (M - 1) false then t else r) (by
      intro a ha b hb e
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact absurd e (by dsimp only; rw [if_pos rfl, if_neg fne.symm]; exact htr)
      · exact absurd e (by dsimp only; rw [if_pos rfl, if_neg fne.symm]; exact htr.symm)
      · rfl)
  have Rte : ψR (fl k (M - 1) false) = t := by rw [eR _ (by simp)]; rw [if_pos rfl]
  have Rre : ψR (fl k (M - 1) true) = r := by rw [eR _ (by simp)]; rw [if_neg fne.symm]

  have lidm : ∀ T < 3 * k, ∀ e, lid T e ∈ Lf := by
    intro T hT e
    have := nb_lt e
    have hm : T % 3 < 3 := Nat.mod_lt _ (by norm_num)
    refine mem_filter.2 ⟨mem_range.2 (by unfold lid off; omega), ?_⟩
    unfold lid
    rw [sdG_B k _ _ (by omega) (by omega)]
    exact (B_side _ hm e).1
  have ridm : ∀ T < 3 * k, ∀ e, rid T e ∈ Rt := by
    intro T hT e
    have := nb_lt e
    have hm : T % 3 < 3 := Nat.mod_lt _ (by norm_num)
    refine mem_filter.2 ⟨mem_range.2 (by unfold rid off; omega), ?_⟩
    unfold rid
    rw [sdG_B k _ _ (by omega) (by omega)]
    exact (B_side _ hm e).2
  let lc : ℕ → Bool → Fin n := fun T e => ψL (lid T e)
  let rc : ℕ → Bool → Fin n := fun T e => ψR (rid T e)
  have hl : ∀ T < 3 * k, ∀ T' < 3 * k, ∀ a b, lc T a = lc T' b → T = T' ∧ a = b := by
    intro T hT T' hT' a b e
    have := hψL (mem_coe.2 (lidm T hT a)) (mem_coe.2 (lidm T' hT' b)) e
    have na := nb_lt a; have nbb := nb_lt b
    unfold lid off at this
    exact ⟨by omega, nb_inj (by omega)⟩
  have hr : ∀ T < 3 * k, ∀ T' < 3 * k, ∀ a b, rc T a = rc T' b → T = T' ∧ a = b := by
    intro T hT T' hT' a b e
    have := hψR (mem_coe.2 (ridm T hT a)) (mem_coe.2 (ridm T' hT' b)) e
    have na := nb_lt a; have nbb := nb_lt b
    unfold rid off at this
    exact ⟨by omega, nb_inj (by omega)⟩
  have hEs : ∀ z ∈ hE k M, z.1 ∈ Lf ∧ z.2 ∈ Rt := by
    intro z hz
    obtain ⟨l1, l2⟩ := hE_lt k M hM z hz
    have sds : sdG k z.1 = true ∧ sdG k z.2 = false := by
      rcases hE_cases k M z hz with ⟨i, hi, y, hy, rfl⟩ | ⟨i, hi, c, rfl⟩ | ⟨c, rfl⟩ | ⟨q, hq, c, rfl⟩
      · obtain ⟨c1, c2, _⟩ := hB_c y hy
        dsimp only
        rw [sdG_B k i _ hi c1, sdG_B k i _ hi c2]
        exact hB_sd y hy
      · obtain ⟨c1, c2, c3⟩ := enB_c c
        dsimp only
        rw [sdG_B k i _ hi c2]
        refine ⟨?_, c3⟩
        unfold pt
        split_ifs with h0
        · exact s01 _ (nb_lt c)
        · have := nb_lt c
          rw [sdG_B k (i - 1) _ (by omega) (by omega)]; exact sd_port c
      · dsimp only
        rw [sdG_F]
        refine ⟨?_, rfl⟩
        unfold pt
        split_ifs with h0
        · exact s01 _ (nb_lt c)
        · have := nb_lt c
          rw [sdG_B k (k - 1) _ (by omega) (by omega)]; exact sd_port c
      · unfold fe
        rcases Nat.mod_two_eq_zero_or_one q with h | h
        · rw [if_pos h]; dsimp only; rw [sdG_F, sdG_F, h, show (q + 1) % 2 = 1 by omega]; decide
        · rw [if_neg (by omega)]; dsimp only; rw [sdG_F, sdG_F, h, show (q + 1) % 2 = 0 by omega]; decide
    exact ⟨mem_filter.2 ⟨mem_range.2 (by omega), sds.1⟩, mem_filter.2 ⟨mem_range.2 (by omega), sds.2⟩⟩
  have rlL : ∀ (π : Equiv.Perm (Fin k)) id, id ∈ Lf → rl π id ∈ Lf := fun π id h => mem_filter.2 ⟨mem_range.2 (by
    have := rl_lt π M id (by have := mem_range.1 (mem_filter.1 h).1; omega); omega), by rw [rl_sd]; exact (mem_filter.1 h).2⟩
  have rlR : ∀ (π : Equiv.Perm (Fin k)) id, id ∈ Rt → rl π id ∈ Rt := fun π id h => mem_filter.2 ⟨mem_range.2 (by
    have := rl_lt π M id (by have := mem_range.1 (mem_filter.1 h).1; omega); omega), by rw [rl_sd]; exact (mem_filter.1 h).2⟩
  let C : Equiv.Perm (Fin k) → Finset (Fin n × Fin n) := fun π => (hE k M).image fun z => (ψL (rl π z.1), ψR (rl π z.2))
  let X : (Fin k → Bool) → Finset (Fin n × Fin n) := fun x => Ms lc rc (IX k) (fun T => !(exN x (T / 3)))
  let Y : (Fin k → Bool) → Finset (Fin n × Fin n) := fun y => Ms lc rc (IY k) (fun T => exN y (T / 3))
  have IXl : ∀ T ∈ IX k, T < 3 * k := fun T h => mem_range.1 (mem_filter.1 h).1
  have IYl : ∀ T ∈ IY k, T < 3 * k := fun T h => mem_range.1 (mem_filter.1 h).1
  have Cdis : ∀ π I β, (∀ T ∈ I, T < 3 * k) → Disjoint (Ms lc rc I β) (C π) := by
    intro π I β hI
    rw [disjoint_left]
    intro z h1 h2
    obtain ⟨y, hy, rfl⟩ := mem_image.1 h1
    obtain ⟨z', hz', e⟩ := mem_image.1 h2
    have hT := hI _ (mem_product.1 hy).1
    simp only [Prod.mk.injEq] at e
    obtain ⟨T', hT', eT⟩ := pT_surj π y.1 hT
    obtain ⟨m1, m2⟩ := hEs z' hz'
    have e1 := hψL (mem_coe.2 (rlL π _ m1)) (mem_coe.2 (lidm _ hT _)) e.1
    have e2 := hψR (mem_coe.2 (rlR π _ m2)) (mem_coe.2 (ridm _ hT _)) e.2
    rw [← eT, ← (rl_ids π T' hT' _).1] at e1
    rw [← eT, ← (rl_ids π T' hT' _).2] at e2
    exact hE_not k M z' hz' T' hT' _ _ (Prod.ext (rl_inj π e1) (rl_inj π e2))
  refine ⟨X, Y, C, ?_, ?_, fun x y π => ⟨?_, Cdis π _ _ IXl, Cdis π _ _ IYl⟩, fun i j => ?_, fun π x y => ?_⟩
  · intro x x' h
    have key := Ms_inj lc rc (3 * k) hl hr (IX k) IXl _ _ h
    funext i
    have hi := i.isLt
    have := key (3 * i.val) (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩)
    rw [show 3 * i.val / 3 = i.val by omega] at this
    simpa [exN, hi] using this
  · intro x x' h
    have key := Ms_inj lc rc (3 * k) hl hr (IY k) IYl _ _ h
    funext i
    have hi := i.isLt
    have := key (3 * i.val + 2) (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩)
    rw [show (3 * i.val + 2) / 3 = i.val by omega] at this
    simpa [exN, hi] using this
  · rw [disjoint_left]
    intro z h1 h2
    obtain ⟨y1, hy1, rfl⟩ := mem_image.1 h1
    obtain ⟨y2, hy2, e⟩ := mem_image.1 h2
    simp only [Prod.mk.injEq] at e
    have m1 := (mem_product.1 hy1).1
    have m2 := (mem_product.1 hy2).1
    obtain ⟨e1, _⟩ := hl _ (IYl _ m2) _ (IXl _ m1) _ _ e.1
    have a1 := (mem_filter.1 m1).2
    have a2 := (mem_filter.1 m2).2
    rw [e1] at a2; exact a1 a2
  · have hmv := moved M i j
    let B := (hE k M).filter fun z => rl (Equiv.swap i j) z.1 ≠ z.1 ∨ rl (Equiv.swap i j) z.2 ≠ z.2
    have u1 : (C (Equiv.swap i j) \ C 1).card ≤ 16 := by
      refine (card_le_card (t := B.image fun z => (ψL (rl (Equiv.swap i j) z.1), ψR (rl (Equiv.swap i j) z.2))) fun z hz => ?_).trans (card_image_le.trans hmv)
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
      obtain ⟨z', hz', rfl⟩ := mem_image.1 h1
      refine mem_image.2 ⟨z', mem_filter.2 ⟨hz', ?_⟩, rfl⟩
      by_contra hno
      push Not at hno
      refine h2 (mem_image.2 ⟨z', hz', ?_⟩)
      rw [rl_one, rl_one, hno.1, hno.2]
    have u2 : (C 1 \ C (Equiv.swap i j)).card ≤ 16 := by
      refine (card_le_card (t := B.image fun z => (ψL z.1, ψR z.2)) fun z hz => ?_).trans (card_image_le.trans hmv)
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
      obtain ⟨z', hz', rfl⟩ := mem_image.1 h1
      refine mem_image.2 ⟨z', mem_filter.2 ⟨hz', ?_⟩, by rw [rl_one, rl_one]⟩
      by_contra hno
      push Not at hno
      refine h2 (mem_image.2 ⟨z', hz', ?_⟩)
      rw [rl_one, rl_one, hno.1, hno.2]
    omega
  · let x1 : ℕ → Bool := fun i => !(exN x i)
    let y1 : ℕ → Bool := fun i => exN y (pe π i)
    let G := gid k x1 y1
    let f : Bool → ℕ → Fin n ⊕ Fin n := fun j p => if sdG k (G j p) then Sum.inl (ψL (rl π (G j p))) else Sum.inr (ψR (rl π (G j p)))
    have Gm : ∀ j p, p ≤ n - 1 → G j p < 2 * n := fun j p hp => by
      exact lt_of_lt_of_eq (gid_lt k x1 y1 M j p (by omega)) hN
    have finj : ∀ j p j' p', p ≤ n - 1 → p' ≤ n - 1 → f j p = f j' p' → j = j' ∧ p = p' := by
      intro j p j' p' hp hp' h
      have g1 := Gm j p hp
      have g2 := Gm j' p' hp'
      refine gid_inj k x1 y1 j j' p p' (rl_inj π ?_)
      dsimp only [f] at h
      split_ifs at h with a b b
      · exact hψL (mem_coe.2 (rlL π _ (mem_filter.2 ⟨mem_range.2 g1, a⟩))) (mem_coe.2 (rlL π _ (mem_filter.2 ⟨mem_range.2 g2, b⟩))) (Sum.inl.inj h)
      · exact hψR (mem_coe.2 (rlR π _ (mem_filter.2 ⟨mem_range.2 g1, by simpa using a⟩))) (mem_coe.2 (rlR π _ (mem_filter.2 ⟨mem_range.2 g2, by simpa using b⟩))) (Sum.inr.inj h)
    have edD : ∀ a c, Ed k x1 y1 M a c → (ψL (rl π a), ψR (rl π c)) ∈ X x ∪ Y y ∪ C π := by
      intro a c h
      rcases h with h | ⟨T, hT, ε, rfl, rfl⟩
      · exact mem_union_right _ (mem_image.2 ⟨(a, c), h, rfl⟩)
      · rw [(rl_ids π T hT _).1, (rl_ids π T hT _).2]
        obtain ⟨pl, pm⟩ := pT_lt π T hT
        by_cases ho : T % 3 = 2
        · refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨(pT π T, ε), mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 pl, by omega⟩, mem_univ _⟩, ?_⟩))
          have e1 : pT π T / 3 = pe π (T / 3) := by unfold pT; rw [if_pos ho]; omega
          dsimp only [bt, y1]
          rw [if_pos ho, e1]
        · have e1 : pT π T = T := by unfold pT; rw [if_neg ho]
          rw [e1]
          refine mem_union_left _ (mem_union_left _ (mem_image.2 ⟨(T, ε), mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 hT, ho⟩, mem_univ _⟩, ?_⟩))
          dsimp only [bt, x1]
          rw [if_neg ho]
    have fadj : ∀ j p, p < n - 1 → ∃ z ∈ X x ∪ Y y ∪ C π, (f j p = Sum.inl z.1 ∧ f j (p + 1) = Sum.inr z.2) ∨ (f j p = Sum.inr z.2 ∧ f j (p + 1) = Sum.inl z.1) := by
      intro j p hp
      obtain ⟨h1, h2⟩ := gid_adj k x1 y1 M j p (by omega)
      have h3 := edD _ _ h2
      refine ⟨_, h3, ?_⟩
      dsimp only [f, G]
      cases hs : sdG k (gid k x1 y1 j p)
      · right; rw [hs] at h1; simp [h1]
      · left; rw [hs] at h1; simp [h1]
    have hle : (X x ∪ Y y ∪ C π).card ≤ 2 * (n - 1) := by
      have u1 := card_union_le (X x ∪ Y y) (C π)
      have u2 := card_union_le (X x) (Y y)
      have u3 : (C π).card ≤ 42 * k + 2 * M := card_image_le.trans (hE_card k M hM)
      have u4 : (X x).card ≤ 2 * (IX k).card := Ms_card lc rc _ _
      have u5 : (Y y).card ≤ 2 * (IY k).card := Ms_card lc rc _ _
      have u6 := I_card k
      omega
    have hge := path_card _ s t (n - 1) f finj fadj
    have feq : ∀ j p id, G j p = id → f j p = if sdG k id then Sum.inl (ψL (rl π id)) else Sum.inr (ψR (rl π id)) := by
      intro j p id h; subst h; rfl
    have st : ∀ j, f j 0 = Sum.inl (ψL (nb j)) := by
      intro j
      rw [feq _ _ _ (gid_0 k x1 y1 j), s01 _ (nb_lt j), if_pos rfl, rl_no]
      intro hh
      have := hh.1
      have := nb_lt j
      omega
    have en : ∀ j, f j (n - 1) = Sum.inr (ψR (fl k (M - 1) (xor j (sw x1 y1 k)))) := by
      intro j
      have e : n - 1 = 1 + 24 * k + (M - 1) := by omega
      have e2 := gid_F k x1 y1 j (M - 1)
      rw [← e] at e2
      rw [feq _ _ _ e2, sdG_F, show (M - 1) % 2 = 0 by omega, if_neg (by decide), rl_no]
      intro hh
      have := hh.2.1
      unfold fl off at this
      omega
    refine ⟨le_antisymm hle hge, ⟨f, finj, (st false).trans (congrArg _ Ls), (st true).trans (congrArg _ Ll), ?_, fadj⟩, ?_⟩
    · rw [en, en]
      cases sw x1 y1 k
      · left; exact ⟨congrArg _ Rte, congrArg _ Rre⟩
      · right; exact ⟨congrArg _ Rre, congrArg _ Rte⟩
    · rw [good_iff _ s t (n - 1) (by omega) f finj ((st false).trans (congrArg _ Ls)) (sw x1 y1 k) (by rw [en, Bool.xor_self]; exact congrArg _ Rte) fadj hle,
        sw_sum (k := k)]
      have : ((range k).filter fun j => (!(x1 j) && y1 j) = true).card = (univ.filter fun i : Fin k => x i = true ∧ y (π i) = true).card := by
        symm
        refine card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          have := (mem_filter.1 hi).2
          refine mem_filter.2 ⟨mem_range.2 i.isLt, ?_⟩
          simp [x1, y1, exN, pe, this.1, this.2]
        · intro i _ j _ e; exact Fin.ext e
        · intro j hj
          obtain ⟨h1, h2⟩ := mem_filter.1 hj
          have hk := mem_range.1 h1
          refine ⟨⟨j, hk⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
          simpa [x1, y1, exN, pe, hk] using h2
      rw [this]

end PEqualNP.Outside.L_lib_3281

namespace PEqualNP.Outside.L_lib_3281
open Finset

abbrev Vc (k : ℕ) := Fin k → ZMod 2
abbrev Du (k : ℕ) := Module.Dual (ZMod 2) (Vc k)

def ph {k : ℕ} (e : Fin k × Fin k) : Du k := (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin k => ZMod 2) e.1) + (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin k => ZMod 2) e.2)
theorem ph_app {k : ℕ} (e : Fin k × Fin k) (x : Vc k) : ph e x = x e.1 + x e.2 := rfl

def KK {k : ℕ} (A : Submodule (ZMod 2) (Vc k)) (X : Set (Du k)) : Submodule (ZMod 2) (Vc k) := A ⊓ (Submodule.span (ZMod 2) X).dualCoannihilator

theorem mem_KK {k : ℕ} {A : Submodule (ZMod 2) (Vc k)} {X : Set (Du k)} {v : Vc k} : v ∈ KK A X ↔ v ∈ A ∧ ∀ f ∈ X, f v = 0 := by
  unfold KK
  rw [Submodule.mem_inf, Submodule.mem_dualCoannihilator]
  refine and_congr_right fun _ => ⟨fun h f hf => h f (Submodule.subset_span hf), fun h f hf => ?_⟩
  induction hf using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rfl
  | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]

theorem KK_rank {k : ℕ} (A : Submodule (ZMod 2) (Vc k)) (X : Set (Du k)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) X ⊔ A.dualAnnihilator : Submodule (ZMod 2) (Du k)) + Module.finrank (ZMod 2) (KK A X) = k := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span (ZMod 2) X ⊔ A.dualAnnihilator : Subspace (ZMod 2) (Du k))
  have e : (Submodule.span (ZMod 2) X ⊔ A.dualAnnihilator).dualCoannihilator = KK A X := by
    rw [Submodule.dualCoannihilator_sup_eq, Subspace.dualAnnihilator_dualCoannihilator_eq, inf_comm]; rfl
  rw [e, Module.finrank_fin_fun] at h
  exact h

theorem ann_rank {k : ℕ} (A : Submodule (ZMod 2) (Vc k)) : Module.finrank (ZMod 2) A.dualAnnihilator + Module.finrank (ZMod 2) A = k := by
  have h := KK_rank A ∅
  have e : KK A ∅ = A := by ext v; rw [mem_KK]; simp
  rw [e, Submodule.span_empty, bot_sup_eq] at h
  exact h

theorem KK_mono {k : ℕ} (A : Submodule (ZMod 2) (Vc k)) {X Y : Set (Du k)} (h : ∀ f ∈ Y, f ∈ Submodule.span (ZMod 2) X) : KK A X ≤ KK A Y := by
  unfold KK
  exact inf_le_inf_left _ (Submodule.dualCoannihilator_anti (Submodule.span_le.2 h))

theorem dich {k : ℕ} (X Y : Set (Du k)) (h : ∀ e : Fin k × Fin k, e.1 < e.2 → ph e ∈ X ∨ ph e ∈ Y) :
    (∀ e : Fin k × Fin k, ph e ∈ Submodule.span (ZMod 2) X) ∨ (∀ e : Fin k × Fin k, ph e ∈ Submodule.span (ZMod 2) Y) := by
  have two : ∀ a : ZMod 2, a + a = 0 := by decide
  have pself : ∀ i : Fin k, ph (i, i) = 0 := fun i => LinearMap.ext fun x => two (x i)
  have psymm : ∀ i j : Fin k, ph (i, j) = ph (j, i) := fun i j => add_comm _ _
  have padd : ∀ i j l : Fin k, ph (i, l) = ph (i, j) + ph (j, l) := fun i j l => LinearMap.ext fun x => by
    rw [LinearMap.add_apply, ph_app, ph_app, ph_app]
    dsimp only
    linear_combination -(two (x j))
  by_cases hall : ∀ e : Fin k × Fin k, ph e ∈ Submodule.span (ZMod 2) X
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨⟨u, v⟩, huv⟩ := hall
    have cross : ∀ i j, ph (i, j) ∉ Submodule.span (ZMod 2) X → ph (i, j) ∈ Submodule.span (ZMod 2) Y := by
      intro i j hij
      rcases lt_trichotomy i j with hl | hl | hl
      · exact Submodule.subset_span ((h (i, j) hl).resolve_left fun hh => hij (Submodule.subset_span hh))
      · subst hl; rw [pself] at hij; exact absurd (Submodule.zero_mem _) hij
      · rw [psymm] at hij ⊢
        exact Submodule.subset_span ((h (j, i) hl).resolve_left fun hh => hij (Submodule.subset_span hh))
    rintro ⟨i, j⟩
    by_cases hij : ph (i, j) ∈ Submodule.span (ZMod 2) X
    · have hw : ∃ w, ph (i, w) ∉ Submodule.span (ZMod 2) X := by
        by_contra hno
        push Not at hno
        refine huv ?_
        rw [padd u i v, psymm u i]
        exact Submodule.add_mem _ (hno u) (hno v)
      obtain ⟨w, hw⟩ := hw
      have hw2 : ph (w, j) ∉ Submodule.span (ZMod 2) X := by
        intro hh
        refine hw ?_
        rw [padd i j w, psymm j w]
        exact Submodule.add_mem _ hij hh
      rw [padd i w j]
      exact Submodule.add_mem _ (cross _ _ hw) (cross _ _ hw2)
    · exact cross _ _ hij

def one (k : ℕ) : Vc k := fun _ => 1
noncomputable def del {k : ℕ} (A : Submodule (ZMod 2) (Vc k)) : ℕ := @ite _ (one k ∈ A) (Classical.propDecidable _) 1 0
def Pr (k : ℕ) : Finset (Fin k × Fin k) := univ.filter fun e => e.1 < e.2
def allS (k : ℕ) : Set (Du k) := ph '' (Pr k : Set (Fin k × Fin k))

theorem const_iff {k : ℕ} (hk : 2 ≤ k) (v : Vc k) : (∀ f ∈ allS k, f v = 0) ↔ v = 0 ∨ v = one k := by
  have z2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have ae : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  constructor
  · intro h
    have hv : ∀ i, v i = v ⟨0, by omega⟩ := by
      intro i
      by_cases hi : i = ⟨0, by omega⟩
      · rw [hi]
      · have hlt : (⟨0, by omega⟩ : Fin k) < i := Fin.lt_def.2 (Nat.pos_of_ne_zero fun e => hi (Fin.ext e))
        have := h (ph (⟨0, by omega⟩, i)) ⟨_, by simp [Pr, hlt], rfl⟩
        exact (ae _ _ this).symm
    rcases z2 (v ⟨0, by omega⟩) with h0 | h0
    · left; funext i; rw [hv i, h0]; rfl
    · right; funext i; rw [hv i, h0]; rfl
  · rintro (rfl | rfl) f ⟨e, _, rfl⟩
    · exact map_zero _
    · rw [ph_app]; exact show (1 : ZMod 2) + 1 = 0 by decide

theorem KK_all {k : ℕ} (hk : 2 ≤ k) (A : Submodule (ZMod 2) (Vc k)) : Module.finrank (ZMod 2) (KK A (allS k)) = del A := by
  have hone : one k ≠ 0 := fun e => absurd (congrFun e ⟨0, by omega⟩) (show (1 : ZMod 2) ≠ 0 by decide)
  have m : ∀ v, v ∈ KK A (allS k) ↔ v ∈ A ∧ (v = 0 ∨ v = one k) := fun v => by rw [mem_KK, const_iff hk]
  unfold del
  split_ifs with h
  · have : KK A (allS k) = Submodule.span (ZMod 2) {one k} := by
      ext v
      rw [m, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨_, rfl | rfl⟩
        · exact ⟨0, zero_smul _ _⟩
        · exact ⟨1, one_smul _ _⟩
      · rintro ⟨a, rfl⟩
        have z2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases z2 a with rfl | rfl
        · rw [zero_smul]; exact ⟨Submodule.zero_mem _, Or.inl rfl⟩
        · rw [one_smul]; exact ⟨h, Or.inr rfl⟩
    rw [this, finrank_span_singleton hone]
  · have : KK A (allS k) = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rcases (m v).1 hv with ⟨hA, rfl | rfl⟩
      · exact Submodule.zero_mem _
      · exact absurd hA h
    rw [this, finrank_bot]

theorem del_le {k : ℕ} (A : Submodule (ZMod 2) (Vc k)) (hk : 2 ≤ k) : del A ≤ Module.finrank (ZMod 2) A := by
  rw [← KK_all hk A]
  exact Submodule.finrank_mono inf_le_left

section Info
variable {k a : ℕ}

def Info (l : Vc k → Fin (2 ^ a)) (c : ℕ) (H : Finset (Fin k × Fin k)) : Prop :=
  ∃ (s : Vc k → Fin (2 ^ c)) (val : Fin (2 ^ a) → Fin (2 ^ c) → Fin k × Fin k → ZMod 2), ∀ x, ∀ e ∈ H, val (l x) (s x) e = ph e x

theorem info_set (l : Vc k → Fin (2 ^ a)) (c : ℕ) (H : Finset (Fin k × Fin k)) (h : H.card ≤ c) : Info l c H := by
  classical
  have hc : Fintype.card (H → ZMod 2) ≤ Fintype.card (Fin (2 ^ c)) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by norm_num) h
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun x => ι fun e => ph e.1 x, fun _ m e => if hh : (∃ g, ι g = m) ∧ e ∈ H then hh.1.choose ⟨e, hh.2⟩ else 0, fun x e he => ?_⟩
  have hh : (∃ g, ι g = ι fun e : H => ph e.1 x) ∧ e ∈ H := ⟨⟨_, rfl⟩, he⟩
  dsimp only
  rw [dif_pos hh, ι.injective hh.1.choose_spec]

theorem info_all (hk : 2 ≤ k) (l : Vc k → Fin (2 ^ a)) (A : Submodule (ZMod 2) (Vc k)) (hl : ∀ x x', l x = l x' ↔ x - x' ∈ A) (c : ℕ)
    (h : Module.finrank (ZMod 2) A - del A ≤ c) (H : Finset (Fin k × Fin k)) : Info l c H := by
  classical
  let N := KK A (allS k)
  have hNA : N ≤ A := inf_le_left
  let f : A →ₗ[ZMod 2] (Vc k ⧸ N) := N.mkQ.domRestrict A
  have hker : LinearMap.ker f = Submodule.comap A.subtype N := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    exact Submodule.Quotient.mk_eq_zero N
  have hr := LinearMap.finrank_range_add_finrank_ker f
  rw [hker, (Submodule.comapSubtypeEquivOfLe hNA).finrank_eq, KK_all hk A] at hr
  have hcard : Fintype.card (LinearMap.range f) ≤ Fintype.card (Fin (2 ^ c)) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  let rep : Fin (2 ^ a) → Vc k := fun α => if h : ∃ x, l x = α then h.choose else 0
  have hrep : ∀ x, x - rep (l x) ∈ A := by
    intro x
    have hx : ∃ x', l x' = l x := ⟨x, rfl⟩
    have e : rep (l x) = hx.choose := dif_pos hx
    rw [e]
    exact (hl _ _).1 hx.choose_spec.symm
  let s : Vc k → Fin (2 ^ c) := fun x => ι ⟨f ⟨x - rep (l x), hrep x⟩, LinearMap.mem_range_self _ _⟩
  have key : ∀ x x' e, l x = l x' → s x = s x' → ph e x = ph e x' := by
    intro x x' e h1 h2
    have h3 := congrArg Subtype.val (ι.injective h2)
    have h4 : N.mkQ (x - rep (l x)) = N.mkQ (x' - rep (l x')) := h3
    rw [← sub_eq_zero, ← map_sub, h1] at h4
    have h5 : x - x' ∈ N := by
      have := (Submodule.Quotient.mk_eq_zero N).1 h4
      rwa [sub_sub_sub_cancel_right] at this
    have h6 := (const_iff hk (x - x')).1 (mem_KK.1 h5).2
    rw [← sub_eq_zero, ← map_sub]
    rcases h6 with h6 | h6
    · rw [h6, map_zero]
    · rw [h6, ph_app]; exact show (1 : ZMod 2) + 1 = 0 by decide
  refine ⟨s, fun α m e => if h : ∃ x, l x = α ∧ s x = m then ph e h.choose else 0, fun x e _ => ?_⟩
  have hx : ∃ x', l x' = l x ∧ s x' = s x := ⟨x, rfl, rfl⟩
  dsimp only
  rw [dif_pos hx]
  exact key _ _ e hx.choose_spec.1 hx.choose_spec.2

theorem big (l : Vc k → Fin (2 ^ a)) (A : Submodule (ZMod 2) (Vc k)) (hl : ∀ x x', l x = l x' ↔ x - x' ∈ A) (c : ℕ) (s : Vc k → Fin (2 ^ c)) (x0 : Vc k) :
    ∃ m, 2 ^ Module.finrank (ZMod 2) A ≤ 2 ^ c * (univ.filter fun x => l x = l x0 ∧ s x = m).card := by
  classical
  have hA : 2 ^ Module.finrank (ZMod 2) A = (univ.filter fun x => l x = l x0).card := by
    have e1 : Fintype.card A = 2 ^ Module.finrank (ZMod 2) A := by rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    rw [← e1, ← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun v => ⟨v.1 + x0, mem_filter.2 ⟨mem_univ _, (hl _ _).2 (by rw [add_sub_cancel_right]; exact v.2)⟩⟩, fun x => ⟨x.1 - x0, (hl _ _).1 (mem_filter.1 x.2).2⟩, fun v => Subtype.ext (by simp), fun x => Subtype.ext (by simp)⟩
  by_contra hno
  push Not at hno
  have h1 : (univ.filter fun x => l x = l x0).card = ∑ m, (univ.filter fun x => l x = l x0 ∧ s x = m).card := by
    rw [card_eq_sum_card_fiberwise (f := s) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    refine sum_congr rfl fun m _ => ?_
    rw [filter_filter]
  have h2 : ∑ m : Fin (2 ^ c), 2 ^ c * (univ.filter fun x => l x = l x0 ∧ s x = m).card < ∑ m : Fin (2 ^ c), 2 ^ Module.finrank (ZMod 2) A :=
    sum_lt_sum_of_nonempty ⟨⟨0, by positivity⟩, mem_univ _⟩ fun m _ => hno m
  rw [← mul_sum, ← h1, ← hA, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

theorem cell_le (l : Vc k → Fin (2 ^ a)) (A : Submodule (ZMod 2) (Vc k)) (hl : ∀ x x', l x = l x' ↔ x - x' ∈ A) (c : ℕ) (U : Finset (Vc k)) (x0 : Vc k)
    (hU : ∀ x ∈ U, l x = l x0) (hb : 2 ^ Module.finrank (ZMod 2) A ≤ 2 ^ c * U.card) (HA : Finset (Fin k × Fin k)) (hH : ∀ e ∈ HA, ∀ x ∈ U, ∀ x' ∈ U, ph e x = ph e x') :
    Module.finrank (ZMod 2) A ≤ c + Module.finrank (ZMod 2) (KK A (ph '' (HA : Set (Fin k × Fin k)))) := by
  classical
  have hne : U.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl
    rw [card_empty, Nat.mul_zero] at hb
    have : 0 < 2 ^ Module.finrank (ZMod 2) A := by positivity
    omega
  obtain ⟨x1, h1⟩ := hne
  have hc : U.card ≤ Fintype.card (KK A (ph '' (HA : Set (Fin k × Fin k)))) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective (fun x => ⟨x.1 - x1, mem_KK.2 ⟨(hl _ _).1 ((hU _ x.2).trans (hU _ h1).symm), ?_⟩⟩) ?_
    · rintro f ⟨e, he, rfl⟩
      rw [map_sub, hH e (mem_coe.1 he) _ x.2 _ h1, sub_self]
    · intro x x' e
      exact Subtype.ext (sub_left_injective (congrArg Subtype.val e))
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at hc
  have := hb.trans (Nat.mul_le_mul_left _ hc)
  rw [← pow_add] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

end Info

section Main
variable {k a b : ℕ} (l : Vc k → Fin (2 ^ a)) (r : Vc k → Fin (2 ^ b))

def dt (x y : Vc k) : ZMod 2 := ∑ i, x i * y i

def Ex (H : Finset (Fin k × Fin k)) (c d : ℕ) : Prop :=
  ∃ (sL : Vc k → Fin (2 ^ b) → Fin (2 ^ c)) (sR : Vc k → Fin (2 ^ a) → Fin (2 ^ d)) (lf : Fin k × Fin k → Vc k → Fin (2 ^ b) → Fin (2 ^ d) → ZMod 2)
    (rt : Fin k × Fin k → Vc k → Fin (2 ^ a) → Fin (2 ^ c) → ZMod 2),
    ∀ e ∈ H, ∀ x y, lf e x (r y) (sR y (l x)) + rt e y (l x) (sL x (r y)) = dt x (fun i => y (Equiv.swap e.1 e.2 i))

theorem dt_swap (e : Fin k × Fin k) (he : e.1 ≠ e.2) (x y : Vc k) : dt x (fun i => y (Equiv.swap e.1 e.2 i)) = dt x y + ph e x * ph e y := by
  have two : ∀ a : ZMod 2, a + a = 0 := by decide
  have h1 : dt x (fun i => y (Equiv.swap e.1 e.2 i)) + dt x y = ∑ i, x i * (y (Equiv.swap e.1 e.2 i) + y i) := by
    unfold dt; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, x i * (y (Equiv.swap e.1 e.2 i) + y i) = x e.1 * (y e.2 + y e.1) + x e.2 * (y e.1 + y e.2) := by
    rw [← sum_subset (subset_univ {e.1, e.2}), sum_pair he, Equiv.swap_apply_left, Equiv.swap_apply_right]
    intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    rw [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2, two, mul_zero]
  rw [h2] at h1
  rw [ph_app, ph_app]
  have t := two (dt x y)
  linear_combination h1 - t

variable (p : Vc k → Fin (2 ^ b) → ZMod 2) (q : Vc k → Fin (2 ^ a) → ZMod 2) (hpq : ∀ x y, dt x y = p x (r y) + q y (l x))

include hpq in
theorem ex_up (H H1 H2 : Finset (Fin k × Fin k)) (hH : ∀ e ∈ H, e.1 ≠ e.2 ∧ (e ∈ H1 ∨ e ∈ H2)) (c d : ℕ) (i1 : Info l c H1) (i2 : Info r d H2) : Ex l r H c d := by
  classical
  obtain ⟨s1, v1, h1⟩ := i1
  obtain ⟨s2, v2, h2⟩ := i2
  refine ⟨fun x _ => s1 x, fun y _ => s2 y, fun e x β m => p x β + if e ∈ H1 then 0 else ph e x * v2 β m e, fun e y α m => q y α + if e ∈ H1 then v1 α m e * ph e y else 0, fun e he x y => ?_⟩
  rw [dt_swap e (hH e he).1, hpq]
  dsimp only
  split_ifs with h
  · rw [h1 x e h]; ring
  · rw [h2 y e ((hH e he).2.resolve_left h)]; ring

include hpq in
theorem ex_low (A B : Submodule (ZMod 2) (Vc k)) (hl : ∀ x x', l x = l x' ↔ x - x' ∈ A) (hr : ∀ y y', r y = r y' ↔ y - y' ∈ B)
    (H : Finset (Fin k × Fin k)) (hH : ∀ e ∈ H, e.1 ≠ e.2) (c d : ℕ) (hex : Ex l r H c d) :
    ∃ HA HB : Finset (Fin k × Fin k), (∀ e ∈ H, e ∈ HA ∨ e ∈ HB) ∧
      Module.finrank (ZMod 2) A ≤ c + Module.finrank (ZMod 2) (KK A (ph '' (HA : Set (Fin k × Fin k)))) ∧
      Module.finrank (ZMod 2) B ≤ d + Module.finrank (ZMod 2) (KK B (ph '' (HB : Set (Fin k × Fin k)))) := by
  classical
  obtain ⟨sL, sR, lf, rt, h⟩ := hex
  obtain ⟨m, hm⟩ := big l A hl c (fun x => sL x (r 0)) 0
  obtain ⟨m', hm'⟩ := big r B hr d (fun y => sR y (l 0)) 0
  let U := univ.filter fun x => l x = l 0 ∧ sL x (r 0) = m
  let V := univ.filter fun y => r y = r 0 ∧ sR y (l 0) = m'
  let HA := H.filter fun e => ∀ x ∈ U, ∀ x' ∈ U, ph e x = ph e x'
  let HB := H.filter fun e => ∀ y ∈ V, ∀ y' ∈ V, ph e y = ph e y'
  refine ⟨HA, HB, fun e he => ?_, cell_le l A hl c U 0 (fun x hx => (mem_filter.1 hx).2.1) hm HA (fun e he => (mem_filter.1 he).2), cell_le r B hr d V 0 (fun x hx => (mem_filter.1 hx).2.1) hm' HB (fun e he => (mem_filter.1 he).2)⟩
  by_contra hno
  push Not at hno
  have n1 : ¬ ∀ x ∈ U, ∀ x' ∈ U, ph e x = ph e x' := fun hh => hno.1 (mem_filter.2 ⟨he, hh⟩)
  have n2 : ¬ ∀ y ∈ V, ∀ y' ∈ V, ph e y = ph e y' := fun hh => hno.2 (mem_filter.2 ⟨he, hh⟩)
  push Not at n1 n2
  obtain ⟨x, hx, x', hx', hne⟩ := n1
  obtain ⟨y, hy, y', hy', hne'⟩ := n2
  have val : ∀ x ∈ U, ∀ y ∈ V, (lf e x (r 0) m' - p x (r 0)) + (rt e y (l 0) m - q y (l 0)) = ph e x * ph e y := by
    intro x hx y hy
    obtain ⟨_, a1, a2⟩ := mem_filter.1 hx
    obtain ⟨_, b1, b2⟩ := mem_filter.1 hy
    have := h e he x y
    rw [dt_swap e (hH e he), hpq, a1, b1, a2, b2] at this
    linear_combination this
  have v1 := val x hx y hy
  have v2 := val x hx y' hy'
  have v3 := val x' hx' y hy
  have v4 := val x' hx' y' hy'
  have hprod : (ph e x - ph e x') * (ph e y - ph e y') = 0 := by linear_combination -v1 + v2 + v3 - v4
  rcases mul_eq_zero.1 hprod with h0 | h0
  · exact hne (sub_eq_zero.1 h0)
  · exact hne' (sub_eq_zero.1 h0)

end Main
end PEqualNP.Outside.L_lib_3281

namespace PEqualNP.Outside.L_lib_3281
open Finset

theorem ph_inj {k : ℕ} {e e' : Fin k × Fin k} (he : e.1 < e.2) (he' : e'.1 < e'.2) (h : ph e = ph e') : e = e' := by
  have ev : ∀ (f : Fin k × Fin k) (t : Fin k), f.1 < f.2 → (ph f (Pi.single t 1) = 1 ↔ (f.1 = t ∨ f.2 = t)) := by
    intro f t hf
    rw [ph_app, Pi.single_apply, Pi.single_apply]
    by_cases h1 : f.1 = t <;> by_cases h2 : f.2 = t
    · exact absurd (h1.trans h2.symm) hf.ne
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have a1 := (ev e' e.1 he').1 (by rw [← h]; exact (ev e e.1 he).2 (Or.inl rfl))
  have a2 := (ev e' e.2 he').1 (by rw [← h]; exact (ev e e.2 he).2 (Or.inr rfl))
  rw [Fin.lt_def] at he he'
  simp only [Fin.ext_iff] at a1 a2
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> omega

theorem span_card {k : ℕ} (D : Finset (Fin k × Fin k)) : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (ph '' (D : Set (Fin k × Fin k)))) ≤ D.card := by
  classical
  have : (ph '' (D : Set (Fin k × Fin k))) = ((D.image ph : Finset (Du k)) : Set (Du k)) := by rw [coe_image]
  rw [this]
  exact (finrank_span_finset_le_card _).trans card_image_le

theorem forest {k : ℕ} (D : Finset (Fin k × Fin k)) (hD : ∀ e ∈ D, e.1 < e.2) (hne : D.Nonempty)
    (hi : D.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (ph '' (D : Set (Fin k × Fin k))))) :
    ∃ i : Fin k, (D.filter fun e => e.1 = i ∨ e.2 = i).card = 1 := by
  classical
  by_contra hno
  push Not at hno
  let dg : Fin k → ℕ := fun i => (D.filter fun e => e.1 = i ∨ e.2 = i).card
  let T := univ.filter fun i => 0 < dg i
  have hsum : ∑ i, dg i = 2 * D.card := by
    dsimp only [dg]
    simp only [card_filter]
    rw [sum_comm]
    have : ∀ e ∈ D, (∑ i : Fin k, if e.1 = i ∨ e.2 = i then 1 else 0) = 2 := by
      intro e he
      rw [← card_filter]
      have : (univ.filter fun i => e.1 = i ∨ e.2 = i) = {e.1, e.2} := by ext i; simp [eq_comm]
      rw [this, card_pair (hD e he).ne]
    rw [sum_congr rfl this, sum_const, smul_eq_mul, Nat.mul_comm]
  have hT : 2 * T.card ≤ 2 * D.card := by
    rw [← hsum, ← sum_subset (subset_univ T) (fun i _ h => by
      by_contra hh
      exact h (mem_filter.2 ⟨mem_univ _, Nat.pos_of_ne_zero hh⟩)), Nat.mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    have h1 := (mem_filter.1 hi).2
    have h2 : dg i ≠ 1 := hno i
    omega
  obtain ⟨e0, he0⟩ := hne
  have tm : ∀ e ∈ D, e.1 ∈ T ∧ e.2 ∈ T := fun e he =>
    ⟨mem_filter.2 ⟨mem_univ _, card_pos.2 ⟨e, mem_filter.2 ⟨he, Or.inl rfl⟩⟩⟩, mem_filter.2 ⟨mem_univ _, card_pos.2 ⟨e, mem_filter.2 ⟨he, Or.inr rfl⟩⟩⟩⟩
  let t0 := e0.1
  have ht0 : t0 ∈ T := (tm e0 he0).1
  let St := (T.erase t0).image fun t => (t0, t)
  have two : ∀ a : ZMod 2, a + a = 0 := by decide
  have inS : ∀ t ∈ T, ph (t0, t) ∈ Submodule.span (ZMod 2) (ph '' (St : Set (Fin k × Fin k))) := by
    intro t ht
    by_cases h : t = t0
    · have : ph (t0, t) = 0 := by rw [h]; exact LinearMap.ext fun x => by rw [ph_app]; exact two (x t0)
      rw [this]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨(t0, t), mem_coe.2 (mem_image.2 ⟨t, mem_erase.2 ⟨h, ht⟩, rfl⟩), rfl⟩
  have hsp : Submodule.span (ZMod 2) (ph '' (D : Set (Fin k × Fin k))) ≤ Submodule.span (ZMod 2) (ph '' (St : Set (Fin k × Fin k))) := by
    rw [Submodule.span_le]
    rintro f ⟨e, he, rfl⟩
    have e1 : ph e = ph (t0, e.1) + ph (t0, e.2) := LinearMap.ext fun x => by
      rw [LinearMap.add_apply, ph_app, ph_app, ph_app]
      dsimp only
      linear_combination -(two (x t0))
    rw [SetLike.mem_coe, e1]
    exact Submodule.add_mem _ (inS _ (tm e (mem_coe.1 he)).1) (inS _ (tm e (mem_coe.1 he)).2)
  have c1 := Submodule.finrank_mono hsp
  have c2 := span_card St
  have c3 : St.card ≤ T.card - 1 := card_image_le.trans (by rw [card_erase_of_mem ht0])
  have c4 : 0 < T.card := card_pos.2 ⟨t0, ht0⟩
  omega

theorem cosets2 {k a b : ℕ} (hab : a + b = k) (l : Vc k → Fin (2 ^ a)) (r : Vc k → Fin (2 ^ b))
    (p : Vc k → Fin (2 ^ b) → ZMod 2) (q : Vc k → Fin (2 ^ a) → ZMod 2) (hpq : ∀ x y, dt x y = p x (r y) + q y (l x)) :
    ∃ A B : Submodule (ZMod 2) (Vc k), Module.finrank (ZMod 2) A = b ∧ Module.finrank (ZMod 2) B = a ∧
      (∀ x x', l x = l x' ↔ x - x' ∈ A) ∧ ∀ y y', r y = r y' ↔ y - y' ∈ B := cosets k a b hab l r p q hpq

noncomputable def rk {k : ℕ} (A : Submodule (ZMod 2) (Vc k)) (X : Set (Du k)) : ℕ :=
  Module.finrank (ZMod 2) (Submodule.span (ZMod 2) X ⊔ A.dualAnnihilator : Submodule (ZMod 2) (Du k))
noncomputable def an {k : ℕ} (A : Submodule (ZMod 2) (Vc k)) : ℕ := Module.finrank (ZMod 2) A.dualAnnihilator
noncomputable def kr {k : ℕ} (A : Submodule (ZMod 2) (Vc k)) (X : Set (Du k)) : ℕ := Module.finrank (ZMod 2) (KK A X)
noncomputable def fr {k : ℕ} (A : Submodule (ZMod 2) (Vc k)) : ℕ := Module.finrank (ZMod 2) A

theorem rk_kr {k : ℕ} (A : Submodule (ZMod 2) (Vc k)) (X : Set (Du k)) : rk A X + kr A X = k := KK_rank A X
theorem an_fr {k : ℕ} (A : Submodule (ZMod 2) (Vc k)) : an A + fr A = k := ann_rank A
theorem an_le {k : ℕ} (A : Submodule (ZMod 2) (Vc k)) (X : Set (Du k)) : an A ≤ rk A X := by
  have h1 := rk_kr A X
  have h2 := an_fr A
  have h3 : kr A X ≤ fr A := Submodule.finrank_mono inf_le_left
  omega
theorem kr_all {k : ℕ} (hk : 2 ≤ k) (A : Submodule (ZMod 2) (Vc k)) (X : Set (Du k)) (h : ∀ e : Fin k × Fin k, ph e ∈ Submodule.span (ZMod 2) X) : kr A X ≤ del A := by
  have h1 : kr A X ≤ kr A (allS k) := Submodule.finrank_mono (KK_mono A (by rintro f ⟨e, _, rfl⟩; exact h e))
  have h2 : kr A (allS k) = del A := KK_all hk A
  omega
theorem rk_le {k : ℕ} (A : Submodule (ZMod 2) (Vc k)) (X : Set (Du k)) : rk A X ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) X) + an A :=
  Submodule.finrank_add_le_finrank_add_finrank _ _
theorem rk_union {k : ℕ} (A : Submodule (ZMod 2) (Vc k)) (X Y Z : Set (Du k)) (h : X ⊆ Y ∪ Z) : rk A X ≤ rk A Y + Module.finrank (ZMod 2) (Submodule.span (ZMod 2) Z) := by
  refine le_trans (Submodule.finrank_mono (t := (Submodule.span (ZMod 2) Y ⊔ A.dualAnnihilator) ⊔ Submodule.span (ZMod 2) Z) ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  refine sup_le ?_ (le_sup_of_le_left le_sup_right)
  rw [Submodule.span_le]
  intro f hf
  rcases h hf with h | h
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span h))
  · exact Submodule.mem_sup_right (Submodule.subset_span h)

theorem inter2 {k : ℕ} [DecidableEq (Du k)] (E : Finset (Du k)) (A B : Submodule (ZMod 2) (Vc k)) (m : ℕ)
      (h : ∀ X ⊆ E, an A + an B + m ≤ rk A (X : Set (Du k)) + rk B ((E \ X : Finset (Du k)) : Set (Du k))) :
      ∃ J ⊆ E, J.card = m ∧ rk A (J : Set (Du k)) = an A + m ∧ rk B (J : Set (Du k)) = an B + m := inter E A.dualAnnihilator B.dualAnnihilator m h

theorem abs {k a b : ℕ} (hk : 2 ≤ k) (hab : a + b = k) (l : Vc k → Fin (2 ^ a)) (r : Vc k → Fin (2 ^ b))
    (p : Vc k → Fin (2 ^ b) → ZMod 2) (q : Vc k → Fin (2 ^ a) → ZMod 2) (hpq : ∀ x y, dt x y = p x (r y) + q y (l x)) :
    ∃ A B : Submodule (ZMod 2) (Vc k), (∀ x x', l x = l x' ↔ x - x' ∈ A) ∧ (∀ y y', r y = r y' ↔ y - y' ∈ B) ∧
      (∀ c d, Ex l r (Pr k) c d ↔ b - del A ≤ c ∨ a - del B ≤ d) ∧
      ∃ J ⊆ Pr k, J.card = min (b - del A) (a - del B) ∧ (∀ D ⊆ J, D.Nonempty → ∃ i : Fin k, (D.filter fun e => e.1 = i ∨ e.2 = i).card = 1) ∧
        ∀ D ⊆ J, ∀ c d, Ex l r D c d ↔ D.card ≤ c + d := by
  classical
  obtain ⟨A, B, fA, fB, hl, hr⟩ := cosets2 hab l r p q hpq
  have nA := an_fr A
  have nB := an_fr B
  have fA' : fr A = b := fA
  have fB' : fr B = a := fB
  have dA : del A ≤ fr A := del_le A hk
  have dB : del B ≤ fr B := del_le B hk
  have Prm : ∀ e, e ∈ Pr k ↔ e.1 < e.2 := fun e => by simp [Pr]
  refine ⟨A, B, hl, hr, fun c d => ⟨fun hex => ?_, fun h => ?_⟩, ?_⟩
  · obtain ⟨HA, HB, h1, h2, h3⟩ := ex_low l r p q hpq A B hl hr (Pr k) (fun e he => ((Prm e).1 he).ne) c d hex
    rcases dich (ph '' (HA : Set (Fin k × Fin k))) (ph '' (HB : Set (Fin k × Fin k))) (fun e he => (h1 e ((Prm e).2 he)).imp (fun h => ⟨e, mem_coe.2 h, rfl⟩) (fun h => ⟨e, mem_coe.2 h, rfl⟩)) with h | h
    · left
      have h4 := kr_all hk A _ h
      have h2' : fr A ≤ c + kr A (ph '' (HA : Set (Fin k × Fin k))) := h2
      omega
    · right
      have h4 := kr_all hk B _ h
      have h3' : fr B ≤ d + kr B (ph '' (HB : Set (Fin k × Fin k))) := h3
      omega
  · have ne : ∀ e ∈ Pr k, e.1 ≠ e.2 := fun e he => ((Prm e).1 he).ne
    rcases h with h | h
    · exact ex_up l r p q hpq (Pr k) (Pr k) ∅ (fun e he => ⟨ne e he, Or.inl he⟩) c d (info_all hk l A hl c (by omega) _) (info_set r d ∅ (by simp))
    · exact ex_up l r p q hpq (Pr k) ∅ (Pr k) (fun e he => ⟨ne e he, Or.inr he⟩) c d (info_set l c ∅ (by simp)) (info_all hk r B hr d (by omega) _)
  · let m := min (b - del A) (a - del B)
    obtain ⟨J', hJE, hJc, rA, rB⟩ := inter2 ((Pr k).image ph) A B m (by
      intro X hX
      have kA := rk_kr A (X : Set (Du k))
      have kB := rk_kr B (((Pr k).image ph \ X : Finset (Du k)) : Set (Du k))
      have g1 := an_le A (X : Set (Du k))
      have g2 := an_le B (((Pr k).image ph \ X : Finset (Du k)) : Set (Du k))
      rcases dich (X : Set (Du k)) (((Pr k).image ph \ X : Finset (Du k)) : Set (Du k)) (fun e he => by
        by_cases h : ph e ∈ X
        · exact Or.inl (mem_coe.2 h)
        · exact Or.inr (mem_coe.2 (mem_sdiff.2 ⟨mem_image_of_mem _ ((Prm e).2 he), h⟩))) with h | h
      · have := kr_all hk A _ h
        omega
      · have := kr_all hk B _ h
        omega)
    let J := (Pr k).filter fun e => ph e ∈ J'
    have hJi : J.image ph = J' := by
      ext f
      constructor
      · intro hf; obtain ⟨e, he, rfl⟩ := mem_image.1 hf; exact (mem_filter.1 he).2
      · intro hf
        obtain ⟨e, he, rfl⟩ := mem_image.1 (hJE hf)
        exact mem_image_of_mem _ (mem_filter.2 ⟨he, hf⟩)
    have hJ : J.card = m := by
      rw [← hJc, ← hJi, card_image_of_injOn]
      intro e he e' he' h
      exact ph_inj ((Prm e).1 (mem_filter.1 (mem_coe.1 he)).1) ((Prm e').1 (mem_filter.1 (mem_coe.1 he')).1) h
    have hJs : (ph '' (J : Set (Fin k × Fin k))) = (J' : Set (Du k)) := by rw [← hJi, coe_image]
    have sub : ∀ Z : Submodule (ZMod 2) (Vc k), rk Z (J' : Set (Du k)) = an Z + m → ∀ D ⊆ J, an Z + D.card ≤ rk Z (ph '' (D : Set (Fin k × Fin k))) := by
      intro Z hZ D hD
      have g1 := rk_union Z (J' : Set (Du k)) (ph '' (D : Set (Fin k × Fin k))) (ph '' ((J \ D : Finset _) : Set (Fin k × Fin k))) (by
        rw [← hJs]
        rintro f ⟨e, he, rfl⟩
        by_cases h : e ∈ D
        · exact Or.inl ⟨e, mem_coe.2 h, rfl⟩
        · exact Or.inr ⟨e, mem_coe.2 (mem_sdiff.2 ⟨mem_coe.1 he, h⟩), rfl⟩)
      have g3 := span_card (J \ D)
      have g4 := card_sdiff_of_subset hD
      have g5 := card_le_card hD
      omega
    refine ⟨J, filter_subset _ _, hJ, fun D hD hne => ?_, fun D hD c d => ⟨fun hex => ?_, fun h => ?_⟩⟩
    · refine forest D (fun e he => (Prm e).1 (mem_filter.1 (hD he)).1) hne ?_
      have g1 := sub _ rA D hD
      have g2 := rk_le A (ph '' (D : Set (Fin k × Fin k)))
      omega
    · obtain ⟨HA, HB, h1, h2, h3⟩ := ex_low l r p q hpq A B hl hr D (fun e he => ((Prm e).1 (mem_filter.1 (hD he)).1).ne) c d hex
      have side : ∀ (Z : Submodule (ZMod 2) (Vc k)) (H : Finset (Fin k × Fin k)), kr Z (ph '' (H : Set (Fin k × Fin k))) ≤ kr Z (ph '' ((D.filter (· ∈ H) : Finset _) : Set (Fin k × Fin k))) := by
        intro Z H
        refine Submodule.finrank_mono (KK_mono Z ?_)
        rintro f ⟨e, he, rfl⟩
        exact Submodule.subset_span ⟨e, mem_coe.2 (mem_filter.1 (mem_coe.1 he)).2, rfl⟩
      have g1 := sub _ rA (D.filter (· ∈ HA)) ((filter_subset _ _).trans hD)
      have g2 := sub _ rB (D.filter (· ∈ HB)) ((filter_subset _ _).trans hD)
      have k1 := rk_kr A (ph '' ((D.filter (· ∈ HA) : Finset _) : Set (Fin k × Fin k)))
      have k2 := rk_kr B (ph '' ((D.filter (· ∈ HB) : Finset _) : Set (Fin k × Fin k)))
      have s1 := side A HA
      have h2' : fr A ≤ c + kr A (ph '' (HA : Set (Fin k × Fin k))) := h2
      have h3' : fr B ≤ d + kr B (ph '' (HB : Set (Fin k × Fin k))) := h3
      have s2 := side B HB
      have u : D.card ≤ (D.filter (· ∈ HA)).card + (D.filter (· ∈ HB)).card := by
        refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
        rcases h1 e he with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨he, h⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨he, h⟩)
      omega
    · obtain ⟨D1, hD1, hc⟩ := exists_subset_card_eq (s := D) (n := min c D.card) (min_le_right _ _)
      refine ex_up l r p q hpq D D1 (D \ D1) (fun e he => ⟨((Prm e).1 (mem_filter.1 (hD he)).1).ne, ?_⟩) c d (info_set l c D1 (by omega)) (info_set r d _ (by rw [card_sdiff_of_subset hD1]; omega))
      by_cases h : e ∈ D1
      · exact Or.inl h
      · exact Or.inr (mem_sdiff.2 ⟨he, h⟩)

end PEqualNP.Outside.L_lib_3281

namespace PEqualNP.Outside.L_lib_3281
open Finset

def tz {k : ℕ} (x : Fin k → Bool) : Vc k := fun i => if x i = true then 1 else 0
def fz {k : ℕ} (v : Vc k) : Fin k → Bool := fun i => decide (v i = 1)
def bz (b : Bool) : ZMod 2 := if b = true then 1 else 0
theorem z2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
theorem fz_tz {k : ℕ} (x : Fin k → Bool) : fz (tz x) = x := by
  funext i
  unfold fz tz
  cases x i <;> simp
theorem tz_fz {k : ℕ} (v : Vc k) : tz (fz v) = v := by
  funext i
  unfold fz tz
  rcases z2 (v i) with h | h <;> simp [h]
theorem bz_xor (a b : Bool) : bz (xor a b) = bz a + bz b := by cases a <;> cases b <;> decide
theorem bz_one (a : Bool) : bz a = 1 ↔ a = true := by cases a <;> decide

theorem dt_odd {k : ℕ} (x y : Fin k → Bool) : dt (tz x) (tz y) = if (univ.filter fun i => x i = true ∧ y i = true).card % 2 = 1 then 1 else 0 := by
  have h : dt (tz x) (tz y) = ((univ.filter fun i => x i = true ∧ y i = true).card : ZMod 2) := by
    unfold dt
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    unfold tz
    cases x i <;> cases y i <;> simp
  rw [h]
  generalize (univ.filter fun i => x i = true ∧ y i = true).card = c
  have : (c : ZMod 2) = ((c % 2 : ℕ) : ZMod 2) := by rw [ZMod.natCast_mod]
  rw [this]
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rw [h] <;> simp

theorem tz_not {k : ℕ} (x : Fin k → Bool) : tz (fun i => !(x i)) - tz x = one k := by
  funext i
  unfold one
  rw [Pi.sub_apply]
  have : ∀ b : Bool, ((if (!b) = true then (1 : ZMod 2) else 0) - if b = true then 1 else 0) = 1 := by decide
  exact this (x i)

theorem comm {k a b : ℕ} {Ω : Type} (hk : 2 ≤ k) (hab : a + b = k) (X Y : (Fin k → Bool) → Ω) (hX : Function.Injective X) (hY : Function.Injective Y)
    (gd : (Fin k → Bool) → (Fin k → Bool) → Equiv.Perm (Fin k) → Prop)
    (hgd : ∀ x y π, gd x y π ↔ (univ.filter fun i : Fin k => x i = true ∧ y (π i) = true).card % 2 = 1)
    (L : Ω → Fin (2 ^ a)) (R : Ω → Fin (2 ^ b))
    (h : ∃ (p : Ω → Fin (2 ^ b) → Bool) (q : Ω → Fin (2 ^ a) → Bool), ∀ x y, (Bool.xor (p (X x) (R (Y y))) (q (Y y) (L (X x))) = true ↔ gd x y 1)) :
    ∃ P Q : ℕ, (P = b - (@ite _ (∀ x, L (X (fun i => !(x i))) = L (X x)) (Classical.propDecidable _) 1 0)) ∧ (Q = a - (@ite _ (∀ y, R (Y (fun i => !(y i))) = R (Y y)) (Classical.propDecidable _) 1 0)) ∧
      ∃ ex : Finset (Fin k × Fin k) → ℕ → ℕ → Prop,
        (∀ H c d, ex H c d ↔ ∃ (sendL : Ω → Fin (2 ^ b) → Fin (2 ^ c)) (sendR : Ω → Fin (2 ^ a) → Fin (2 ^ d))
              (left : (Fin k × Fin k) → Ω → Fin (2 ^ b) → Fin (2 ^ d) → Bool) (right : (Fin k × Fin k) → Ω → Fin (2 ^ a) → Fin (2 ^ c) → Bool),
              ∀ e ∈ H, ∀ x y, (Bool.xor (left e (X x) (R (Y y)) (sendR (Y y) (L (X x)))) (right e (Y y) (L (X x)) (sendL (X x) (R (Y y))))) = true ↔ gd x y (Equiv.swap e.1 e.2)) ∧
        (∀ c d, ex (Pr k) c d ↔ P ≤ c ∨ Q ≤ d) ∧
        ∃ J ⊆ Pr k, J.card = min P Q ∧ (∀ D ⊆ J, D.Nonempty → ∃ i : Fin k, (D.filter fun e => e.1 = i ∨ e.2 = i).card = 1) ∧
          ∀ D ⊆ J, ∀ c d, ex D c d ↔ D.card ≤ c + d := by
  classical
  let l : Vc k → Fin (2 ^ a) := fun v => L (X (fz v))
  let r : Vc k → Fin (2 ^ b) := fun v => R (Y (fz v))
  have gv : ∀ x y π, (if gd x y π then (1 : ZMod 2) else 0) = dt (tz x) (fun i => tz y (π i)) := by
    intro x y π
    have : (fun i => tz y (π i)) = tz (fun i => y (π i)) := rfl
    rw [this, dt_odd]
    simp only [hgd]
  have conv : ∀ (u : Bool) x y π, (u = true ↔ gd x y π) ↔ bz u = dt (tz x) (fun i => tz y (π i)) := by
    intro u x y π
    rw [← gv]
    unfold bz
    by_cases hg : gd x y π <;> cases u <;> simp [hg]
  obtain ⟨p, q, hpq⟩ := h
  obtain ⟨A, B, hl, hr, hall, J, hJ, hJc, hJf, hJe⟩ := abs hk hab l r (fun v β => bz (p (X (fz v)) β)) (fun v α => bz (q (Y (fz v)) α)) (by
    intro x y
    have := (conv _ _ _ _).1 (hpq (fz x) (fz y))
    rw [bz_xor] at this
    have e : dt (tz (fz x)) (fun i => tz (fz y) ((1 : Equiv.Perm (Fin k)) i)) = dt x y := by
      rw [tz_fz, tz_fz]; rfl
    rw [e] at this
    exact this.symm)
  have dA : del A = @ite _ (∀ x, L (X (fun i => !(x i))) = L (X x)) (Classical.propDecidable _) 1 0 := by
    have : one k ∈ A ↔ ∀ x, L (X (fun i => !(x i))) = L (X x) := by
      constructor
      · intro h1 x
        have := (hl (tz fun i => !(x i)) (tz x)).2 (by rw [tz_not]; exact h1)
        dsimp only [l] at this
        rwa [fz_tz, fz_tz] at this
      · intro h1
        have h2 := h1 (fun _ => false)
        have := (hl (tz fun i => !((fun _ : Fin k => false) i)) (tz fun _ => false)).1 (by
          dsimp only [l]
          rw [fz_tz, fz_tz]; exact h2)
        rwa [tz_not] at this
    unfold del
    by_cases h0 : one k ∈ A
    · rw [if_pos h0, if_pos (this.1 h0)]
    · rw [if_neg h0, if_neg (fun hh => h0 (this.2 hh))]
  have dB : del B = @ite _ (∀ x, R (Y (fun i => !(x i))) = R (Y x)) (Classical.propDecidable _) 1 0 := by
    have : one k ∈ B ↔ ∀ x, R (Y (fun i => !(x i))) = R (Y x) := by
      constructor
      · intro h1 x
        have := (hr (tz fun i => !(x i)) (tz x)).2 (by rw [tz_not]; exact h1)
        dsimp only [r] at this
        rwa [fz_tz, fz_tz] at this
      · intro h1
        have h2 := h1 (fun _ => false)
        have := (hr (tz fun i => !((fun _ : Fin k => false) i)) (tz fun _ => false)).1 (by
          dsimp only [r]
          rw [fz_tz, fz_tz]; exact h2)
        rwa [tz_not] at this
    unfold del
    by_cases h0 : one k ∈ B
    · rw [if_pos h0, if_pos (this.1 h0)]
    · rw [if_neg h0, if_neg (fun hh => h0 (this.2 hh))]
  refine ⟨b - del A, a - del B, by rw [dA], by rw [dB], Ex l r, fun H c d => ?_, hall, J, hJ, hJc, hJf, hJe⟩
  constructor
  · rintro ⟨sL, sR, lf, rt, hh⟩
    let iX : Ω → Vc k := fun w => if h : ∃ x, X x = w then tz h.choose else 0
    let iY : Ω → Vc k := fun w => if h : ∃ x, Y x = w then tz h.choose else 0
    have eX : ∀ x, iX (X x) = tz x := by
      intro x
      have hx : ∃ x', X x' = X x := ⟨x, rfl⟩
      dsimp only [iX]
      rw [dif_pos hx, hX hx.choose_spec]
    have eY : ∀ x, iY (Y x) = tz x := by
      intro x
      have hx : ∃ x', Y x' = Y x := ⟨x, rfl⟩
      dsimp only [iY]
      rw [dif_pos hx, hY hx.choose_spec]
    refine ⟨fun w β => sL (iX w) β, fun w α => sR (iY w) α, fun e w β m => decide (lf e (iX w) β m = 1), fun e w α m => decide (rt e (iY w) α m = 1), fun e he x y => ?_⟩
    rw [conv, bz_xor]
    have bd : ∀ u : ZMod 2, bz (decide (u = 1)) = u := by decide
    dsimp only
    rw [bd, bd, eX, eY]
    have := hh e he (tz x) (tz y)
    dsimp only [l, r] at this
    rw [fz_tz, fz_tz] at this
    exact this
  · rintro ⟨sL, sR, lf, rt, hh⟩
    refine ⟨fun v β => sL (X (fz v)) β, fun v α => sR (Y (fz v)) α, fun e v β m => bz (lf e (X (fz v)) β m), fun e v α m => bz (rt e (Y (fz v)) α m), fun e he x y => ?_⟩
    have := (conv _ _ _ _).1 (hh e he (fz x) (fz y))
    rw [bz_xor, tz_fz, tz_fz] at this
    exact this

end PEqualNP.Outside.L_lib_3281

theorem PEqualNP.Outside.L_lib_3281 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  ∀ k : ℕ, 2 ≤ k → 24*k+16 ≤ n →
    let I := Fin k
    let W := I → Bool
    let dot := fun (x y : W) => decide
      (((Finset.univ.filter (fun i : I => x i = true ∧ y i = true)).card % 2) = 1)
    ∃ (X Y : W → Finset E) (C : Equiv.Perm I → Finset E),
      Function.Injective X ∧ Function.Injective Y ∧
      (∀ x y π, Disjoint (X x) (Y y) ∧ Disjoint (X x) (C π) ∧ Disjoint (Y y) (C π)) ∧
      (∀ i j : I, let D := C (Equiv.swap i j)
                  (D \ C 1).card + (C 1 \ D).card ≤ 64) ∧
      (∀ π x y, let D := X x ∪ Y y ∪ C π
                D ∈ F ∧ (good D ↔ dot x (fun i => y (π i)) = true)) ∧
      ∀ a b : ℕ, a+b = k →
        let pairs := Finset.univ.filter (fun e : I × I => e.1 < e.2)
        ∀ (L : Finset E → Fin (2^a)) (R : Finset E → Fin (2^b)),
          (∃ (p : Finset E → Fin (2^b) → Bool) (q : Finset E → Fin (2^a) → Bool),
            ∀ x y, (Bool.xor (p (X x) (R (Y y))) (q (Y y) (L (X x))) = true ↔
              good (X x ∪ Y y ∪ C 1))) →
          let p := b - (if ∀ x : W, L (X (fun i => !(x i))) = L (X x) then 1 else 0)
          let q := a - (if ∀ y : W, R (Y (fun i => !(y i))) = R (Y y) then 1 else 0)
          let exact := fun (H : Finset (I × I)) (c d : ℕ) =>
            ∃ (sendL : Finset E → Fin (2^b) → Fin (2^c))
              (sendR : Finset E → Fin (2^a) → Fin (2^d))
              (left : (I × I) → Finset E → Fin (2^b) → Fin (2^d) → Bool)
              (right : (I × I) → Finset E → Fin (2^a) → Fin (2^c) → Bool),
              ∀ e ∈ H, ∀ x y, let u := X x
                               let v := Y y
                               (Bool.xor (left e u (R v) (sendR v (L u)))
                                 (right e v (L u) (sendL u (R v)))) = true ↔
                                 good (u ∪ v ∪ C (Equiv.swap e.1 e.2))
          (∀ c d, exact pairs c d ↔ p ≤ c ∨ q ≤ d) ∧
          ∃ J ⊆ pairs, J.card = min p q ∧
            (∀ D ⊆ J, D.Nonempty → ∃ i : I, (D.filter (fun e => e.1=i ∨ e.2=i)).card = 1) ∧
            ∀ D ⊆ J, ∀ c d, exact D c d ↔ D.card ≤ c+d) := by
  intro m len n V E s l t r hsl htr F good k hk hn I W dot
  obtain ⟨X, Y, C, iX, iY, hdis, hsw, hgeo⟩ := PEqualNP.Outside.L_lib_3281.geo k (2 * m + 2 - 1 - 24 * k) (by omega) (by omega) (2 * m + 1 + 1) (by omega) s l t r hsl htr
  have un : ∀ P Q : Finset (Fin (2 * m + 1 + 1) × Fin (2 * m + 1 + 1)), (@max (Finset (Fin (2 * m + 1 + 1) × Fin (2 * m + 1 + 1))) (@Finset.instMax (Fin (2 * m + 1 + 1) × Fin (2 * m + 1 + 1)) (fun a b => Classical.propDecidable (a = b))) P Q) = P ∪ Q := by
    intro P Q; ext z
    rw [@Finset.mem_union _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_union]
  have sdm : ∀ P Q : Finset (Fin (2 * m + 1 + 1) × Fin (2 * m + 1 + 1)), (@SDiff.sdiff (Finset (Fin (2 * m + 1 + 1) × Fin (2 * m + 1 + 1))) (@Finset.instSDiff (Fin (2 * m + 1 + 1) × Fin (2 * m + 1 + 1)) (fun a b => Classical.propDecidable (a = b))) P Q) = P \ Q := by
    intro P Q; ext z
    rw [@Finset.mem_sdiff _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_sdiff]
  have mfg : ∀ {α : Type} {p : α → Prop} {i : DecidablePred p} {s : Finset α} {a : α}, a ∈ @Finset.filter α p i s ↔ a ∈ s ∧ p a := fun {_ _ _ _ _} => Finset.mem_filter
  have hgood : ∀ π x y, good (X x ∪ Y y ∪ C π) ↔ (Finset.univ.filter fun i : Fin k => x i = true ∧ y (π i) = true).card % 2 = 1 := fun π x y => (hgeo π x y).2.2
  refine ⟨X, Y, C, iX, iY, hdis, fun i j => ?_, fun π x y => ?_, ?_⟩
  · dsimp only
    rw [sdm, sdm]
    have := hsw i j
    convert this using 6
  · dsimp only
    rw [un, un]
    obtain ⟨c1, ⟨f, f1, f2, f3, f4, f5⟩, _⟩ := hgeo π x y
    refine ⟨mfg.2 ⟨@Finset.mem_univ _ (_) _, c1, ?_⟩, ?_⟩
    · let g : Fin 2 × Fin (len + 1) → V ⊕ V := fun z => f (decide (z.1 = 1)) z.2.val
      have gi : Function.Injective g := by
        rintro ⟨j, p⟩ ⟨j', p'⟩ h
        obtain ⟨e1, e2⟩ := f1 _ _ _ _ (Nat.lt_succ_iff.1 p.isLt) (Nat.lt_succ_iff.1 p'.isLt) h
        have e0 : ∀ a b : Fin 2, decide (a = 1) = decide (b = 1) → a = b := by decide
        rw [e0 j j' e1, Fin.ext e2]
      have gb : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2 ⟨gi, by
        rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
        omega⟩
      refine ⟨Equiv.ofBijective g gb, f2, f3, f4, fun j i => ?_⟩
      exact f5 (decide (j = 1)) i.val i.isLt
    · rw [hgood]
      refine Iff.trans ?_ (@decide_eq_true_iff _ (Classical.propDecidable _)).symm
      have : (Finset.univ.filter fun i : Fin k => x i = true ∧ y (π i) = true).card = (@Finset.filter I (fun i : I => x i = true ∧ (fun i => y (π i)) i = true) (fun _ => Classical.propDecidable _) Finset.univ).card := by
        refine congrArg Finset.card (Finset.ext fun z => ?_)
        rw [mfg, mfg]
      rw [this]
  · intro a b hab pairs L R h p q exact'
    obtain ⟨P, Q, hP, hQ, ex, hex, hall, J, hJ, hJc, hJf, hJe⟩ := PEqualNP.Outside.L_lib_3281.comm hk hab X Y iX iY (fun x y π => good (X x ∪ Y y ∪ C π)) (fun x y π => hgood π x y) L R (by
      obtain ⟨p0, q0, h0⟩ := h
      refine ⟨p0, q0, fun x y => ?_⟩
      have := h0 x y
      rw [un, un] at this
      exact this)
    have hpairs : pairs = PEqualNP.Outside.L_lib_3281.Pr k := by
      refine Finset.ext fun z => ?_
      unfold PEqualNP.Outside.L_lib_3281.Pr
      rw [mfg, mfg]
    have hp : p = P := hP.symm
    have hq : q = Q := hQ.symm
    have hexact : ∀ H c d, exact' H c d ↔ ex H c d := by
      intro H c d
      rw [hex]
      refine exists_congr fun sL => exists_congr fun sR => exists_congr fun lf => exists_congr fun rt => forall_congr' fun e => forall_congr' fun _ => forall_congr' fun x => forall_congr' fun y => ?_
      dsimp only
      rw [un, un]
      congr!
    rw [hp, hq, hpairs]
    refine ⟨fun c d => (hexact _ c d).trans (hall c d), J, hJ, hJc, fun D hD hne => ?_, fun D hD c d => (hexact D c d).trans (hJe D hD c d)⟩
    obtain ⟨i, hi⟩ := hJf D hD hne
    refine ⟨i, ?_⟩
    rw [← hi]
    refine congrArg Finset.card (Finset.ext fun z => ?_)
    rw [mfg, mfg]
