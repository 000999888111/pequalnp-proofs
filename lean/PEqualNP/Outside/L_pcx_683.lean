import PEqualNP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace PEqualNP.Outside.L_pcx_683

abbrev K := ZMod 3
abbrev W (l r : ℕ) := (Fin l ⊕ Fin r) → K

def Left {l r : ℕ} (U : Submodule K (W l r)) : Submodule K U := by
  refine { carrier := {x | ∀ j, x.val (.inr j) = 0}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }
  · intro a b ha hb j; change a.val (.inr j) + b.val (.inr j) = 0; rw [ha j, hb j, add_zero]
  · simp
  · intro c a ha j; change c * a.val (.inr j) = 0; rw [ha j, mul_zero]

def Right {l r : ℕ} (U : Submodule K (W l r)) : Submodule K U := by
  refine { carrier := {x | ∀ j, x.val (.inl j) = 0}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }
  · intro a b ha hb j; change a.val (.inl j) + b.val (.inl j) = 0; rw [ha j, hb j, add_zero]
  · simp
  · intro c a ha j; change c * a.val (.inl j) = 0; rw [ha j, mul_zero]

abbrev S {l r : ℕ} (U : Submodule K (W l r)) := Left U ⊔ Right U
abbrev Q {l r : ℕ} (U : Submodule K (W l r)) := U ⧸ S U
theorem split_card {l r : ℕ} (U : Submodule K (W l r)) :
    Nat.card U = Nat.card (Q U) * (Nat.card (Left U) * Nat.card (Right U)) := by
  rw [Submodule.card_eq_card_quotient_mul_card (S U), mul_comm (Nat.card (S U))]
  congr 1
  rw [← Nat.card_prod]
  classical
  apply Nat.card_congr
  let f : Left U × Right U →ₗ[K] U := (Left U).subtype.coprod (Right U).subtype
  have h : LinearMap.range f = S U := by
    rw [LinearMap.range_coprod]; simp
  have hf : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ eqv
    change x.val + y.val = u.val + v.val at eqv
    have el : x = u := by
      apply Subtype.ext
      apply Subtype.ext
      funext i
      cases i with
      | inl k =>
        have e := congrArg (fun p : U => p.val (.inl k)) eqv
        change x.val.val (.inl k) + y.val.val (.inl k) = u.val.val (.inl k) + v.val.val (.inl k) at e
        simpa only [y.property k, v.property k, add_zero] using e
      | inr k => exact (x.property k).trans (u.property k).symm
    subst u
    exact Prod.ext rfl (Subtype.ext (add_left_cancel eqv))
  exact ((LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ h)).symm.toEquiv
def splice {l r : ℕ} (x y : W l r) : W l r :=
  Sum.elim (fun j => x (.inl j)) (fun j => y (.inr j))

theorem class_eq_of_splice {l r : ℕ} {U : Submodule K (W l r)} (x y : U)
    (hs : splice x.val y.val ∈ U) : (S U).mkQ x = (S U).mkQ y := by
  apply sub_eq_zero.mp
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let s : U := ⟨_, hs⟩
  apply Submodule.mem_sup.mpr
  refine ⟨s-y, ?_, x-s, ?_, ?_⟩
  · intro j
    change y.val (.inr j) - y.val (.inr j) = 0
    exact sub_self _
  · intro j
    change x.val (.inl j) - x.val (.inl j) = 0
    exact sub_self _
  · abel

theorem computedSize {l r : ℕ} (U : Submodule K (W l r)) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let words := Finset.univ.filter (fun x : W l r => x ∈ U)
    let left := words.filter (fun x => ∀ i, x (.inr i) = 0)
    let right := words.filter (fun x => ∀ i, x (.inl i) = 0)
    words.card / (left.card * right.card) = Nat.card (Q U) := by
  intro words left right
  classical
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  have hwmem (x : W l r) : x ∈ words ↔ x ∈ U := by simp [words]
  have hlmem (x : W l r) : x ∈ left ↔ x ∈ U ∧ ∀ i, x (.inr i) = 0 := by simp [left, hwmem]
  have hrmem (x : W l r) : x ∈ right ↔ x ∈ U ∧ ∀ i, x (.inl i) = 0 := by simp [right, hwmem]
  have hw : words.card = Nat.card U := by
    rw [← Fintype.card_coe words, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact { toFun := fun x => ⟨x.val, (hwmem _).mp x.property⟩,
            invFun := fun x => ⟨x.val, (hwmem _).mpr x.property⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hL : left.card = Nat.card (Left U) := by
    rw [← Fintype.card_coe left, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine { toFun := fun x => ⟨⟨x.val, ?_⟩, ?_⟩, invFun := fun x => ⟨x.val.val, ?_⟩,
             left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    · exact ((hlmem _).mp x.property).1
    · exact ((hlmem _).mp x.property).2
    · exact (hlmem _).mpr ⟨x.val.property, x.property⟩
  have hR : right.card = Nat.card (Right U) := by
    rw [← Fintype.card_coe right, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine { toFun := fun x => ⟨⟨x.val, ?_⟩, ?_⟩, invFun := fun x => ⟨x.val.val, ?_⟩,
             left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    · exact ((hrmem _).mp x.property).1
    · exact ((hrmem _).mp x.property).2
    · exact (hrmem _).mpr ⟨x.val.property, x.property⟩
  rw [hw, hL, hR, split_card]
  have hp : 0 < Nat.card (Left U) * Nat.card (Right U) := Nat.mul_pos Nat.card_pos Nat.card_pos
  exact Nat.mul_div_cancel _ hp

open Metric MeasureTheory Module Set
open scoped BigOperators ENNReal

theorem pack {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : I → E) (hn : ∀ i, ‖p i‖ ≤ 9)
    (hd : ∀ i j, i ≠ j → 2 ≤ dist (p i) (p j)) : Fintype.card I ≤ 10 ^ finrank ℝ E := by
  classical
  borelize E
  let μ : Measure E := Measure.addHaar
  let s : Finset I := Finset.univ
  have dis : Set.Pairwise (s : Set I) (fun i j => Disjoint (ball (p i) 1) (ball (p j) 1)) := by
    intro i hi j hj hij
    apply ball_disjoint_ball
    linarith [hd i j hij]
  have sub : (⋃ i ∈ s, ball (p i) 1) ⊆ ball (0 : E) 10 := by
    refine iUnion₂_subset fun i _ => ball_subset_ball' ?_
    rw [dist_zero_right]; linarith [hn i]
  have ineq := measure_mono (μ := μ) sub
  rw [measure_biUnion_finset dis (fun i _ => measurableSet_ball)] at ineq
  have hu (i : I) : μ (ball (p i) 1) = μ (ball (0 : E) 1) := μ.addHaar_ball_center _ _
  simp only [hu, Finset.sum_const, nsmul_eq_mul] at ineq
  rw [μ.addHaar_ball_of_pos (0 : E) (by norm_num : (0:ℝ) < 10)] at ineq
  have val := (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ (by norm_num : (0:ℝ) < 1)).ne'
    measure_ball_lt_top.ne).1 ineq
  have realval := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ (10:ℝ)^finrank ℝ E) val
  simpa [s] using (show s.card ≤ 10^finrank ℝ E by exact_mod_cast realval)

theorem packing_rows {I Z : Type} [Fintype I] [Fintype Z] (A : I → Z → ℝ) (B : Z → I → ℝ)
    (m : I → I → ℝ) (hm : ∀ i j, m i j = ∑ z, A i z * B z j)
    (bounds : ∀ i j, 0 ≤ m i j ∧ m i j ≤ 9) (gap : ∀ i j, i ≠ j → 2 ≤ m i i - m j i) :
    Fintype.card I ≤ 10 ^ Fintype.card Z := by
  classical
  let V := Submodule.span ℝ (Set.range B)
  have mem (i : I) : m i ∈ V := by
    have e : m i = ∑ z, A i z • B z := by funext j; simpa using hm i j
    rw [e]; exact V.sum_mem fun z _ => V.smul_mem _ (Submodule.subset_span (Set.mem_range_self z))
  let p : I → V := fun i => ⟨m i,mem i⟩
  have hn (i : I) : ‖p i‖ ≤ 9 := by
    change ‖m i‖ ≤ 9
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 9)).2
    intro j; simpa only [Real.norm_eq_abs,abs_of_nonneg (bounds i j).1] using (bounds i j).2
  have hd (i j : I) (h : i ≠ j) : 2 ≤ dist (p i) (p j) := by
    change 2 ≤ dist (m i) (m j); rw [dist_eq_norm]
    exact (gap i j h).trans ((le_abs_self _).trans (norm_le_pi_norm (m i - m j) i))
  exact (pack p hn hd).trans (Nat.pow_le_pow_right (by decide +kernel) (finrank_range_le_card B (R := ℝ)))

open Module Submodule Finset
open scoped BigOperators

noncomputable def mon {I J : Type} (v : J → I → ℝ) {s : ℕ} (a : Sym J s) : I → ℝ :=
  (a.val.map v).prod

theorem expand_mem {I J : Type} [Fintype J] (s : ℕ) (v : J → I → ℝ) (c : Fin s → J → ℝ) :
    (∏ k, ∑ z, c k z • v z) ∈ span ℝ (Set.range (mon v (s := s))) := by
  classical
  rw [Finset.prod_univ_sum]
  apply Submodule.sum_mem
  intro u hu
  let a : Sym J s := ⟨Finset.univ.val.map u, by simp⟩
  have h : (∏ k, c k (u k) • v (u k)) = (∏ k, c k (u k)) • mon v a := by
    have hv : mon v a = ∏ k, v (u k) := by
      change ((Finset.univ.val.map u).map v).prod = _
      rw [Multiset.map_map]; rfl
    rw [hv]
    funext j
    simp only [Finset.prod_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))

theorem diagonal_top {I : Type} [Fintype I] (V : Submodule ℝ (I → ℝ)) (P : I → I → ℝ)
    (mem : ∀ i, P i ∈ V) (ons : ∀ i, P i i ≠ 0) (offs : ∀ i j, i ≠ j → P i j = 0) : V = ⊤ := by
  classical
  apply eq_top_iff.mpr
  intro x hx
  have eq : x = ∑ i, (x i / P i i) • P i := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · field_simp [ons j]
    · intro i _ ne; rw [offs i j ne,mul_zero]
    · simp
  rw [eq]; exact V.sum_mem fun i _ => V.smul_mem _ (mem i)

theorem polynomial_rows {I Z : Type} [Fintype I] [Fintype Z] (s : ℕ) (a : Fin s → ℝ)
    (A : I → Z → ℝ) (B : Z → I → ℝ) (m : I → I → ℝ)
    (hm : ∀ i j, m i j = ∑ z, A i z * B z j)
    (hon : ∀ i k, m i i ≠ a k) (hoff : ∀ i j, i ≠ j → ∃ k, m i j = a k) :
    Fintype.card I ≤ (Fintype.card Z + s).choose s := by
  classical
  let v : Option Z → I → ℝ := fun z => z.elim 1 B
  let coeff (i : I) (k : Fin s) (z : Option Z) : ℝ := z.elim (-a k) (A i)
  let P (i j : I) : ℝ := ∏ k, (m i j - a k)
  let V := span ℝ (Set.range (mon v (s := s)))
  have mem (i : I) : P i ∈ V := by
    have e : P i = ∏ k, ∑ z, coeff i k z • v z := by
      funext j
      simp only [P,Finset.prod_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply Finset.prod_congr rfl
      intro k hk
      rw [Fintype.sum_option, hm]
      simp [v,coeff,sub_eq_add_neg,add_comm]
    rw [e]; exact expand_mem s v (coeff i)
  have ht : V = ⊤ := diagonal_top V P mem
    (fun i => Finset.prod_ne_zero_iff.mpr (fun k _ => sub_ne_zero.mpr (hon i k))) (by
      intro i j hij; obtain ⟨k,hk⟩ := hoff i j hij
      exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_eq_zero.mpr hk))
  have hh : finrank ℝ V ≤ Fintype.card (Sym (Option Z) s) := finrank_range_le_card _
  rw [ht,finrank_top,finrank_pi,Sym.card_sym_eq_choose,Fintype.card_option] at hh
  simpa only [Nat.add_right_comm (Fintype.card Z) 1 s, Nat.add_sub_cancel] using hh

open scoped BigOperators

theorem counts {I Z : Type} [Fintype I] [Fintype Z] (A : I → Z → ℕ) (B : Z → I → ℕ)
    (D : ℕ) (hD : 0 < D) (m : I → I → ℕ) (factor : ∀ i j, m i j = ∑ z, A i z * B z j)
    (hon : ∀ i, 7*D ≤ 4*m i i ∧ 4*m i i ≤ 9*D)
    (hoff : ∀ i j, i ≠ j → 3*D ≤ 4*m i j ∧ 4*m i j ≤ 5*D) :
    let s := 2*(D/4)+1
    Fintype.card I ≤ (Fintype.card Z+s).choose s ∧ Fintype.card I ≤ 10^(Fintype.card Z) := by
  intro s
  classical
  let root (k : Fin s) : ℕ := D-D/4+k.val
  have realFactor (i j : I) : (m i j : ℝ) = ∑ z, (A i z : ℝ)*(B z j : ℝ) := by exact_mod_cast factor i j
  refine ⟨polynomial_rows s (fun k => (root k : ℝ)) (fun i z => (A i z : ℝ)) (fun z j => (B z j : ℝ))
    (fun i j => (m i j : ℝ)) realFactor ?_ ?_, ?_⟩
  · intro i k; have lim := k.isLt; dsimp [s] at lim
    have bound := (hon i).1
    exact_mod_cast (show m i i ≠ root k by dsimp [root]; omega)
  · intro i j hij; obtain ⟨lo,hi⟩ := hoff i j hij
    refine ⟨⟨m i j - (D-D/4),by dsimp [s]; omega⟩,?_⟩
    exact_mod_cast (show m i j = D-D/4+(m i j-(D-D/4)) by omega)
  · have d : 0 < (D:ℝ) := by exact_mod_cast hD
    apply packing_rows (fun i z => (4/(D:ℝ)) * A i z) (fun z j => (B z j : ℝ))
      (fun i j => 4/(D:ℝ) * m i j)
    · intro i j; rw [realFactor, Finset.mul_sum]; apply Finset.sum_congr rfl
      intro z _; ring
    · intro i j
      have upper : 4*m i j ≤ 9*D := by
        by_cases eq : i = j
        · subst j; exact (hon i).2
        · have := (hoff i j eq).2; omega
      have hi : 4*(m i j:ℝ) ≤ 9*(D:ℝ) := by exact_mod_cast upper
      constructor
      · positivity
      · rw [div_mul_eq_mul_div, div_le_iff₀ d]; exact hi
    · intro i j ne
      have lo : 7*(D:ℝ) ≤ 4*(m i i:ℝ) := by exact_mod_cast (hon i).1
      have hi : 4*(m j i:ℝ) ≤ 5*(D:ℝ) := by exact_mod_cast (hoff j i ne.symm).2
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, le_div_iff₀ d]; linarith

end PEqualNP.Outside.L_pcx_683

theorem PEqualNP.Outside.L_pcx_683 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ l r h : ℕ,
  let W := (Fin l ⊕ Fin r) → ZMod 3
  let localCount := fun (n a : ℕ) (G : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin a))
      (x : Fin n → ZMod 3) (z : Fin h → ZMod 3) =>
    (Finset.univ.filter (fun y : Fin a → ZMod 3 =>
      let c := Sum.elim (Sum.elim x z) y
      ∀ v w, G.Adj v w → c v ≠ c w)).card
  ∀ (U : Submodule (ZMod 3) W) (D a b : ℕ)
      (G : SimpleGraph ((Fin l ⊕ Fin h) ⊕ Fin a))
      (H : SimpleGraph ((Fin r ⊕ Fin h) ⊕ Fin b)), 0 < D →
    let F := fun x : W => Finset.univ.sum (fun z : Fin h → ZMod 3 =>
      localCount l a G (fun i => x (.inl i)) z *
      localCount r b H (fun i => x (.inr i)) z)
    let target := fun x : W => if x ∈ U then 2 * D else D
    (∀ x, 4 * F x ≤ 4 * target x + D ∧ 4 * target x ≤ 4 * F x + D) →
    let words := Finset.univ.filter (fun x : W => x ∈ U)
    let left := words.filter (fun x => ∀ i, x (.inr i) = 0)
    let right := words.filter (fun x => ∀ i, x (.inl i) = 0)
    let N := words.card / (left.card * right.card)
    let s := 2 * (D / 4) + 1
    N ≤ Nat.choose (3 ^ h + s) s ∧ N ≤ 10 ^ (3 ^ h)) := by
  intro l r h w localCount U D a b G H positive F target approx words left right N s
  classical
  letI : Fintype (PEqualNP.Outside.L_pcx_683.Q U) := Fintype.ofFinite _
  let rep := Function.surjInv (PEqualNP.Outside.L_pcx_683.S U).mkQ_surjective
  have hr (q : PEqualNP.Outside.L_pcx_683.Q U) : (PEqualNP.Outside.L_pcx_683.S U).mkQ (rep q) = q := Function.rightInverse_surjInv _ _
  let x (i j : PEqualNP.Outside.L_pcx_683.Q U) := PEqualNP.Outside.L_pcx_683.splice (rep i).val (rep j).val
  have diag (i) : x i i = (rep i).val := by funext t; cases t <;> rfl
  have off (i j) (ne : i ≠ j) : x i j ∉ U := by
    intro mem
    exact ne ((hr i).symm.trans ((PEqualNP.Outside.L_pcx_683.class_eq_of_splice (rep i) (rep j) mem).trans (hr j)))
  have get := PEqualNP.Outside.L_pcx_683.counts
    (fun i z => localCount l a G (fun t => (rep i).val (.inl t)) z)
    (fun z j => localCount r b H (fun t => (rep j).val (.inr t)) z)
    D positive (fun i j => F (x i j)) (by
      intro i j
      dsimp only [F, x, PEqualNP.Outside.L_pcx_683.splice, Sum.elim_inl, Sum.elim_inr]
      apply Finset.sum_congr
      · ext z; simp
      · intro z _; rfl) (by
      intro i
      have ht : target (x i i) = 2*D := if_pos ((diag i).symm ▸ (rep i).property)
      have hh := approx (x i i); rw [ht] at hh; omega) (by
      intro i j ne; have ht : target (x i j) = D := if_neg (off i j ne)
      have hh := approx (x i j); rw [ht] at hh; omega)
  have nq : N = Fintype.card (PEqualNP.Outside.L_pcx_683.Q U) := (PEqualNP.Outside.L_pcx_683.computedSize U).trans Nat.card_eq_fintype_card
  have hz : Fintype.card (Fin h → ZMod 3) = 3 ^ h := by simp
  rw [nq]; simpa only [hz] using get
