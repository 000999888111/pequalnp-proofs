import PEqualNP.Defs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_pcx_585.Exposure

noncomputable section
open Finset

abbrev ratio : ℝ := Real.sqrt 2 / 2
abbrev average : ℝ := (2 + Real.sqrt 2) / 4

private theorem sqrt_box : (1 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 2 := by
  have hp := Real.sqrt_nonneg (2 : ℝ)
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  constructor <;> nlinarith

private theorem b_avg : average = (1 + ratio) / 2 := by ring

private theorem nonneg_b : 0 ≤ average := by dsimp [average]; positivity
private theorem nonneg_l : 0 ≤ ratio := by dsimp [ratio]; positivity
private theorem nonneg_gap : 0 ≤ 1 - ratio := by dsimp [ratio]; linarith [sqrt_box.2]

private def good {α : Type} (A B : Finset α) (i j : α) : Prop :=
  (i ∈ A ∧ j ∈ B) ∨ (i ∈ B ∧ j ∈ A)

private def factor {α : Type} (A B : Finset α) (i j : α) : ℝ :=
  open Classical in
  if good A B i j then ratio else 1

private theorem factor_nonneg {α : Type} (A B : Finset α) (i j : α) :
    0 ≤ factor A B i j := by
  unfold factor
  split <;> positivity

private theorem sum_row {α : Type} [Fintype α] [DecidableEq α]
    (A B : Finset α) (disjoint : Disjoint A B) (i : α) :
    (∑ j ∈ univ.erase i, factor A B i j) =
      (Fintype.card α - 1 : Nat) - (1 - ratio) *
        ((if i ∈ A then B.card else 0) + (if i ∈ B then A.card else 0) : Nat) := by
  classical
  have shape : (univ.erase i).filter (good A B i) = if i ∈ A then B else if i ∈ B then A else ∅ := by
    ext j
    have dj := Finset.disjoint_left.mp disjoint
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B
    · exact (dj ha hb).elim
    · simp [good, ha, hb]
      exact fun hj eq => hb (eq ▸ hj)
    · simp [good, ha, hb]
      exact fun hj eq => ha (eq ▸ hj)
    · simp [good, ha, hb]
  have weighted : ∀ j : α, factor A B i j = (1 : ℝ) -
      (if good A B i j then 1 - ratio else 0) := by
    intro j
    unfold factor
    split <;> ring
  simp_rw [weighted, Finset.sum_sub_distrib]
  rw [← Finset.sum_filter, shape]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B
  · exact (Finset.disjoint_left.mp disjoint ha hb).elim
  · simp [ha, hb, nsmul_eq_mul, mul_comm] <;> ring
  · simp [ha, hb, nsmul_eq_mul, mul_comm] <;> ring
  · simp [ha, hb]

private theorem weighted_distinct_pairs {α : Type} [Fintype α] [DecidableEq α]
    (A B : Finset α) (hd : Disjoint A B) (r : Nat) (hr : Fintype.card α = r) (hr2 : 2 ≤ r) :
    (r : ℝ) * ((r : ℝ)-1) * (average * (((r : ℝ)-1) / r)) ≤
      ∑ i : α, ∑ j ∈ univ.erase i, factor A B i j := by
  classical
  have hcard : A.card + B.card ≤ r := by
    rw [← Finset.card_union_of_disjoint hd, ← hr]
    exact Finset.card_le_univ _
  have sum_if (T : Finset α) (a : Nat) :
      (∑ i : α, ((if i ∈ T then a else 0 : Nat) : ℝ)) = (T.card : ℝ) * a := by
    push_cast
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  simp_rw [sum_row A B hd, Nat.cast_add, hr, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_if, sum_if]
  have hcast : ((r - 1 : Nat) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one]
  simp only [Finset.sum_const, Finset.card_univ, hr, nsmul_eq_mul, hcast]
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hsum : (A.card : ℝ) + (B.card : ℝ) ≤ r := by exact_mod_cast hcard
  have hsq : 4 * (A.card : ℝ) * (B.card : ℝ) ≤ (r : ℝ)^2 := by
    calc 4 * (A.card : ℝ) * (B.card : ℝ) ≤ ((A.card : ℝ) + (B.card : ℝ))^2 := by
          nlinarith [sq_nonneg ((A.card : ℝ) - (B.card : ℝ))]
      _ ≤ (r : ℝ)^2 := by gcongr
  have hcut := mul_le_mul_of_nonneg_left hsq nonneg_gap
  have hr2' : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hδ : (1 - ratio) ≤ average := by
    have hl : (1 : ℝ) / 2 ≤ ratio := by dsimp [ratio]; linarith [sqrt_box.1]
    linarith [b_avg]
  have hδr : (1 - ratio) * ((r : ℝ) / 2) ≤ average * ((r : ℝ) - 1) :=
    mul_le_mul hδ (by linarith) (by positivity) nonneg_b
  calc
    _ = average * ((r : ℝ) - 1)^2 := by field_simp
    _ ≤ average * (r : ℝ) * ((r : ℝ) - 1) - (1 - ratio) * ((r : ℝ) / 2) := by
      rw [mul_assoc]
      nlinarith only [hδr, mul_sub (r : ℝ) 1 1]
    _ = (r : ℝ) * ((r : ℝ) - 1) - (1 - ratio) * ((r : ℝ)^2 / 2) := by rw [b_avg]; ring
    _ ≤ _ := by nlinarith only [hcut]


private def unpick {n : ℕ} (i : Fin (n+1)) : Fin n ↪ Fin (n+1) :=
  (Fin.succEmb n).trans (Equiv.swap 0 i).toEmbedding

private theorem unpick_image {n : ℕ} (i : Fin (n+1)) :
    univ.map (unpick i) = univ.erase i := by
  classical
  ext j
  rw [Finset.mem_map, Finset.mem_erase]
  simp only [Finset.mem_univ, true_and, and_true]
  constructor
  · rintro ⟨k, rfl⟩
    change Equiv.swap 0 i k.succ ≠ i
    intro h
    exact Fin.succ_ne_zero k ((Equiv.swap 0 i).injective (by simpa using h))
  · intro hj
    have hk : Equiv.swap 0 i j ≠ 0 := by
      intro h
      exact hj ((Equiv.swap 0 i).injective (by simpa using h))
    obtain ⟨k, hk'⟩ := Fin.exists_succ_eq_of_ne_zero hk
    exact ⟨k, by change Equiv.swap 0 i k.succ = j; simp [hk']⟩

private def r0 {n : ℕ} (t : Fin (n / 2)) : Fin n := ⟨2*t.val, by omega⟩
private def r1 {n : ℕ} (t : Fin (n / 2)) : Fin n := ⟨2*t.val+1, by omega⟩
private abbrev PairFamily (n : ℕ) := Fin (n/2) → Finset (Fin n)

private def weight {n : ℕ} (A B : PairFamily n) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ t : Fin (n/2), factor (A t) (B t) (σ (r0 t)) (σ (r1 t))

private def remap {n : ℕ} (e : Fin n ↪ Fin (n+2)) (A : PairFamily (n+2)) : PairFamily n :=
  fun t => univ.filter (fun i => e i ∈ A ⟨t.val+1, by omega⟩)

private theorem weight_split {n : ℕ} (A B : PairFamily (n+2)) (i : Fin (n+2))
    (j : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    let τ : Equiv.Perm (Fin (n+2)) := Equiv.Perm.decomposeFin.symm
      (i, Equiv.Perm.decomposeFin.symm (j, σ))
    weight A B τ = factor (A ⟨0, by omega⟩) (B ⟨0, by omega⟩) i (unpick i j) *
      weight (remap ((unpick j).trans (unpick i)) A) (remap ((unpick j).trans (unpick i)) B) σ := by
  classical
  dsimp only
  let t0 : Fin ((n+2)/2) := ⟨0, by omega⟩
  have hQ : (n+2)/2 = n/2 + 1 := by omega
  let e := finCongr hQ
  unfold weight
  rw [← e.symm.prod_comp, Fin.prod_univ_succ]
  have et0 : e.symm 0 = t0 := rfl
  have a0 : r0 t0 = (0 : Fin (n+2)) := rfl
  have a1 : r1 t0 = (1 : Fin (n+2)) := rfl
  simp only [et0, a0, a1, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_one]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  have ht : e.symm t.succ = ⟨t.val + 1, by omega⟩ := rfl
  have h0 : r0 (e.symm t.succ) = (r0 t).succ.succ := by ext; simp [ht, r0]; omega
  have h1 : r1 (e.symm t.succ) = (r1 t).succ.succ := by ext; simp [ht, r1]; omega
  rw [ht] at h0 h1
  simp only [ht, h0, h1, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp [factor, good, remap, unpick]
  split_ifs with h <;> simp [h]

private theorem exposure : ∀ n (A B : PairFamily n), (∀ t, Disjoint (A t) (B t)) →
    (n.factorial : ℝ) * average ^ (n/2) / ((n/2 : Nat) + 1 : ℝ) ≤ ∑ σ, weight A B σ := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => intro A B _; norm_num [weight]
  | one => intro A B _; norm_num [weight]
  | more n ih _ =>
      intro A B hAB
      classical
      let P := Equiv.Perm (Fin n)
      let m := n/2
      let t0 : Fin ((n+2)/2) := ⟨0, by omega⟩
      let C : ℝ := (n.factorial : ℝ) * average ^ m / ((m : ℝ) + 1)
      let R : ℝ := n+2
      have hC : 0 ≤ C := by dsimp [C]; positivity
      let e := (Equiv.Perm.decomposeFin (n := n+1)).trans
        (Equiv.prodCongr (Equiv.refl (Fin (n+2))) (Equiv.Perm.decomposeFin (n := n)))
      rw [← e.symm.sum_comp]
      simp only [Fintype.sum_prod_type]
      have expanded : ∀ i : Fin (n+2), ∀ j : Fin (n+1),
          C * factor (A t0) (B t0) i (unpick i j) ≤ ∑ σ : P, weight A B (e.symm (i,j,σ)) := by
        intro i j
        let emb := (unpick j).trans (unpick i)
        have hd (t : Fin (n/2)) : Disjoint (remap emb A t) (remap emb B t) := by
          rw [Finset.disjoint_left]
          intro x ha hb
          exact Finset.disjoint_left.mp (hAB ⟨t.val+1,by omega⟩)
            (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        have hw (σ : P) := weight_split A B i j σ
        simp_rw [show ∀ σ : P, weight A B (e.symm (i,j,σ)) = _ from hw]
        rw [← Finset.mul_sum, mul_comm C]
        exact mul_le_mul_of_nonneg_left (ih _ _ hd) (factor_nonneg _ _ _ _)
      calc
        _ ≤ C * (R * (R-1) * (average * ((R-1)/R))) := by
          have hp : 0 ≤ average ^ m := pow_nonneg nonneg_b _
          have hr : 0 < R := by dsimp [R]; positivity
          have ht : (m : ℝ) + 2 ≤ R := by dsimp [m, R]; exact_mod_cast Nat.add_le_add_right (Nat.div_le_self n 2) 2
          have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
          have hratio : (R-1)/R / ((m : ℝ)+1) ≥ 1 / ((m : ℝ)+2) := by
            apply (le_div_iff₀ hm).2
            apply (le_div_iff₀ hr).2
            have hh : (((m : ℝ) + 1)*R)/((m : ℝ)+2) ≤ R-1 :=
              (div_le_iff₀ hm2).2 (by nlinarith only [ht])
            convert hh using 1 <;> ring
          have hq : (n+2)/2 = m+1 := by dsimp [m]; omega
          rw [hq, pow_succ, Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          dsimp only [C]
          have hfac : 0 ≤ ((n.factorial : ℝ) * average ^ m) * average * (R * (R-1)) := by
            have : 0 ≤ R - 1 := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
            positivity
          have hh := mul_le_mul_of_nonneg_left hratio hfac
          convert hh using 1 <;> dsimp [R] <;> ring
        _ ≤ C * (∑ i : Fin (n+2), ∑ j ∈ univ.erase i, factor (A t0) (B t0) i j) := by
          apply mul_le_mul_of_nonneg_left _ hC
          simpa [R] using weighted_distinct_pairs (A t0) (B t0) (hAB t0) (n+2) (Fintype.card_fin _) (by omega)
        _ = ∑ i : Fin (n+2), ∑ j : Fin (n+1), C * factor (A t0) (B t0) i (unpick i j) := by
          simp only [Finset.mul_sum, ← unpick_image, Finset.sum_map, Function.Embedding.coeFn_mk]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => expanded i j))

private theorem weight_nonneg {n : ℕ} (A B : PairFamily n) (σ : Equiv.Perm (Fin n)) :
    0 ≤ weight A B σ := Finset.prod_nonneg (fun t _ => factor_nonneg _ _ _ _)

private def compatible {n : ℕ} (A B : PairFamily n) (σ : Equiv.Perm (Fin n)) : Finset (Fin (n/2)) :=
  open Classical in
  univ.filter (fun t => good (A t) (B t) (σ (r0 t)) (σ (r1 t)))

private theorem weight_compatible {n : ℕ} (A B : PairFamily n) (σ : Equiv.Perm (Fin n)) :
    weight A B σ = ratio ^ (compatible A B σ).card := by
  classical
  unfold weight factor
  rw [← Finset.prod_filter]
  change (∏ _t ∈ compatible A B σ, ratio) = _
  exact Finset.prod_const ratio

private theorem parity_discount (g : ℕ) : (2 : ℝ)^((g+1)/2) * ratio^g ≤ 2 := by
  have hratio : ratio^2 = (1:ℝ)/2 := by
    dsimp [ratio]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hg : g = 2*(g/2) + g % 2 := by omega
  have hm : g % 2 = 0 ∨ g % 2 = 1 := by omega
  have hpow : ratio^g = ((1:ℝ)/2)^(g/2) * ratio^(g % 2) := by
    conv_lhs => rw [hg, pow_add, pow_mul, hratio]
  rw [hpow]
  have cancel : (2:ℝ)^(g/2) * ((1:ℝ)/2)^(g/2) = 1 := by rw [← mul_pow]; norm_num
  rcases hm with he | ho
  · have hn : (g+1)/2 = g/2 := by omega
    rw [he, pow_zero, mul_one, hn, cancel]
    norm_num
  · have hn : (g+1)/2 = g/2 + 1 := by omega
    rw [ho, pow_one, hn, pow_succ]
    calc
      _ = 2 * ((2:ℝ)^(g/2) * ((1:ℝ)/2)^(g/2)) * ratio := by ring
      _ ≤ 2 := by rw [cancel]; linarith [nonneg_gap]

open Classical in
private theorem quota_invoice {n d b : ℕ} {ι : Type} [DecidableEq ι]
    (A B : PairFamily n) (hAB : ∀ t, Disjoint (A t) (B t)) (Z : Finset ι)
    (hZ : Z.card ≤ 2^d) (sees : ι → Equiv.Perm (Fin n) → Prop)
    (quota : ∀ σ, b ≤ (Z.filter (fun z => sees z σ)).card)
    (small : ∀ z ∈ Z, let F := univ.filter (sees z)
      ∃ g : ℕ, F.card ≤ 2^((g+1)/2) ∧ ∀ σ ∈ F, (compatible A B σ).card = g) :
    (b : ℝ) * ((n.factorial : ℝ) * average ^ (n/2)) ≤
      2 * ((n/2 : Nat) + 1 : ℝ) * (2 : ℝ)^d := by
  classical
  let P := Equiv.Perm (Fin n)
  have quota' (σ : P) : (b : ℝ) * weight A B σ ≤ (Z.filter (fun z => sees z σ)).card • weight A B σ := by
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast quota σ) (weight_nonneg _ _ _)
  have by_pattern (z : ι) (hz : z ∈ Z) : (∑ σ : P, if sees z σ then weight A B σ else 0) ≤ 2 := by
    rw [← Finset.sum_filter]
    obtain ⟨g,hg,hgood⟩ := small z hz
    have h₁ : (∑ σ ∈ univ.filter (sees z), weight A B σ) =
        ((univ.filter (sees z)).card : ℝ) * ratio^g := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl (fun σ hσ => by rw [weight_compatible, hgood σ hσ])
    rw [h₁]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (pow_nonneg nonneg_l _)).trans (parity_discount _)
  have charge : (b : ℝ) * ((n.factorial : ℝ) * average ^ (n/2) / ((n/2 : Nat) + 1 : ℝ)) ≤
      2 * (2 : ℝ)^d := by
    calc
      _ ≤ (b : ℝ) * (∑ σ : P, weight A B σ) := mul_le_mul_of_nonneg_left (exposure n A B hAB) (by positivity)
      _ ≤ ∑ σ : P, (Z.filter (fun z => sees z σ)).card • weight A B σ := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun σ _ => quota' σ)
      _ = ∑ z ∈ Z, ∑ σ : P, if sees z σ then weight A B σ else 0 := by
        simp_rw [← Finset.sum_const, Finset.sum_filter]
        exact Finset.sum_comm
      _ ≤ ∑ _z ∈ Z, (2 : ℝ) := Finset.sum_le_sum by_pattern
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hZ) (by norm_num)
  have hn : (0 : ℝ) < ((n/2 : Nat) + 1 : ℝ) := by positivity
  have equiv : (b : ℝ) * ((n.factorial : ℝ) * average ^ (n/2) / ((n/2 : Nat) + 1 : ℝ)) =
      ((b : ℝ) * ((n.factorial : ℝ) * average ^ (n/2))) / ((n/2 : Nat) + 1 : ℝ) := by ring
  rw [equiv] at charge
  calc
    _ ≤ (2 * (2 : ℝ)^d) * ((n/2 : Nat) + 1 : ℝ) := (div_le_iff₀ hn).mp charge
    _ = _ := by ring

end
end PEqualNP.Outside.L_pcx_585.Exposure


namespace PEqualNP.Outside.L_pcx_585.PairSwitches
noncomputable section
open Finset
open Equiv

abbrev Rows (n : ℕ) := Fin (n/2)
private def index {n : ℕ} (t : Rows n) (b : Bool) : Fin n := ⟨2*t.val+b.toNat, by cases b <;> simp <;> omega⟩
private def tail {n : ℕ} (i : Fin (n - 2*(n/2))) : Fin n := ⟨2*(n/2) + i.val, by omega⟩

private theorem index_inj {n : ℕ} {t s : Rows n} {a b : Bool} :
    index t a = index s b ↔ t = s ∧ a = b := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    change 2*t.val+a.toNat = 2*s.val+b.toNat at hv
    have ht : t = s := Fin.ext (by cases a <;> cases b <;> simp at hv <;> omega)
    have hb : a = b := by cases a <;> cases b <;> simp at hv ⊢ <;> omega
    exact ⟨ht,hb⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem separate {n : ℕ} (t : Rows n) (a : Bool) (i : Fin (n - 2*(n/2))) :
    index t a ≠ tail i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [index,tail] at hv
  cases a <;> simp at hv <;> omega

private def fromPair (n : ℕ) : (Rows n × Bool) ⊕ Fin (n - 2*(n/2)) ≃ Fin n := by
  classical
  let f : (Rows n × Bool) ⊕ Fin (n - 2*(n/2)) → Fin n :=
    Sum.elim (fun x => index x.1 x.2) tail
  have finj : Function.Injective f := by
    rintro (a | a) (b | b) h
    · obtain ⟨h1,h2⟩ := index_inj.mp h
      rw [Prod.ext h1 h2]
    · exact (separate a.1 a.2 b h).elim
    · exact (separate b.1 b.2 a h.symm).elim
    · congr 1
      apply Fin.ext
      have hv := congrArg Fin.val h
      dsimp [f, tail] at hv
      omega
  have fsurj : Function.Surjective f := by
    intro i
    by_cases hi : i.val < 2*(n/2)
    · let t : Rows n := ⟨i.val/2, by omega⟩
      let b := decide (i.val % 2 = 1)
      refine ⟨Sum.inl ⟨t,b⟩,Fin.ext ?_⟩
      change 2*(i.val/2) + b.toNat = i.val
      dsimp [b]
      by_cases ho : i.val % 2 = 1 <;> simp [ho] <;> omega
    · refine ⟨Sum.inr ⟨i.val-2*(n/2),by omega⟩,Fin.ext ?_⟩
      change 2*(n/2) + (i.val-2*(n/2)) = i.val
      omega
  exact Equiv.ofBijective f ⟨finj,fsurj⟩

private def swapBit (b : Bool) : Equiv.Perm Bool := if b then Equiv.swap false true else 1

private theorem swapBit_apply (b a : Bool) : swapBit b a = (a ^^ b) := by
  cases b <;> cases a <;> decide

private def turn {n : ℕ} (X : Finset (Rows n)) : Equiv.Perm (Fin n) :=
  (fromPair n).permCongr (Equiv.sumCongr (Equiv.prodCongrRight (fun t => swapBit (decide (t ∈ X)))) (1 : Equiv.Perm (Fin (n - 2*(n/2)))))

private theorem turn_index {n : ℕ} (X : Finset (Rows n)) (t : Rows n) (b : Bool) :
    turn X (index t b) = index t (b ^^ decide (t ∈ X)) := by
  have heq : (fromPair n).symm (index t b) = Sum.inl (t,b) :=
    (fromPair n).symm_apply_eq.mpr rfl
  show fromPair n (Equiv.sumCongr _ _ ((fromPair n).symm (index t b))) = _
  rw [heq]
  change index t (swapBit (decide (t ∈ X)) b) = _
  rw [swapBit_apply]

private theorem turn_tail {n : ℕ} (X : Finset (Rows n)) (i : Fin (n - 2*(n/2))) :
    turn X (tail i) = tail i := by
  have heq : (fromPair n).symm (tail i) = Sum.inr i := (fromPair n).symm_apply_eq.mpr rfl
  show fromPair n (Equiv.sumCongr _ _ ((fromPair n).symm (tail i))) = _
  rw [heq]
  rfl

private theorem turn_sign {n : ℕ} (X : Finset (Rows n)) : (turn X).sign = (-1)^X.card := by
  classical
  unfold turn
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_prodCongrRight]
  simp only [map_one, mul_one, swapBit, decide_eq_true_eq]
  have h (t : Rows n) : (Equiv.Perm.sign (if t ∈ X then Equiv.swap false true else 1)) =
      (if t ∈ X then (-1 : ℤˣ) else 1) := by
    split_ifs <;> simp
  simp_rw [h]
  rw [← Finset.prod_filter]
  simp

private def images {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : Rows n) : Finset (Fin n) :=
  {σ (index t false), σ (index t true)}

private theorem same_image_turn {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : Finset (Rows n)) (t : Rows n) :
    images (σ * turn X) t = images σ t := by
  simp only [images, Equiv.Perm.mul_apply, turn_index]
  by_cases h : t ∈ X <;> simp [h, Finset.pair_comm]

private theorem same_image_normal {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (h : ∀ t, images σ t = images τ t) : ∃ X, τ = σ * turn X := by
  classical
  let X : Finset (Rows n) := univ.filter (fun t => τ (index t false) ≠ σ (index t false))
  refine ⟨X, ?_⟩
  have paired (t : Rows n) (b : Bool) : τ (index t b) = (σ * turn X) (index t b) := by
    have H (b : Bool) : τ (index t b) = σ (index t false) ∨ τ (index t b) = σ (index t true) := by
      have hm : τ (index t b) ∈ images τ t := by cases b <;> simp [images]
      rw [← h t] at hm
      simpa [images] using hm
    have hs : τ (index t false) ≠ τ (index t true) := fun eq => by
      have := (index_inj.mp (τ.injective eq)).2
      simpa using this
    by_cases ht : τ (index t false) = σ (index t false)
    · have ht' := (H true).resolve_left (fun he => hs (ht.trans he.symm))
      cases b <;> simp [Equiv.Perm.mul_apply, turn_index, X, ht, ht']
    · have ht' := (H false).resolve_left ht
      have ht'' := (H true).resolve_right (fun he => hs (ht'.trans he.symm))
      have hm : t ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
      cases b <;> simp [Equiv.Perm.mul_apply, turn_index, hm, ht', ht'']
  have rest (i : Fin (n - 2*(n/2))) : τ (tail i) = (σ * turn X) (tail i) := by
    simp only [Equiv.Perm.mul_apply, turn_tail]
    have hsize : n - 2*(n/2) ≤ 1 := by omega
    let k := σ.symm (τ (tail i))
    have hk : σ k = τ (tail i) := by simp [k]
    obtain ⟨u,hu⟩ := (fromPair n).surjective k
    obtain ⟨t,b⟩ | j := u
    · change index t b = k at hu
      have hmem : τ (tail i) ∈ images τ t := by
        rw [← hk, ← hu, ← h t]
        cases b <;> simp [images]
      rcases (Finset.mem_insert.mp hmem) with h0 | h1
      · exact (separate t false i (τ.injective h0.symm)).elim
      · exact (separate t true i (τ.injective (Finset.mem_singleton.mp h1).symm)).elim
    · change tail j = k at hu
      have : j = i := Fin.ext (by have hj := j.isLt; have hi := i.isLt; omega)
      simpa [← hu, this] using hk.symm
  apply Equiv.ext
  intro i
  obtain ⟨u,rfl⟩ := (fromPair n).surjective i
  obtain ⟨t,b⟩ | j := u
  · exact paired t b
  · exact rest j

end
end PEqualNP.Outside.L_pcx_585.PairSwitches

namespace PEqualNP.Outside.L_pcx_585.Average
noncomputable section
open Finset Equiv
open PEqualNP.Outside.L_pcx_585.Exposure
open PEqualNP.Outside.L_pcx_585.PairSwitches

private def colorA {n : ℕ} (c : Fin n → Bool) : PairFamily n :=
  fun _ => Finset.univ.filter (fun i => c i = true)

private def colorB {n : ℕ} (c : Fin n → Bool) : PairFamily n :=
  fun _ => Finset.univ.filter (fun i => c i = false)

private def colorTerm (b : Bool → Bool) : ℝ := if b false = b true then 1 else ratio

private theorem colorTerm_sum : (∑ b : Bool → Bool, colorTerm b) = 4 * average := by
  classical
  let e : (Bool → Bool) ≃ Bool × Bool :=
    { toFun := fun f => (f false, f true)
      invFun := fun x b => if b then x.2 else x.1
      left_inv := fun f => by funext b; cases b <;> rfl
      right_inv := fun x => by cases x; rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [e, colorTerm, Fintype.sum_bool]
  rw [b_avg]; ring

private theorem column_average {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∑ c : Fin n → Bool, weight (colorA c) (colorB c) σ) = (2 : ℝ)^n * average^(n/2) := by
  classical
  let U := Fin (n-2*(n/2))
  let Q := Fin (n/2)
  let e : ((Q → Bool → Bool) × (U → Bool)) ≃ (Fin n → Bool) :=
    (Equiv.prodCongr (Equiv.curry Q Bool Bool).symm (Equiv.refl _)).trans
      ((Equiv.sumArrowEquivProdArrow (Q × Bool) U Bool).symm.trans
        (Equiv.arrowCongr ((fromPair n).trans σ) (Equiv.refl Bool)))
  have on (z : (Q → Bool → Bool) × (U → Bool)) (t : Q) (b : Bool) :
      e z (σ (index t b)) = z.1 t b := by
    have hu : (fromPair n).symm (index t b) = Sum.inl (t,b) :=
      (fromPair n).symm_apply_eq.mpr rfl
    show Sum.elim (Function.uncurry z.1) z.2 ((fromPair n).symm (σ.symm (σ (index t b)))) = _
    rw [Equiv.symm_apply_apply, hu]
    rfl
  have fact (z : (Q → Bool → Bool) × (U → Bool)) (t : Q) :
      factor (colorA (e z) t) (colorB (e z) t) (σ (r0 t)) (σ (r1 t)) = colorTerm (z.1 t) := by
    have h0 : r0 t = index t false := rfl
    have h1 : r1 t = index t true := rfl
    simp only [factor, good, colorA, colorB, mem_filter, mem_univ, true_and, h0, h1, on, colorTerm]
    cases h0' : z.1 t false <;> cases h1' : z.1 t true <;> simp [h0', h1']
  rw [← e.sum_comp]
  simp only [weight, fact, Fintype.sum_prod_type, Finset.sum_const, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Finset.card_univ, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum, ← Fintype.prod_sum]
  simp only [colorTerm_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hN : n = (n-2*(n/2)) + 2*(n/2) := by omega
  have hp : (2:ℝ)^n = (2:ℝ)^(n-2*(n/2)) * (4:ℝ)^(n/2) := by
    conv_lhs => rw [hN, pow_add, pow_mul]
    norm_num
  dsimp [U, Q]
  rw [hp, mul_pow, mul_assoc]
  simp only [Fintype.card_fin]


private theorem good_palette (n : ℕ) : ∃ c : Fin n → Bool,
    (∑ σ : Equiv.Perm (Fin n), weight (colorA c) (colorB c) σ) ≤ (n.factorial : ℝ) * average^(n/2) := by
  classical
  by_contra! h
  have hsum := Finset.sum_lt_sum_of_nonempty
    (show (Finset.univ : Finset (Fin n → Bool)).Nonempty from Finset.univ_nonempty)
    (fun c _ => h c)
  rw [Finset.sum_comm] at hsum
  simp only [column_average, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
  apply (lt_irrefl ((2:ℝ)^n * ((n.factorial : ℝ) * average^(n/2))))
  convert hsum using 1 <;> ring

end
end PEqualNP.Outside.L_pcx_585.Average


namespace PEqualNP.Outside.L_pcx_585.Parity
namespace ParityLattice

def Closed {α : Type} [DecidableEq α] (F : Finset (Finset α)) :=
  F.Nonempty ∧ ∀ X ∈ F, ∀ Y ∈ F, X ∩ Y ∈ F ∧ X ∪ Y ∈ F

lemma intersections {α : Type} [DecidableEq α] {F : Finset (Finset α)} (cl : Closed F)
    {H : Finset (Finset α)} (hn : H.Nonempty) (sub : H ⊆ F) :
    ∃ U ∈ F, ∀ i, i ∈ U ↔ ∀ V ∈ H, i ∈ V := by
  classical
  induction H using Finset.induction_on with
  | empty => simp at hn
  | @insert a H na ih =>
    have af := sub (Finset.mem_insert_self a H)
    by_cases he : H.Nonempty
    · obtain ⟨B,bf,rep⟩ := ih he (fun x hx => sub (Finset.mem_insert_of_mem hx))
      refine ⟨a ∩ B,(cl.2 a af B bf).1,?_⟩
      intro i
      simp only [Finset.mem_inter,rep,Finset.forall_mem_insert]
    · have h := Finset.not_nonempty_iff_eq_empty.mp he
      subst H
      exact ⟨a,af,by simp⟩

lemma unions {α : Type} [DecidableEq α] {F : Finset (Finset α)} (cl : Closed F)
    {H : Finset (Finset α)} (hn : H.Nonempty) (sub : H ⊆ F) :
    ∃ U ∈ F, ∀ i, i ∈ U ↔ ∃ V ∈ H, i ∈ V := by
  classical
  induction H using Finset.induction_on with
  | empty => simp at hn
  | @insert a H na ih =>
    have af := sub (Finset.mem_insert_self a H)
    by_cases he : H.Nonempty
    · obtain ⟨B,bf,rep⟩ := ih he (fun x hx => sub (Finset.mem_insert_of_mem hx))
      refine ⟨a ∪ B,(cl.2 a af B bf).2,?_⟩
      intro i
      simp only [Finset.mem_union,rep,Finset.exists_mem_insert]
    · have h := Finset.not_nonempty_iff_eq_empty.mp he
      subst H
      exact ⟨a,af,by simp⟩


theorem profile_pair {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    (closed : Closed F) (c : Nat) (parity : ∀ X ∈ F, X.card % 2 = c)
    {i : α} (hin : ∃ X ∈ F, i ∈ X) (hout : ∃ X ∈ F, i ∉ X) :
    ∃ j : α, j ≠ i ∧ ∀ X ∈ F, i ∈ X ↔ j ∈ X := by
  classical
  let P := F.filter (i ∈ ·)
  let Q := F.filter (i ∉ ·)
  obtain ⟨X, hX, hi⟩ := hin
  obtain ⟨Y, hY, hni⟩ := hout
  have p : P.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨hX, hi⟩⟩
  have q : Q.Nonempty := ⟨Y, Finset.mem_filter.mpr ⟨hY, hni⟩⟩
  obtain ⟨A, hA, mA⟩ := intersections closed p (Finset.filter_subset _ _)
  obtain ⟨B, hB, mB⟩ := unions closed q (Finset.filter_subset _ _)
  have ia : i ∈ A := (mA i).2 (fun _ h => (Finset.mem_filter.mp h).2)
  have ib : i ∉ B := by
    rintro h
    obtain ⟨Z, hZ, h⟩ := (mB i).1 h
    exact (Finset.mem_filter.mp hZ).2 h
  have ix : i ∈ A \ B := Finset.mem_sdiff.mpr ⟨ia, ib⟩
  have card := Finset.card_sdiff_add_card_inter A B
  have pA := parity A hA
  have pAB := parity _ (closed.2 A hA B hB).1
  have hbig : 1 < (A \ B).card := by
    have hp := Finset.card_pos.mpr ⟨i, ix⟩
    omega
  obtain ⟨j, hj, hne⟩ := Finset.exists_mem_ne hbig i
  have pair := Finset.mem_sdiff.mp hj
  refine ⟨j, hne, ?_⟩
  intro Z hZ
  constructor
  · intro h
    exact (mA j).1 pair.1 Z (Finset.mem_filter.mpr ⟨hZ, h⟩)
  · intro hjZ
    by_contra hiZ
    exact pair.2 ((mB j).2 ⟨Z, Finset.mem_filter.mpr ⟨hZ, hiZ⟩, hjZ⟩)

end ParityLattice


namespace ParityLattice

variable {α : Type} [DecidableEq α]

def layer (F : Finset (Finset α)) (w : Nat) := F.filter (fun X => X.card = w)

def Lattice (F : Finset (Finset α)) :=
  ∀ X ∈ F, ∀ Y ∈ F, X ∩ Y ∈ F ∧ X ∪ Y ∈ F

theorem pairs_cover (q : Nat) (A : Finset α) (F : Finset (Finset α))
    (hA : A.card = 2*q) (cl : Lattice F)
    (hF : ∀ X ∈ F, X ⊆ A ∧ X.card % 2 = 0) :
    ∃ P : Finset (Finset α), P.card = q ∧
      (∀ e ∈ P, e ⊆ A ∧ e.card = 2) ∧
      (∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disjoint e f) ∧
      (∀ x ∈ A, ∃ e ∈ P, x ∈ e) ∧
      ∀ X ∈ F, ∀ e ∈ P, e ⊆ X ∨ Disjoint e X := by
  classical
  induction q generalizing A F with
  | zero =>
    have h : A = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨∅,by simp,by simp,by simp,by simp [h],by simp⟩
  | succ q ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    let G := insert A (insert ∅ F)
    have memG (X : Finset α) : X ∈ G ↔ X = A ∨ X = ∅ ∨ X ∈ F := by simp [G]
    have gsub {X : Finset α} (xG : X ∈ G) : X ⊆ A := by
      rcases (memG _).mp xG with rfl|rfl|h
      · exact Finset.Subset.rfl
      · exact Finset.empty_subset _
      · exact (hF _ h).1
    have gpar : ∀ X ∈ G, X.card % 2 = 0 := by
      intro X hx
      rcases (memG _).mp hx with rfl|rfl|h
      · omega
      · simp
      · exact (hF _ h).2
    have cG : Closed G := by
      refine ⟨⟨A,(memG _).2 (Or.inl rfl)⟩,?_⟩
      intro X hx Y hy
      have xs := gsub hx
      have ys := gsub hy
      rcases (memG _).mp hx with rfl|rfl|xF
      · simpa [Finset.inter_eq_right.mpr ys,Finset.union_eq_left.mpr ys] using
          And.intro hy ((memG _).2 (Or.inl rfl))
      · simpa using And.intro ((memG ∅).2 (Or.inr (Or.inl rfl))) hy
      rcases (memG _).mp hy with rfl|rfl|yF
      · simpa [Finset.inter_eq_left.mpr xs,Finset.union_eq_right.mpr xs] using
          And.intro hx ((memG _).2 (Or.inl rfl))
      · simpa using And.intro ((memG ∅).2 (Or.inr (Or.inl rfl))) hx
      exact ⟨(memG _).2 (Or.inr (Or.inr (cl _ xF _ yF).1)),
        (memG _).2 (Or.inr (Or.inr (cl _ xF _ yF).2))⟩
    obtain ⟨t, ht, hp⟩ := profile_pair cG 0 gpar
      ⟨A,(memG _).2 (Or.inl rfl),hi⟩ ⟨∅,(memG _).2 (Or.inr (Or.inl rfl)),by simp⟩
    let b : Finset α := {i,t}
    have bc : b.card = 2 := by simp [b,Ne.symm ht]
    have bi : i ∈ b := by simp [b]
    have bs : b ⊆ A := by
      exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr
        ((hp A ((memG _).2 (Or.inl rfl))).mp hi))
    have respect (X : Finset α) (hx : X ∈ F) : b ⊆ X ∨ Disjoint b X := by
      have e := hp X ((memG _).2 (Or.inr (Or.inr hx)))
      by_cases h : i ∈ X
      · exact Or.inl (Finset.insert_subset h (Finset.singleton_subset_iff.mpr (e.mp h)))
      · right; exact Finset.disjoint_left.mpr (by
          intro x hx1 hx2
          rcases (Finset.mem_insert.mp hx1) with rfl|h2
          · exact h hx2
          · exact h (e.mpr ((Finset.mem_singleton.mp h2) ▸ hx2)))
    let A' := A \ b
    let F' := F.image (fun X => X \ b)
    have ac : A'.card = 2*q := by
      have z := Finset.card_sdiff_add_card_eq_card bs
      dsimp [A']; omega
    have cf : Lattice F' := by
      intro X hx Y hy
      obtain ⟨X,xF,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨Y,yF,rfl⟩ := Finset.mem_image.mp hy
      constructor
      · refine Finset.mem_image.mpr ⟨X∩Y,(cl _ xF _ yF).1,?_⟩
        ext z; simp; tauto
      · refine Finset.mem_image.mpr ⟨X∪Y,(cl _ xF _ yF).2,?_⟩
        ext z; simp; tauto
    have prop : ∀ X ∈ F', X ⊆ A' ∧ X.card % 2 = 0 := by
      rintro _ hx
      obtain ⟨X,xF,rfl⟩ := Finset.mem_image.mp hx
      refine ⟨fun z hz => Finset.mem_sdiff.mpr
        ⟨(hF X xF).1 (Finset.mem_sdiff.mp hz).1,(Finset.mem_sdiff.mp hz).2⟩,?_⟩
      have even := (hF _ xF).2
      rcases respect X xF with h|h
      · have z := Finset.card_sdiff_add_card_eq_card h; omega
      · rwa [Finset.sdiff_eq_self_of_disjoint h.symm]
    obtain ⟨P,size,edges,sep,allx,hits⟩ := ih A' F' ac cf prop
    have sepB {e : Finset α} (he : e ∈ P) : Disjoint e b :=
      Finset.disjoint_left.mpr (fun z hz => (Finset.mem_sdiff.mp ((edges _ he).1 hz)).2)
    have bn : b ∉ P := by
      intro hb
      exact Finset.disjoint_left.mp (sepB hb) bi bi
    refine ⟨insert b P,by simp [bn,size],?_,?_,?_,?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl|he
      · exact ⟨bs,bc⟩
      · exact ⟨(edges _ he).1.trans (Finset.sdiff_subset), (edges _ he).2⟩
    · intro e he f hf ne
      rcases Finset.mem_insert.mp he with rfl|he <;> rcases Finset.mem_insert.mp hf with rfl|hf
      · exact (ne rfl).elim
      · exact (sepB hf).symm
      · exact sepB he
      · exact sep _ he _ hf ne
    · intro x hx
      by_cases xb : x ∈ b
      · exact ⟨b,Finset.mem_insert_self _ _,xb⟩
      · obtain ⟨e,he,xe⟩ := allx x (Finset.mem_sdiff.mpr ⟨hx,xb⟩)
        exact ⟨e,Finset.mem_insert_of_mem he,xe⟩
    · intro X hx e he
      rcases Finset.mem_insert.mp he with rfl|he
      · exact respect X hx
      · rcases hits (X \ b) (Finset.mem_image_of_mem _ hx) e he with incl|dis
        · exact Or.inl (incl.trans Finset.sdiff_subset)
        · exact Or.inr (Finset.disjoint_left.mpr (fun z ze zx =>
            Finset.disjoint_left.mp dis ze (Finset.mem_sdiff.mpr
              ⟨zx,Finset.disjoint_left.mp (sepB he) ze⟩)))


theorem card_even_lattice (F : Finset (Finset α)) (S : Finset α)
    (hclosed : Lattice F) (parity : ∀ X ∈ F, X.card % 2 = c)
    (hfixed : ∀ i ∉ S, ∀ X ∈ F, ∀ Y ∈ F, i ∈ X ↔ i ∈ Y) :
    F.card ≤ 2^(S.card/2) := by
  classical
  by_cases hF : F.Nonempty
  · obtain ⟨M,hMF,hM⟩ := intersections ⟨hF,hclosed⟩ hF (show F ⊆ F from Finset.Subset.rfl)
    obtain ⟨U,hUF,hU⟩ := unions ⟨hF,hclosed⟩ hF (show F ⊆ F from Finset.Subset.rfl)
    have hMsub (X) (hx : X ∈ F) : M ⊆ X := fun i hi => (hM i).mp hi X hx
    have hUsub (X) (hx : X ∈ F) : X ⊆ U := fun i hi => (hU i).mpr ⟨X,hx,hi⟩
    let V := U \ M
    let G := F.image (fun X => X \ M)
    have hvS : V ⊆ S := by
      intro i hi
      by_contra hn
      exact (Finset.mem_sdiff.mp hi).2 ((hfixed i hn U hUF M hMF).mp (Finset.mem_sdiff.mp hi).1)
    have hpar : ∀ X ∈ F, (X \ M).card % 2 = 0 := by
      intro X hX
      have add := Finset.card_sdiff_add_card_eq_card (hMsub X hX)
      have hp := parity X hX
      have hm := parity M hMF
      omega
    have hV : V.card = 2 * (V.card/2) := by have := hpar U hUF; dsimp [V]; omega
    have hGclosed : Lattice G := by
      intro X hx Y hy
      obtain ⟨X,hXF,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨Y,hYF,rfl⟩ := Finset.mem_image.mp hy
      refine ⟨Finset.mem_image.mpr ⟨X ∩ Y,(hclosed X hXF Y hYF).1,?_⟩,
        Finset.mem_image.mpr ⟨X ∪ Y,(hclosed X hXF Y hYF).2,?_⟩⟩ <;> ext z <;> simp <;> tauto
    have hGsub (X) (hx : X ∈ G) : X ⊆ V ∧ X.card % 2 = 0 := by
      obtain ⟨X,hXF,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨fun i hi => Finset.mem_sdiff.mpr ⟨hUsub X hXF (Finset.mem_sdiff.mp hi).1,
        (Finset.mem_sdiff.mp hi).2⟩, hpar X hXF⟩
    obtain ⟨P, hp, parts, sep, cov, respects⟩ := pairs_cover (V.card/2) V G hV hGclosed hGsub
    let bits (X : Finset α) := P.filter (fun e => e ⊆ X)
    have recover (X) (hx : X ∈ G) : (bits X).biUnion id = X := by
      ext x
      constructor
      · intro h
        obtain ⟨e,he,hxe⟩ := Finset.mem_biUnion.mp h
        exact (Finset.mem_filter.mp he).2 hxe
      · intro h
        obtain ⟨e,he,hxe⟩ := cov x ((hGsub X hx).1 h)
        rcases respects X hx e he with hes | hd
        · exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hes⟩,hxe⟩
        · exact (Finset.disjoint_left.mp hd hxe h).elim
    have hGbits : (G.image bits).card = G.card := Finset.card_image_iff.mpr (by
      intro X hx Y hy heq
      rw [← recover X hx, ← recover Y hy, heq])
    have hFG : G.card = F.card := Finset.card_image_iff.mpr (by
      intro X hx Y hy eq
      ext z
      by_cases hz : z ∈ M
      · exact iff_of_true (hMsub X hx hz) (hMsub Y hy hz)
      · have h := Finset.ext_iff.mp eq z
        simpa [hz] using h)
    have hparts : (G.image bits) ⊆ P.powerset := by
      rintro _ hm
      obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    calc
      F.card = (G.image bits).card := (hGbits.trans hFG).symm
      _ ≤ P.powerset.card := Finset.card_le_card hparts
      _ = 2^(V.card/2) := by rw [Finset.card_powerset, hp]
      _ ≤ 2^(S.card/2) := Nat.pow_le_pow_right (by omega) (Nat.div_le_div_right (Finset.card_le_card hvS))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF]; simp

end ParityLattice
end PEqualNP.Outside.L_pcx_585.Parity

namespace PEqualNP.Outside.L_pcx_585.Lower

noncomputable section
open Finset Equiv
open PEqualNP.Outside.L_pcx_585.Exposure
open PEqualNP.Outside.L_pcx_585.PairSwitches
open PEqualNP.Outside.L_pcx_585.Parity.ParityLattice

private lemma bipartite_mvc_mixing {N : ℕ} (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
    (D S I O : Finset (Fin N))
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (A B : Finset (Fin N))
    (hA : (∀ e ∈ G, e.1 ∈ A ∨ e.2 ∈ A) ∧
      (∀ Z : Finset (Fin N), (∀ e ∈ G, e.1 ∈ Z ∨ e.2 ∈ Z) → A.sum w ≤ Z.sum w) ∧
      I ⊆ A ∧ Disjoint O A)
    (hB : (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) ∧
      (∀ Z : Finset (Fin N), (∀ e ∈ G, e.1 ∈ Z ∨ e.2 ∈ Z) → B.sum w ≤ Z.sum w) ∧
      I ⊆ B ∧ Disjoint O B)
    (hAD : A ∩ D = B ∩ D) :
    let Lshore : Finset (Fin N) := S \ D
    let Rshore : Finset (Fin N) := (Finset.univ \ S) \ D
    let M1 := (A ∩ D) ∪ ((A ∩ B) ∩ Lshore) ∪ ((A ∪ B) ∩ Rshore)
    let M2 := (A ∩ D) ∪ ((A ∪ B) ∩ Lshore) ∪ ((A ∩ B) ∩ Rshore)
    ((∀ e ∈ G, e.1 ∈ M1 ∨ e.2 ∈ M1) ∧
      (∀ Z : Finset (Fin N), (∀ e ∈ G, e.1 ∈ Z ∨ e.2 ∈ Z) → M1.sum w ≤ Z.sum w) ∧
      I ⊆ M1 ∧ Disjoint O M1) ∧
    ((∀ e ∈ G, e.1 ∈ M2 ∨ e.2 ∈ M2) ∧
      (∀ Z : Finset (Fin N), (∀ e ∈ G, e.1 ∈ Z ∨ e.2 ∈ Z) → M2.sum w ≤ Z.sum w) ∧
      I ⊆ M2 ∧ Disjoint O M2) := by
  classical
  intro Lshore Rshore M1 M2
  let cov (C : Finset (Fin N)) : Prop := ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
  have hmem1 : ∀ x : Fin N, x ∈ M1 ↔
      (x ∈ D ∧ x ∈ A) ∨ (x ∉ D ∧ x ∈ S ∧ x ∈ A ∧ x ∈ B) ∨ (x ∉ D ∧ x ∉ S ∧ (x ∈ A ∨ x ∈ B)) := by
    intro x
    simp only [M1, Lshore, Rshore, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    tauto
  have hmem2 : ∀ x : Fin N, x ∈ M2 ↔
      (x ∈ D ∧ x ∈ A) ∨ (x ∉ D ∧ x ∈ S ∧ (x ∈ A ∨ x ∈ B)) ∨ (x ∉ D ∧ x ∉ S ∧ x ∈ A ∧ x ∈ B) := by
    intro x
    simp only [M2, Lshore, Rshore, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    tauto
  have hAB_D : ∀ x ∈ D, x ∈ A ↔ x ∈ B := by
    intro x hx
    have := Finset.ext_iff.mp hAD x
    simpa [hx] using this
  have hcov1 : cov M1 := by
    intro e he
    by_cases h1 : e.1 ∈ D
    · by_cases ha : e.1 ∈ A
      · left; exact (hmem1 e.1).mpr (Or.inl ⟨h1, ha⟩)
      · have hb : e.1 ∉ B := fun h => ha ((hAB_D e.1 h1).mpr h)
        have h2A : e.2 ∈ A := (hA.1 e he).resolve_left ha
        have h2B : e.2 ∈ B := (hB.1 e he).resolve_left hb
        right
        rw [hmem1]
        by_cases h2D : e.2 ∈ D
        · exact Or.inl ⟨h2D, h2A⟩
        · by_cases h2S : e.2 ∈ S
          · exact Or.inr (Or.inl ⟨h2D, h2S, h2A, h2B⟩)
          · exact Or.inr (Or.inr ⟨h2D, h2S, Or.inl h2A⟩)
    · by_cases h2 : e.2 ∈ D
      · by_cases ha : e.2 ∈ A
        · right; exact (hmem1 e.2).mpr (Or.inl ⟨h2, ha⟩)
        · have hb : e.2 ∉ B := fun h => ha ((hAB_D e.2 h2).mpr h)
          have h1A : e.1 ∈ A := (hA.1 e he).resolve_right ha
          have h1B : e.1 ∈ B := (hB.1 e he).resolve_right hb
          left
          rw [hmem1]
          by_cases h1S : e.1 ∈ S
          · exact Or.inr (Or.inl ⟨h1, h1S, h1A, h1B⟩)
          · exact Or.inr (Or.inr ⟨h1, h1S, Or.inl h1A⟩)
      · have hS := hbip e he h1 h2
        by_cases h1S : e.1 ∈ S
        · have h2S : e.2 ∉ S := hS.mp h1S
          by_cases hboth : e.1 ∈ A ∧ e.1 ∈ B
          · left; exact (hmem1 e.1).mpr (Or.inr (Or.inl ⟨h1, h1S, hboth.1, hboth.2⟩))
          · right
            rw [hmem1]
            refine Or.inr (Or.inr ⟨h2, h2S, ?_⟩)
            by_cases ha : e.1 ∈ A
            · exact Or.inr ((hB.1 e he).resolve_left (fun hb => hboth ⟨ha, hb⟩))
            · exact Or.inl ((hA.1 e he).resolve_left ha)
        · have h2S : e.2 ∈ S := by by_contra h; exact h1S (hS.mpr h)
          by_cases hboth : e.2 ∈ A ∧ e.2 ∈ B
          · right; exact (hmem1 e.2).mpr (Or.inr (Or.inl ⟨h2, h2S, hboth.1, hboth.2⟩))
          · left
            rw [hmem1]
            refine Or.inr (Or.inr ⟨h1, h1S, ?_⟩)
            by_cases ha : e.2 ∈ A
            · exact Or.inr ((hB.1 e he).resolve_right (fun hb => hboth ⟨ha, hb⟩))
            · exact Or.inl ((hA.1 e he).resolve_right ha)
  have hcov2 : cov M2 := by
    intro e he
    by_cases h1 : e.1 ∈ D
    · by_cases ha : e.1 ∈ A
      · left; exact (hmem2 e.1).mpr (Or.inl ⟨h1, ha⟩)
      · have hb : e.1 ∉ B := fun h => ha ((hAB_D e.1 h1).mpr h)
        have h2A : e.2 ∈ A := (hA.1 e he).resolve_left ha
        have h2B : e.2 ∈ B := (hB.1 e he).resolve_left hb
        right
        rw [hmem2]
        by_cases h2D : e.2 ∈ D
        · exact Or.inl ⟨h2D, h2A⟩
        · by_cases h2S : e.2 ∈ S
          · exact Or.inr (Or.inl ⟨h2D, h2S, Or.inl h2A⟩)
          · exact Or.inr (Or.inr ⟨h2D, h2S, h2A, h2B⟩)
    · by_cases h2 : e.2 ∈ D
      · by_cases ha : e.2 ∈ A
        · right; exact (hmem2 e.2).mpr (Or.inl ⟨h2, ha⟩)
        · have hb : e.2 ∉ B := fun h => ha ((hAB_D e.2 h2).mpr h)
          have h1A : e.1 ∈ A := (hA.1 e he).resolve_right ha
          have h1B : e.1 ∈ B := (hB.1 e he).resolve_right hb
          left
          rw [hmem2]
          by_cases h1S : e.1 ∈ S
          · exact Or.inr (Or.inl ⟨h1, h1S, Or.inl h1A⟩)
          · exact Or.inr (Or.inr ⟨h1, h1S, h1A, h1B⟩)
      · have hS := hbip e he h1 h2
        by_cases h1S : e.1 ∈ S
        · have h2S : e.2 ∉ S := hS.mp h1S
          by_cases hboth : e.2 ∈ A ∧ e.2 ∈ B
          · right; exact (hmem2 e.2).mpr (Or.inr (Or.inr ⟨h2, h2S, hboth.1, hboth.2⟩))
          · left
            rw [hmem2]
            refine Or.inr (Or.inl ⟨h1, h1S, ?_⟩)
            by_cases ha : e.2 ∈ A
            · exact Or.inr ((hB.1 e he).resolve_right (fun hb => hboth ⟨ha, hb⟩))
            · exact Or.inl ((hA.1 e he).resolve_right ha)
        · have h2S : e.2 ∈ S := by by_contra h; exact h1S (hS.mpr h)
          by_cases hboth : e.1 ∈ A ∧ e.1 ∈ B
          · left; exact (hmem2 e.1).mpr (Or.inr (Or.inr ⟨h1, h1S, hboth.1, hboth.2⟩))
          · right
            rw [hmem2]
            refine Or.inr (Or.inl ⟨h2, h2S, ?_⟩)
            by_cases ha : e.1 ∈ A
            · exact Or.inr ((hB.1 e he).resolve_left (fun hb => hboth ⟨ha, hb⟩))
            · exact Or.inl ((hA.1 e he).resolve_left ha)
  have hsum_eq : M1.sum w + M2.sum w = A.sum w + B.sum w := by
    have hite : ∀ X : Finset (Fin N), X.sum w = ∑ x : Fin N, if x ∈ X then w x else 0 := by
      intro X; rw [← Finset.sum_filter]; congr 1; ext x; simp
    rw [hite M1, hite M2, hite A, hite B, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxD : x ∈ D
    · have hAB := hAB_D x hxD
      by_cases ha : x ∈ A
      · have hb := hAB.mp ha
        simp [(hmem1 x).mpr (Or.inl ⟨hxD, ha⟩), (hmem2 x).mpr (Or.inl ⟨hxD, ha⟩), ha, hb]
      · have hb : x ∉ B := fun h => ha (hAB.mpr h)
        have h1 : x ∉ M1 := by rw [hmem1]; tauto
        have h2 : x ∉ M2 := by rw [hmem2]; tauto
        simp [h1, h2, ha, hb]
    · by_cases hxS : x ∈ S
      · by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
          simp [hmem1, hmem2, hxD, hxS, ha, hb, add_comm]
      · by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
          simp [hmem1, hmem2, hxD, hxS, ha, hb, add_comm]
  have hoptA : A.sum w ≤ M1.sum w := hA.2.1 M1 hcov1
  have hoptB : B.sum w ≤ M2.sum w := hB.2.1 M2 hcov2
  have hAB_opt : A.sum w = B.sum w := le_antisymm (hA.2.1 B hB.1) (hB.2.1 A hA.1)
  have hM1_opt : ∀ Z, cov Z → M1.sum w ≤ Z.sum w := fun Z hZ => by
    have := hA.2.1 Z hZ; omega
  have hM2_opt : ∀ Z, cov Z → M2.sum w ≤ Z.sum w := fun Z hZ => by
    have := hA.2.1 Z hZ; omega
  have hI1 : I ⊆ M1 := by
    intro x hx
    have ha := hA.2.2.1 hx
    have hb := hB.2.2.1 hx
    rw [hmem1]
    by_cases hxD : x ∈ D
    · exact Or.inl ⟨hxD, ha⟩
    · by_cases hxS : x ∈ S
      · exact Or.inr (Or.inl ⟨hxD, hxS, ha, hb⟩)
      · exact Or.inr (Or.inr ⟨hxD, hxS, Or.inl ha⟩)
  have hI2 : I ⊆ M2 := by
    intro x hx
    have ha := hA.2.2.1 hx
    have hb := hB.2.2.1 hx
    rw [hmem2]
    by_cases hxD : x ∈ D
    · exact Or.inl ⟨hxD, ha⟩
    · by_cases hxS : x ∈ S
      · exact Or.inr (Or.inl ⟨hxD, hxS, Or.inl ha⟩)
      · exact Or.inr (Or.inr ⟨hxD, hxS, ha, hb⟩)
  have hO1 : Disjoint O M1 := by
    rw [Finset.disjoint_left]
    intro x hxO hxM
    have hna := Finset.disjoint_left.mp hA.2.2.2 hxO
    have hnb := Finset.disjoint_left.mp hB.2.2.2 hxO
    rw [hmem1] at hxM; tauto
  have hO2 : Disjoint O M2 := by
    rw [Finset.disjoint_left]
    intro x hxO hxM
    have hna := Finset.disjoint_left.mp hA.2.2.2 hxO
    have hnb := Finset.disjoint_left.mp hB.2.2.2 hxO
    rw [hmem2] at hxM; tauto
  exact ⟨⟨hcov1, hM1_opt, hI1, hO1⟩, ⟨hcov2, hM2_opt, hI2, hO2⟩⟩

private abbrev Port (n : ℕ) := Option (Fin n × Fin n)

private def reads {n N : ℕ} (p : Port n → Fin N) (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ i j, p (some (i,j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ σ.sign = -1)

private def used {n N : ℕ} (p : Port n → Fin N) (C : Finset (Fin N)) (t : Rows n) (j : Fin n) : Prop :=
  ∃ i : Fin n, i.val/2 = t.val ∧ p (some (i,j)) ∈ C

private theorem used_images {n N : ℕ} {p : Port n → Fin N} {C : Finset (Fin N)}
    {σ : Equiv.Perm (Fin n)} (rd : reads p C σ) (t : Rows n) (j : Fin n) :
    used p C t j ↔ j ∈ images σ t := by
  classical
  have rows_eq (i : Fin n) (hi : i.val/2 = t.val) : i = index t false ∨ i = index t true := by
    rcases Nat.mod_two_eq_zero_or_one i.val with he | ho
    · exact Or.inl (Fin.ext (by change i.val = 2*t.val+0; omega))
    · exact Or.inr (Fin.ext (by change i.val = 2*t.val+1; omega))
  constructor
  · rintro ⟨i,hi,hp⟩
    have hσ := (rd.1 i j).mp hp
    rcases rows_eq i hi with rfl | rfl <;> simp [images, ← hσ]
  · intro hj
    simp only [images, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact ⟨index t false, by change (2*t.val)/2 = t.val; omega, (rd.1 _ _).mpr rfl⟩
    · exact ⟨index t true, by change (2*t.val+1)/2 = t.val; omega, (rd.1 _ _).mpr rfl⟩

private def sel {N : ℕ} (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ) (I O C : Finset (Fin N)) : Prop :=
  (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
    (∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ∧
    I ⊆ C ∧ Disjoint O C

private def mix {N : ℕ} (D S C B : Finset (Fin N)) : Finset (Fin N) :=
  (C ∩ D) ∪ ((C ∩ B) ∩ (S \ D)) ∪ ((C ∪ B) ∩ ((univ \ S) \ D))

private theorem mix_pattern {N : ℕ} (D S C B : Finset (Fin N)) : mix D S C B ∩ D = C ∩ D := by
  ext x; simp [mix]; tauto

private theorem mix_member_fixed {N : ℕ} (D S C B : Finset (Fin N)) (h : C ∩ D = B ∩ D)
    (v : Fin N) (hv : v ∈ D) : v ∈ C ↔ v ∈ B := by
  simpa [hv] using Finset.ext_iff.mp h v

private theorem mix_member_change {N : ℕ} (D S C B : Finset (Fin N)) (h : C ∩ D = B ∩ D)
    (v : Fin N) (hv : ¬ (v ∈ C ↔ v ∈ B)) : v ∉ D ∧ (v ∈ mix D S C B ↔ v ∉ S) := by
  have hD : v ∉ D := fun hd => hv (mix_member_fixed D S C B h v hd)
  refine ⟨hD,?_⟩
  simp only [mix, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
    hD, not_false_eq_true, and_true, and_false, false_or]
  tauto

private def allowedShore {n N : ℕ} (p : Port n → Fin N) (D S : Finset (Fin N))
    (t : Rows n) (j : Fin n) (color : Bool) : Prop :=
  let u := p (some (index t false,j))
  let v := p (some (index t true,j))
  u ∉ D ∧ v ∉ D ∧ (u ∈ S ↔ color = true) ∧ (v ∈ S ↔ color = false)

private theorem switch_color {n N : ℕ} (p : Port n → Fin N) (D S C B : Finset (Fin N))
    (hD : C ∩ D = B ∩ D) {σ τ ρ : Equiv.Perm (Fin n)}
    (hσ : reads p C σ) (hτ : reads p B τ) (hρ : reads p (mix D S C B) ρ)
    (t : Rows n) (swap0 : τ (index t false) = σ (index t true))
    (swap1 : τ (index t true) = σ (index t false))
    (hp : images σ t = images ρ t) :
    ∃ color : Bool, allowedShore p D S t (σ (index t false)) color ∧
      allowedShore p D S t (σ (index t true)) (!color) := by
  classical
  let i := index t false
  let j := index t true
  let a := σ i
  let b := σ j
  have ne : a ≠ b := fun e => (by simpa using (index_inj.mp (σ.injective e)).2)
  have ne' : b ≠ a := ne.symm
  have sw0 : τ i = b := swap0
  have sw1 : τ j = a := swap1
  have d00 : ¬ (p (some (i,a)) ∈ C ↔ p (some (i,a)) ∈ B) := by
    rw [hσ.1, hτ.1, sw0]
    change ¬ (a = a ↔ b = a)
    simp [ne']
  have d01 : ¬ (p (some (i,b)) ∈ C ↔ p (some (i,b)) ∈ B) := by
    rw [hσ.1, hτ.1, sw0]
    change ¬ (a = b ↔ b = b)
    simp [ne]
  have d10 : ¬ (p (some (j,a)) ∈ C ↔ p (some (j,a)) ∈ B) := by
    rw [hσ.1, hτ.1, sw1]
    change ¬ (b = a ↔ a = a)
    simp [ne']
  have d11 : ¬ (p (some (j,b)) ∈ C ↔ p (some (j,b)) ∈ B) := by
    rw [hσ.1, hτ.1, sw1]
    change ¬ (b = b ↔ a = b)
    simp [ne]
  obtain ⟨n00,c00⟩ := mix_member_change D S C B hD _ d00
  obtain ⟨n01,c01⟩ := mix_member_change D S C B hD _ d01
  obtain ⟨n10,c10⟩ := mix_member_change D S C B hD _ d10
  obtain ⟨n11,c11⟩ := mix_member_change D S C B hD _ d11
  rw [hρ.1] at c00 c01 c10 c11
  have split (x : Bool) : ρ (index t x) = a ∨ ρ (index t x) = b := by
    have hx : ρ (index t x) ∈ images ρ t := by cases x <;> simp [images]
    rw [← hp] at hx
    simpa [images, a,b,i,j] using hx
  have neρ : ρ i ≠ ρ j := fun eq => (by simpa using (index_inj.mp (ρ.injective eq)).2)
  rcases split false with h0 | h0
  · have h1 : ρ j = b := (split true).resolve_left (fun bad => neρ (h0.trans bad.symm))
    have hb0 : ρ i ≠ b := fun h => ne (h0.symm.trans h)
    have ha1 : ρ j ≠ a := fun h => ne (h.symm.trans h1)
    have s00 := c00.mp h0
    have s11 := c11.mp h1
    have s01 : p (some (i,b)) ∈ S := Classical.byContradiction (fun hn => hb0 (c01.mpr hn))
    have s10 : p (some (j,a)) ∈ S := Classical.byContradiction (fun hn => ha1 (c10.mpr hn))
    exact ⟨false, ⟨n00,n10,(iff_false_intro s00).trans (by simp),
      (iff_true_intro s10).trans (by simp)⟩, ⟨n01,n11,(iff_true_intro s01).trans (by simp),
      (iff_false_intro s11).trans (by simp)⟩⟩
  · have h1 : ρ j = a := (split true).resolve_right (fun bad => neρ (h0.trans bad.symm))
    have ha0 : ρ i ≠ a := fun h => ne (h.symm.trans h0)
    have hb1 : ρ j ≠ b := fun h => ne (h1.symm.trans h)
    have s01 := c01.mp h0
    have s10 := c10.mp h1
    have s00 : p (some (i,a)) ∈ S := Classical.byContradiction (fun hn => ha0 (c00.mpr hn))
    have s11 : p (some (j,b)) ∈ S := Classical.byContradiction (fun hn => hb1 (c11.mpr hn))
    exact ⟨true, ⟨n00,n10,(iff_true_intro s00).trans (by simp),
      (iff_false_intro s10).trans (by simp)⟩, ⟨n01,n11,(iff_false_intro s01).trans (by simp),
      (iff_true_intro s11).trans (by simp)⟩⟩

private def mask {ι : Type} [Fintype ι] [DecidableEq ι] (X T : Finset ι) : Finset ι :=
  (X ∩ T) ∪ (Finset.univ \ (X ∪ T))

private theorem mem_mask {ι : Type} [Fintype ι] [DecidableEq ι] (X T : Finset ι) (v : ι) :
    v ∈ mask X T ↔ (v ∈ X ↔ v ∈ T) := by
  classical
  simp [mask]
  tauto

private theorem mask_card {ι : Type} [Fintype ι] [DecidableEq ι] (X T : Finset ι) :
    (mask X T).card + X.card + T.card = Fintype.card ι + 2*(X ∩ T).card := by
  classical
  have disj : Disjoint (X ∩ T) (univ \ (X ∪ T)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 (Finset.mem_union_left T (Finset.mem_inter.mp hx).1)
  rw [mask, Finset.card_union_of_disjoint disj]
  have ht := Finset.card_sdiff_add_card_eq_card (s := X ∪ T) (Finset.subset_univ (X ∪ T))
  rw [Finset.card_univ] at ht
  have hXT := Finset.card_union_add_card_inter X T
  omega

private def truth {n : ℕ} (σ₀ σ : Equiv.Perm (Fin n)) : Finset (Option (Rows n)) :=
  open Classical in
  univ.filter (fun v => match v with
    | none => σ.sign = -1
    | some t => σ (index t false) = σ₀ (index t true))

private theorem truth_sign {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : Finset (Rows n)) :
    (truth σ (σ * turn X)).card % 2 = if σ.sign = -1 then 1 else 0 := by
  classical
  let bx : Rows n ↪ Option (Rows n) := ⟨some,fun _ _ => Option.some.inj⟩
  let τ := σ * turn X
  have eq : truth σ τ = X.map bx ∪ (if τ.sign = -1 then ({none} : Finset (Option (Rows n))) else ∅) := by
    ext v
    cases v with
    | none => by_cases hτ : τ.sign = -1 <;> simp [truth,bx,hτ]
    | some t =>
      have hneq : index t false ≠ index t true := fun h => by simpa using (index_inj.mp h).2
      have hmap : (some t : Option (Rows n)) ∈ X.map bx ↔ t ∈ X := by
        constructor
        · intro h
          obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp h
          change some u = some t at eq
          simpa only [Option.some.inj eq] using hu
        · intro h
          exact Finset.mem_map.mpr ⟨t,h,rfl⟩
      have hnon : (some t : Option (Rows n)) ∉ (if τ.sign = -1 then ({none} : Finset (Option (Rows n))) else ∅) := by
        split_ifs <;> simp
      rw [Finset.mem_union, hmap, or_iff_left hnon]
      by_cases ht : t ∈ X <;> simp [truth, τ, Equiv.Perm.mul_apply, turn_index, ht,hneq]
  have d (u : Finset (Option (Rows n))) (hu : u ⊆ {none}) : Disjoint (X.map bx) u := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp ha
    have : some t = none := Finset.mem_singleton.mp (hu hb)
    cases this
  have cup : (truth σ τ).card = X.card + if τ.sign = -1 then 1 else 0 := by
    by_cases hτ : τ.sign = -1
    · rw [eq, if_pos hτ, if_pos hτ, Finset.card_union_of_disjoint (d _ Finset.Subset.rfl)]
      simp
    · simp [eq,hτ]
  have hs : τ.sign = σ.sign * (-1)^X.card := by dsimp [τ]; rw [map_mul,turn_sign]
  change (truth σ τ).card % 2 = _
  rw [cup]
  have hb : (-(1:ℤˣ))^2 = 1 := by decide
  have modu : (-1:ℤˣ)^X.card = (-1:ℤˣ)^(X.card % 2) := by
    conv_lhs => rw [← Nat.div_add_mod X.card 2, pow_add, pow_mul, hb, one_pow, one_mul]
  rw [modu] at hs
  rcases Nat.mod_two_eq_zero_or_one X.card with hm | hm <;>
    rcases Int.units_eq_one_or σ.sign with hσ | hσ <;>
    simp [hm,hσ] at hs ⊢ <;> rw [hs] <;> simp <;> omega

private theorem truth_get {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : Finset (Rows n)) (t : Rows n) :
    some t ∈ truth σ (σ * turn X) ↔ t ∈ X := by
  classical
  have hneq : index t false ≠ index t true := fun h => by simpa using (index_inj.mp h).2
  by_cases ht : t ∈ X <;> simp [truth, Equiv.Perm.mul_apply, turn_index, ht,hneq]

private theorem truth_inj {n : ℕ} (σ τ υ : Equiv.Perm (Fin n))
    (hτ : ∀ t, images σ t = images τ t) (hυ : ∀ t, images σ t = images υ t)
    (eq : truth σ τ = truth σ υ) : τ = υ := by
  obtain ⟨X,rfl⟩ := same_image_normal σ τ hτ
  obtain ⟨Y,rfl⟩ := same_image_normal σ υ hυ
  have hXY : X = Y := by ext t; rw [← truth_get σ X, ← truth_get σ Y, eq]
  rw [hXY]

private theorem mask_inj {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) :
    Function.Injective (fun X => mask X T) := by
  intro X Y eq
  ext v
  have h := Finset.ext_iff.mp eq v
  simp only [mem_mask] at h
  tauto

set_option maxHeartbeats 1000000 in
open Classical in
private theorem lower_main (n N d b : ℕ) (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
    (p : Port n → Fin N) (D S I O : Finset (Fin N)) (hsize : D.card ≤ d)
    (bip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (legal : ∀ C, sel G w I O C → ∃ σ, reads p C σ)
    (quota : ∀ σ, b ≤ (D.powerset.filter (fun Z => ∃ C, sel G w I O C ∧ C ∩ D = Z ∧ reads p C σ)).card)
    (same : ∀ C B, sel G w I O C → sel G w I O B → C ∩ D = B ∩ D →
      ∀ t j, used p C t j ↔ used p B t j) :
    (b : ℝ) * ((n.factorial : ℝ) * average^(n/2)) ≤ 2 * ((n/2 : Nat)+1 : ℝ) * (2:ℝ)^d := by
  classical
  let A : PairFamily n := fun t => univ.filter (fun j => allowedShore p D S t j true)
  let B : PairFamily n := fun t => univ.filter (fun j => allowedShore p D S t j false)
  have dis (t : Rows n) : Disjoint (A t) (B t) := by
    rw [Finset.disjoint_left]
    intro j ha hb
    have ht := ((Finset.mem_filter.mp ha).2).2.2.1.mpr rfl
    have hf := ((Finset.mem_filter.mp hb).2).2.2.1.mp ht
    cases hf
  let sees := fun Z σ => ∃ C, sel G w I O C ∧ C ∩ D = Z ∧ reads p C σ
  have hD : D.powerset.card ≤ 2^d := by rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by omega) hsize
  refine quota_invoice A B dis D.powerset hD sees (fun σ => ?_) (fun Z _ => ?_)
  · have e : D.powerset.filter (fun z => ∃ C, sel G w I O C ∧ C ∩ D = z ∧ reads p C σ) =
        @Finset.filter _ (fun z => sees z σ) (fun _ => Classical.propDecidable _) D.powerset := by
      ext z; simp [sees]
    have hq := quota σ
    rw [← e]
    exact hq
  · let F : Finset (Equiv.Perm (Fin n)) := @Finset.filter _ (sees Z) (fun _ => Classical.propDecidable _) univ
    have memF (σ : Equiv.Perm (Fin n)) : σ ∈ F ↔ sees Z σ := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hF : F.Nonempty
    · obtain ⟨σ₀,h₀⟩ := hF
      obtain ⟨C₀,hsel₀,hC₀,hread₀⟩ := (memF _).mp h₀
      let g := (compatible A B σ₀).card
      have sameImage {C B : Finset (Fin N)} {σ τ : Equiv.Perm (Fin n)}
          (hC : sel G w I O C) (hB : sel G w I O B) (eq : C ∩ D = B ∩ D)
          (hσ : reads p C σ) (hτ : reads p B τ) (t : Rows n) : images σ t = images τ t := by
        ext j
        rw [← used_images hσ, ← used_images hτ, same C B hC hB eq]
      have baseImage {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ F) (t : Rows n) : images σ₀ t = images σ t := by
        obtain ⟨C,hsel,hC,hread⟩ := (memF _).mp hσ
        exact sameImage hsel₀ hsel (hC₀.trans hC.symm) hread₀ hread t
      have class_compatible (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ F) : compatible A B σ = compatible A B σ₀ := by
        obtain ⟨X,rfl⟩ := same_image_normal σ₀ σ (baseImage hσ)
        ext t
        simp only [compatible, Finset.mem_filter, Finset.mem_univ, true_and]
        have h0 : r0 t = index t false := rfl
        have h1 : r1 t = index t true := rfl
        by_cases h : t ∈ X <;> simp [h0,h1,Equiv.Perm.mul_apply,turn_index,h,good,or_comm,and_comm]
      refine ⟨g,?_,fun σ hσ => congrArg Finset.card (class_compatible σ hσ)⟩
      let letter : Option (Rows n) → Port n := fun v => match v with
        | none => none
        | some t => some (index t false, σ₀ (index t true))
      let shade : Finset (Option (Rows n)) := univ.filter (fun v => p (letter v) ∈ S)
      let enc (σ : Equiv.Perm (Fin n)) := mask (truth σ₀ σ) shade
      let E := F.image enc
      let V : Finset (Option (Rows n)) := insert none ((compatible A B σ₀).map ⟨some,fun _ _ => Option.some.inj⟩)
      have cardV : V.card = g+1 := by simp [V,g,Nat.add_comm]
      have enc_inj : (F.image enc).card = F.card := Finset.card_image_iff.mpr (by
        intro σ hσ τ hτ eq
        exact truth_inj σ₀ σ τ (baseImage hσ) (baseImage hτ) (mask_inj shade eq))
      have bridge {C : Finset (Fin N)} {σ : Equiv.Perm (Fin n)} (rd : reads p C σ)
          (v : Option (Rows n)) : v ∈ enc σ ↔ (p (letter v) ∈ C ↔ p (letter v) ∈ S) := by
        rw [mem_mask]
        simp only [shade,Finset.mem_filter,Finset.mem_univ,true_and]
        cases v with
        | none => simp [truth, letter, rd.2]
        | some t => simp [truth, letter, rd.1]
      have constant (σ) (hσ : σ ∈ F) : (enc σ).card % 2 = (enc σ₀).card % 2 := by
        have e1 := mask_card (truth σ₀ σ) shade
        have e0 := mask_card (truth σ₀ σ₀) shade
        obtain ⟨X,hX⟩ := same_image_normal σ₀ σ (baseImage hσ)
        obtain ⟨Y,hY⟩ := same_image_normal σ₀ σ₀ (fun _ => rfl)
        have hpar : (truth σ₀ σ).card % 2 = (truth σ₀ σ₀).card % 2 := by
          calc
            _ = (if σ₀.sign = -1 then 1 else 0) := by rw [hX]; exact truth_sign _ _
            _ = _ := by
              have step := (truth_sign σ₀ Y).symm
              rw [congrArg (truth σ₀) hY.symm] at step
              exact step
        dsimp [enc]
        omega
      let join (C B : Finset (Fin N)) :=
        (C ∩ D) ∪ ((C ∪ B) ∩ (S \ D)) ∪ ((C ∩ B) ∩ ((univ \ S) \ D))
      have closed : Parity.ParityLattice.Lattice E := by
        intro X hX Y hY
        obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp hX
        obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hY
        obtain ⟨C,hselC,hCZ,rdC⟩ := (memF _).mp hσ
        obtain ⟨B,hselB,hBZ,rdB⟩ := (memF _).mp hτ
        have hCB := hCZ.trans hBZ.symm
        obtain ⟨hm,hj⟩ := bipartite_mvc_mixing G w D S I O bip C B hselC hselB hCB
        obtain ⟨ρ,hrd⟩ := legal _ hm
        obtain ⟨υ,hud⟩ := legal (join C B) hj
        have hjoin : join C B ∩ D = Z := by
          rw [← hCZ]; ext v; simp [join]; tauto
        refine ⟨Finset.mem_image.mpr ⟨ρ,(memF _).mpr ⟨mix D S C B,hm,(mix_pattern D S C B).trans hCZ,hrd⟩,?_⟩,
          Finset.mem_image.mpr ⟨υ,(memF _).mpr ⟨join C B,hj,hjoin,hud⟩,?_⟩⟩
        · ext v
          simp only [Finset.mem_inter, bridge hrd, bridge rdC, bridge rdB]
          try dsimp [mix]
          by_cases hD : p (letter v) ∈ D
          · have hx := mix_member_fixed D S C B hCB (p (letter v)) hD
            simp [hD]; tauto
          · simp [hD]; tauto
        · ext v
          simp only [Finset.mem_union, bridge hud, bridge rdC, bridge rdB]
          dsimp [join]
          by_cases hD : p (letter v) ∈ D
          · have hx := mix_member_fixed D S C B hCB (p (letter v)) hD
            simp [hD]; tauto
          · simp [hD]; tauto
      have fixed : ∀ v ∉ V, ∀ X ∈ E, ∀ Y ∈ E, v ∈ X ↔ v ∈ Y := by
        intro v hv X hx Y hy
        obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨C,hselC,hCZ,rdC⟩ := (memF _).mp hσ
        obtain ⟨T,hselT,hTZ,rdT⟩ := (memF _).mp hτ
        have hCB := hCZ.trans hTZ.symm
        cases v with
        | none => exact (hv (Finset.mem_insert_self _ _)).elim
        | some t =>
          have hn : t ∉ compatible A B σ₀ := fun ht => hv (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨t,ht,rfl⟩))
          have hσT : ∀ u, images σ u = images τ u := fun u => (baseImage hσ u).symm.trans (baseImage hτ u)
          obtain ⟨K,hK⟩ := same_image_normal σ τ hσT
          have hnot : t ∉ K := by
            intro ht
            have hm := (bipartite_mvc_mixing G w D S I O bip C T hselC hselT hCB).1
            obtain ⟨ρ,rdρ⟩ := legal _ hm
            have hh := sameImage hselC hm (mix_pattern D S C T).symm rdC rdρ t
            have h0 : τ (index t false) = σ (index t true) := by simp [hK,Equiv.Perm.mul_apply,turn_index,ht]
            have h1 : τ (index t true) = σ (index t false) := by simp [hK,Equiv.Perm.mul_apply,turn_index,ht]
            obtain ⟨c, hc0, hc1⟩ := switch_color p D S C T hCB rdC rdT rdρ t h0 h1 hh
            apply hn
            rw [← class_compatible σ hσ]
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_univ _, ?_⟩
            have h0r : r0 t = index t false := rfl
            have h1r : r1 t = index t true := rfl
            cases c with
            | false =>
              exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc0⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc1⟩⟩
            | true =>
              exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc0⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc1⟩⟩
          have equal_at : σ (index t false) = τ (index t false) := by simp [hK, Equiv.Perm.mul_apply, turn_index, hnot]
          rw [mem_mask, mem_mask]
          simp [truth,equal_at]
      rw [← enc_inj]
      rw [← cardV]
      exact card_even_lattice E V closed (fun _ h => by obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp h; exact constant σ hσ) fixed
    · refine ⟨0,?_,?_⟩
      · change F.card ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp hF]; simp
      · intro σ hσ
        exact (hF ⟨σ,hσ⟩).elim

end
end PEqualNP.Outside.L_pcx_585.Lower


namespace PEqualNP.Outside.L_pcx_585.Aux

private abbrev Port (n : ℕ) := Option (Fin n × Fin n)

open Classical in
private noncomputable def permPortSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Port n) :=
  Finset.univ.filter fun z =>
    match z with
    | none => Equiv.Perm.sign σ = -1
    | some (i, j) => σ i = j

private lemma mem_permPortSet_some {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    some (i, j) ∈ permPortSet σ ↔ σ i = j := by
  simp [permPortSet]

private lemma mem_permPortSet_none {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    none ∈ permPortSet σ ↔ Equiv.Perm.sign σ = -1 := by
  simp [permPortSet]

private lemma permPortSet_inj {n : ℕ} : Function.Injective (@permPortSet n) := by
  intro σ1 σ2 h
  ext i
  have := (mem_permPortSet_some σ2 i (σ1 i)).mp (h ▸ (mem_permPortSet_some σ1 i (σ1 i)).mpr rfl)
  exact congrArg Fin.val this.symm

private structure Piece (n q : ℕ) (isPortS : Port n → Bool) where
  fix1 : Finset (Port n)
  fix0 : Finset (Port n)
  sw0 : Fin q → Finset (Port n)
  sw1 : Fin q → Finset (Port n)
  sw0_shore : ∀ t z, z ∈ sw0 t → isPortS z = true
  sw1_shore : ∀ t z, z ∈ sw1 t → isPortS z = false
  eval : (Fin q → Bool) → Equiv.Perm (Fin n)
  eval_spec : ∀ (y : Fin q → Bool) (z : Port n),
    (z ∈ permPortSet (eval y) ↔
      z ∈ fix1 ∨ ∃ t : Fin q, (y t = false ∧ z ∈ sw0 t) ∨ (y t = true ∧ z ∈ sw1 t)) ∧
    (z ∉ permPortSet (eval y) ↔
      z ∈ fix0 ∨ ∃ t : Fin q, (y t = true ∧ z ∈ sw0 t) ∨ (y t = false ∧ z ∈ sw1 t))


private inductive VNode (n d q : ℕ) : Type
  | sel (i : Fin d)
  | negS (i : Fin d)
  | negSc (i : Fin d)
  | port (z : Port n)
  | portBar (z : Port n)
  | offS (α : Fin d → Bool)
  | offSc (α : Fin d → Bool)
  | onS (α : Fin d → Bool)
  | onSc (α : Fin d → Bool)
  | swU (α : Fin d → Bool) (t : Fin q)
  | swV (α : Fin d → Bool) (t : Fin q)
  deriving DecidableEq

private instance instFintypeVNode (n d q : ℕ) : Fintype (VNode n d q) := by
  let e : VNode n d q ≃
      (Fin d ⊕ Fin d ⊕ Fin d) ⊕ (Port n ⊕ Port n) ⊕
      ((Fin d → Bool) ⊕ (Fin d → Bool) ⊕ (Fin d → Bool) ⊕ (Fin d → Bool)) ⊕
      (((Fin d → Bool) × Fin q) ⊕ ((Fin d → Bool) × Fin q)) :=
    { toFun := fun v => match v with
        | .sel i => Sum.inl (Sum.inl i)
        | .negS i => Sum.inl (Sum.inr (Sum.inl i))
        | .negSc i => Sum.inl (Sum.inr (Sum.inr i))
        | .port z => Sum.inr (Sum.inl (Sum.inl z))
        | .portBar z => Sum.inr (Sum.inl (Sum.inr z))
        | .offS α => Sum.inr (Sum.inr (Sum.inl (Sum.inl α)))
        | .offSc α => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl α))))
        | .onS α => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl α)))))
        | .onSc α => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr α)))))
        | .swU α t => Sum.inr (Sum.inr (Sum.inr (Sum.inl (α, t))))
        | .swV α t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (α, t))))
      invFun := fun x => match x with
        | Sum.inl (Sum.inl i) => .sel i
        | Sum.inl (Sum.inr (Sum.inl i)) => .negS i
        | Sum.inl (Sum.inr (Sum.inr i)) => .negSc i
        | Sum.inr (Sum.inl (Sum.inl z)) => .port z
        | Sum.inr (Sum.inl (Sum.inr z)) => .portBar z
        | Sum.inr (Sum.inr (Sum.inl (Sum.inl α))) => .offS α
        | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl α)))) => .offSc α
        | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl α))))) => .onS α
        | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr α))))) => .onSc α
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (α, t)))) => .swU α t
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (α, t)))) => .swV α t
      left_inv := fun v => by cases v <;> rfl
      right_inv := fun x => by
        rcases x with (i | i | i) | (z | z) | (α | α | α | α) | (⟨α, t⟩ | ⟨α, t⟩) <;> rfl }
  exact Fintype.ofEquiv _ e.symm

set_option maxHeartbeats 600000 in
private theorem realize (n d q : ℕ) (isPortS : Port n → Bool)
    (P : (Fin d → Bool) → Piece n q isPortS)
    (dormant : (Fin d → Bool) → Fin q → Prop) :
    ∃ (N : ℕ) (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ) (p : Port n → Fin N)
      (D S : Finset (Fin N)) (Can : (Fin d → Bool) → (Fin q → Bool) → Finset (Fin N))
      (Label : (Fin d → Bool) → Finset (Fin N)),
      D.card = d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      Function.Injective p ∧ (∀ z, p z ∉ D) ∧ (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧
      Function.Injective Label ∧ (∀ α y, Can α y ∩ D = Label α) ∧
      (∀ α y z, p z ∈ Can α y ↔ z ∈ permPortSet ((P α).eval y)) ∧
      (let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
       let opt := fun (C : Finset (Fin N)) => cov C ∧ ∀ B, cov B → C.sum w ≤ B.sum w
       (∀ α y, (∀ t, dormant α t → y t = false) → opt (Can α y)) ∧
       ∀ C, opt C → ∃ α y, (∀ t, dormant α t → y t = false) ∧ C = Can α y) := by
  classical
  let Wsel : ℕ := 2 ^ d * (q + 2) + 1
  let isSNode : VNode n d q → Bool := fun v =>
    match v with
    | .sel _ => true
    | .negS _ => true
    | .negSc _ => false
    | .port z => isPortS z
    | .portBar z => !(isPortS z)
    | .offS _ => true
    | .offSc _ => false
    | .onS _ => true
    | .onSc _ => false
    | .swU _ _ => true
    | .swV _ _ => false
  let isDNode : VNode n d q → Bool := fun v =>
    match v with
    | .sel _ => true
    | _ => false
  let wtNode : VNode n d q → ℕ := fun v =>
    match v with
    | .sel _ => 2 * Wsel
    | .negS _ => Wsel
    | .negSc _ => Wsel
    | .port _ => 1
    | .portBar _ => 1
    | .offS _ => q + 2
    | .offSc _ => q + 2
    | .onS _ => q + 1
    | .onSc _ => q + 1
    | .swU _ _ => 1
    | .swV _ _ => 1

  let dirEdge : VNode n d q → VNode n d q → Prop := fun u v =>

    (∃ i : Fin d, u = .sel i ∧ (v = .negS i ∨ v = .negSc i)) ∨

    (∃ z : Port n, u = .port z ∧ v = .portBar z) ∨

    (∃ (α : Fin d → Bool) (i : Fin d),
      (α i = true ∧ u = .sel i ∧ (v = .offS α ∨ v = .offSc α)) ∨
      (α i = false ∧ ((u = .negSc i ∧ v = .offS α) ∨ (u = .negS i ∧ v = .offSc α)))) ∨

    (∃ α : Fin d → Bool, (u = .offS α ∧ v = .onSc α) ∨ (u = .offSc α ∧ v = .onS α)) ∨
    (∃ (α : Fin d → Bool) (t : Fin q),
      (u = .onSc α ∧ v = .swU α t) ∨ (u = .onS α ∧ v = .swV α t) ∨ (u = .swU α t ∧ v = .swV α t) ∨ (dormant α t ∧ u = .offSc α ∧ v = .swU α t)) ∨

    (∃ (α : Fin d → Bool) (z : Port n),
      (z ∈ (P α).fix1 ∧ ((isPortS z = true ∧ u = .offSc α ∧ v = .port z) ∨
                         (isPortS z = false ∧ u = .offS α ∧ v = .port z))) ∨
      (z ∈ (P α).fix0 ∧ ((isPortS z = true ∧ u = .offS α ∧ v = .portBar z) ∨
                         (isPortS z = false ∧ u = .offSc α ∧ v = .portBar z)))) ∨

    (∃ (α : Fin d → Bool) (t : Fin q) (z : Port n),
      (z ∈ (P α).sw0 t ∧ ((u = .swV α t ∧ v = .port z) ∨ (u = .swU α t ∧ v = .portBar z))) ∨
      (z ∈ (P α).sw1 t ∧ ((u = .swU α t ∧ v = .port z) ∨ (u = .swV α t ∧ v = .portBar z))))

  have hdir_bip : ∀ u v : VNode n d q, dirEdge u v →
      u ≠ v ∧ (isDNode u = false → isDNode v = false → isSNode u ≠ isSNode v) := by
    intro u v huv
    rcases huv with
      ⟨i, rfl, rfl | rfl⟩ |
      ⟨z, rfl, rfl⟩ |
      ⟨α, i, ⟨_, rfl, rfl | rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ |
      ⟨α, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨α, t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩ |
      ⟨α, z, ⟨_, ⟨hS, rfl, rfl⟩ | ⟨hS, rfl, rfl⟩⟩ | ⟨_, ⟨hS, rfl, rfl⟩ | ⟨hS, rfl, rfl⟩⟩⟩ |
      ⟨α, t, z, ⟨hz0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hz1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
    · exact ⟨by simp, by simp [isDNode]⟩
    · exact ⟨by simp, by simp [isDNode]⟩
    · exact ⟨by simp, fun _ _ => by simp [isSNode]⟩
    · exact ⟨by simp, by simp [isDNode]⟩
    · exact ⟨by simp, by simp [isDNode]⟩
    · exact ⟨by simp, by simp [isSNode]⟩
    · exact ⟨by simp, by simp [isSNode]⟩
    · exact ⟨by simp, by simp [isSNode]⟩
    · exact ⟨by simp, by simp [isSNode]⟩
    · exact ⟨by simp, by simp [isSNode]⟩
    · exact ⟨by simp, by simp [isSNode]⟩
    · exact ⟨by simp, by simp [isSNode]⟩
    · exact ⟨by simp, by simp [isSNode]⟩
    · exact ⟨by simp, fun _ _ => by simp [isSNode, hS]⟩
    · exact ⟨by simp, fun _ _ => by simp [isSNode, hS]⟩
    · exact ⟨by simp, fun _ _ => by simp [isSNode, hS]⟩
    · exact ⟨by simp, fun _ _ => by simp [isSNode, hS]⟩
    · have hS := (P α).sw0_shore t z hz0
      exact ⟨by simp, fun _ _ => by simp [isSNode, hS]⟩
    · have hS := (P α).sw0_shore t z hz0
      exact ⟨by simp, fun _ _ => by simp [isSNode, hS]⟩
    · have hS := (P α).sw1_shore t z hz1
      exact ⟨by simp, fun _ _ => by simp [isSNode, hS]⟩
    · have hS := (P α).sw1_shore t z hz1
      exact ⟨by simp, fun _ _ => by simp [isSNode, hS]⟩

  let OPT : ℕ := 2 * d * Wsel + Fintype.card (Port n) + (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2)
  let covN (C : Finset (VNode n d q)) : Prop := ∀ u v, dirEdge u v → u ∈ C ∨ v ∈ C

  let selBlock (i : Fin d) : Finset (VNode n d q) := {.sel i, .negS i, .negSc i}
  let portBlock (z : Port n) : Finset (VNode n d q) := {.port z, .portBar z}
  let pieceBlock (α : Fin d → Bool) : Finset (VNode n d q) :=
    {.offS α, .offSc α, .onS α, .onSc α} ∪
    (Finset.univ.image (fun t : Fin q => VNode.swU α t)) ∪
    (Finset.univ.image (fun t : Fin q => VNode.swV α t))
  have hsum_decomp : ∀ C : Finset (VNode n d q),
      C.sum wtNode =
        (∑ i : Fin d, (C ∩ selBlock i).sum wtNode) +
        (∑ z : Port n, (C ∩ portBlock z).sum wtNode) +
        (∑ α : Fin d → Bool, (C ∩ pieceBlock α).sum wtNode) := by
    intro C
    let A1 : Finset (VNode n d q) := Finset.univ.biUnion selBlock
    let A2 : Finset (VNode n d q) := Finset.univ.biUnion portBlock
    let A3 : Finset (VNode n d q) := Finset.univ.biUnion pieceBlock
    have huniv : (Finset.univ : Finset (VNode n d q)) = A1 ∪ A2 ∪ A3 := by
      ext v; simp only [Finset.mem_univ, Finset.mem_union, A1, A2, A3, Finset.mem_biUnion,
        selBlock, portBlock, pieceBlock, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        true_and, true_iff]
      cases v with
      | sel i => left; left; exact ⟨i, Or.inl rfl⟩
      | negS i => left; left; exact ⟨i, Or.inr (Or.inl rfl)⟩
      | negSc i => left; left; exact ⟨i, Or.inr (Or.inr rfl)⟩
      | port z => left; right; exact ⟨z, Or.inl rfl⟩
      | portBar z => left; right; exact ⟨z, Or.inr rfl⟩
      | offS α => right; exact ⟨α, Or.inl (Or.inl (Or.inl rfl))⟩
      | offSc α => right; exact ⟨α, Or.inl (Or.inl (Or.inr (Or.inl rfl)))⟩
      | onS α => right; exact ⟨α, Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))⟩
      | onSc α => right; exact ⟨α, Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))⟩
      | swU α t => right; exact ⟨α, Or.inl (Or.inr ⟨t, rfl⟩)⟩
      | swV α t => right; exact ⟨α, Or.inr ⟨t, rfl⟩⟩
    have hd12 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [A1, A2, selBlock, portBlock, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with ⟨_, rfl | rfl | rfl⟩ <;> rcases h2 with ⟨_, h | h⟩ <;> cases h
    have hd12_3 : Disjoint (A1 ∪ A2) A3 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [A1, A2, A3, selBlock, portBlock, pieceBlock, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl | rfl⟩ <;>
        rcases h2 with ⟨_, ((h | h | h | h) | ⟨_, h⟩) | ⟨_, h⟩⟩ <;> cases h
    have hCeq : C = (C ∩ A1) ∪ (C ∩ A2) ∪ (C ∩ A3) := by
      calc C = C ∩ Finset.univ := (Finset.inter_univ C).symm
        _ = C ∩ (A1 ∪ A2 ∪ A3) := by rw [huniv]
        _ = (C ∩ A1) ∪ (C ∩ A2) ∪ (C ∩ A3) := by
            ext v; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    have hdisj_sel : ∀ i1 ∈ (Finset.univ : Finset (Fin d)), ∀ i2 ∈ (Finset.univ : Finset (Fin d)),
        i1 ≠ i2 → Disjoint (C ∩ selBlock i1) (C ∩ selBlock i2) := by
      intro i1 _ i2 _ hne; rw [Finset.disjoint_left]; intro v h1 h2
      have s1 := (Finset.mem_inter.mp h1).2; have s2 := (Finset.mem_inter.mp h2).2
      simp only [selBlock, Finset.mem_insert, Finset.mem_singleton] at s1 s2
      rcases s1 with rfl | rfl | rfl <;> rcases s2 with h | h | h <;> cases h <;> exact hne rfl
    have hdisj_port : ∀ z1 ∈ (Finset.univ : Finset (Port n)), ∀ z2 ∈ (Finset.univ : Finset (Port n)),
        z1 ≠ z2 → Disjoint (C ∩ portBlock z1) (C ∩ portBlock z2) := by
      intro z1 _ z2 _ hne; rw [Finset.disjoint_left]; intro v h1 h2
      have s1 := (Finset.mem_inter.mp h1).2; have s2 := (Finset.mem_inter.mp h2).2
      simp only [portBlock, Finset.mem_insert, Finset.mem_singleton] at s1 s2
      rcases s1 with rfl | rfl <;> rcases s2 with h | h <;> cases h <;> exact hne rfl
    have hdisj_piece : ∀ α1 ∈ (Finset.univ : Finset (Fin d → Bool)),
        ∀ α2 ∈ (Finset.univ : Finset (Fin d → Bool)),
        α1 ≠ α2 → Disjoint (C ∩ pieceBlock α1) (C ∩ pieceBlock α2) := by
      intro α1 _ α2 _ hne; rw [Finset.disjoint_left]; intro v h1 h2
      have s1 := (Finset.mem_inter.mp h1).2; have s2 := (Finset.mem_inter.mp h2).2
      simp only [pieceBlock, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at s1 s2
      rcases s1 with ((rfl | rfl | rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;>
        rcases s2 with ((h | h | h | h) | ⟨_, h⟩) | ⟨_, h⟩ <;> cases h <;> exact hne rfl
    have hCA1 : C ∩ A1 = Finset.univ.biUnion (fun i : Fin d => C ∩ selBlock i) := by
      ext v; simp [A1]
    have hCA2 : C ∩ A2 = Finset.univ.biUnion (fun z : Port n => C ∩ portBlock z) := by
      ext v; simp [A2]
    have hCA3 : C ∩ A3 = Finset.univ.biUnion (fun α : Fin d → Bool => C ∩ pieceBlock α) := by
      ext v; simp [A3]
    conv_lhs => rw [hCeq]
    rw [Finset.sum_union (hd12_3.mono (Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
          (Finset.inter_subset_right.trans Finset.subset_union_right)) Finset.inter_subset_right),
        Finset.sum_union (hd12.mono Finset.inter_subset_right Finset.inter_subset_right),
        hCA1, hCA2, hCA3,
        Finset.sum_biUnion hdisj_sel, Finset.sum_biUnion hdisj_port, Finset.sum_biUnion hdisj_piece]

  have hsel_lb : ∀ C : Finset (VNode n d q), covN C → ∀ i : Fin d,
      2 * Wsel ≤ (C ∩ selBlock i).sum wtNode ∧
      ((C ∩ selBlock i).sum wtNode = 2 * Wsel ↔
        ((.sel i ∈ C ∧ .negS i ∉ C ∧ .negSc i ∉ C) ∨
         (.sel i ∉ C ∧ .negS i ∈ C ∧ .negSc i ∈ C))) := by
    intro C hC i
    have h1 : VNode.sel i ∈ C ∨ VNode.negS i ∈ C := hC _ _ (Or.inl ⟨i, rfl, Or.inl rfl⟩)
    have h2 : VNode.sel i ∈ C ∨ VNode.negSc i ∈ C := hC _ _ (Or.inl ⟨i, rfl, Or.inr rfl⟩)
    have hsum : (C ∩ selBlock i).sum wtNode =
        (if VNode.sel i ∈ C then 2 * Wsel else 0) +
        (if VNode.negS i ∈ C then Wsel else 0) +
        (if VNode.negSc i ∈ C then Wsel else 0) := by
      have hne1 : (VNode.sel i : VNode n d q) ∉ ({VNode.negS i, VNode.negSc i} : Finset _) := by simp
      have hne2 : (VNode.negS i : VNode n d q) ∉ ({VNode.negSc i} : Finset _) := by simp
      have hfilt : (C ∩ selBlock i) = (selBlock i).filter (· ∈ C) := by
        ext v; simp [and_comm]
      rw [hfilt, Finset.sum_filter]
      simp only [selBlock, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton, wtNode]
      ring
    rw [hsum]
    by_cases hs : VNode.sel i ∈ C <;> by_cases hns : VNode.negS i ∈ C <;> by_cases hnsc : VNode.negSc i ∈ C <;>
      simp [hs, hns, hnsc] at h1 h2 ⊢ <;> omega
  have hport_lb : ∀ C : Finset (VNode n d q), covN C → ∀ z : Port n,
      1 ≤ (C ∩ portBlock z).sum wtNode ∧
      ((C ∩ portBlock z).sum wtNode = 1 ↔ (VNode.portBar z ∈ C ↔ VNode.port z ∉ C)) := by
    intro C hC z
    have h1 : VNode.port z ∈ C ∨ VNode.portBar z ∈ C := hC _ _ (Or.inr (Or.inl ⟨z, rfl, rfl⟩))
    have hsum : (C ∩ portBlock z).sum wtNode =
        (if VNode.port z ∈ C then 1 else 0) + (if VNode.portBar z ∈ C then 1 else 0) := by
      have hfilt : (C ∩ portBlock z) = (portBlock z).filter (· ∈ C) := by ext v; simp [and_comm]
      have hne : (VNode.port z : VNode n d q) ≠ VNode.portBar z := by intro h; cases h
      rw [hfilt, Finset.sum_filter]
      simp only [portBlock, Finset.sum_pair hne, wtNode]
    rw [hsum]
    by_cases hp : VNode.port z ∈ C <;> by_cases hpb : VNode.portBar z ∈ C <;>
      simp [hp, hpb] at h1 ⊢ <;> omega

  have hpiece_sum : ∀ (C : Finset (VNode n d q)) (α : Fin d → Bool),
      (C ∩ pieceBlock α).sum wtNode =
        (if VNode.offS α ∈ C then q + 2 else 0) +
        (if VNode.offSc α ∈ C then q + 2 else 0) +
        (if VNode.onS α ∈ C then q + 1 else 0) +
        (if VNode.onSc α ∈ C then q + 1 else 0) +
        (∑ t : Fin q, ((if VNode.swU α t ∈ C then 1 else 0) + (if VNode.swV α t ∈ C then 1 else 0))) := by
    intro C α
    have hfilt : C ∩ pieceBlock α = (pieceBlock α).filter (· ∈ C) := by ext v; simp [and_comm]
    rw [hfilt, Finset.sum_filter]
    let B0 : Finset (VNode n d q) := {.offS α, .offSc α, .onS α, .onSc α}
    let BU : Finset (VNode n d q) := Finset.univ.image (fun t : Fin q => VNode.swU α t)
    let BV : Finset (VNode n d q) := Finset.univ.image (fun t : Fin q => VNode.swV α t)
    have hd0U : Disjoint B0 BU := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [B0, BU, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with ⟨_, h⟩ <;> cases h
    have hd0U_V : Disjoint (B0 ∪ BU) BV := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [B0, BU, BV, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with (rfl | rfl | rfl | rfl) | ⟨_, rfl⟩ <;> rcases h2 with ⟨_, h⟩ <;> cases h
    change (B0 ∪ BU ∪ BV).sum _ = _
    rw [Finset.sum_union hd0U_V, Finset.sum_union hd0U]
    have hB0 : B0.sum (fun x => if x ∈ C then wtNode x else 0) =
        (if VNode.offS α ∈ C then q + 2 else 0) + (if VNode.offSc α ∈ C then q + 2 else 0) +
        (if VNode.onS α ∈ C then q + 1 else 0) + (if VNode.onSc α ∈ C then q + 1 else 0) := by
      have hne1 : (VNode.offS α : VNode n d q) ∉ ({VNode.offSc α, VNode.onS α, VNode.onSc α} : Finset _) := by simp
      have hne2 : (VNode.offSc α : VNode n d q) ∉ ({VNode.onS α, VNode.onSc α} : Finset _) := by simp
      have hne3 : (VNode.onS α : VNode n d q) ∉ ({VNode.onSc α} : Finset _) := by simp
      simp only [B0, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
        Finset.sum_singleton, wtNode]
      ring
    have hBU : BU.sum (fun x => if x ∈ C then wtNode x else 0) =
        ∑ t : Fin q, if VNode.swU α t ∈ C then 1 else 0 := by
      rw [Finset.sum_image (fun t1 _ t2 _ h => by cases h; rfl)]
    have hBV : BV.sum (fun x => if x ∈ C then wtNode x else 0) =
        ∑ t : Fin q, if VNode.swV α t ∈ C then 1 else 0 := by
      rw [Finset.sum_image (fun t1 _ t2 _ h => by cases h; rfl)]
    rw [hB0, hBU, hBV, Finset.sum_add_distrib]
    ring

  have hpiece_lb : ∀ C : Finset (VNode n d q), covN C → ∀ α : Fin d → Bool,
      (3 * q + 2 ≤ (C ∩ pieceBlock α).sum wtNode) ∧
      ((C ∩ pieceBlock α).sum wtNode = 3 * q + 2 ↔
        (VNode.offS α ∉ C ∧ VNode.offSc α ∉ C ∧ VNode.onS α ∈ C ∧ VNode.onSc α ∈ C ∧
         ∀ t : Fin q, (VNode.swU α t ∈ C ∧ VNode.swV α t ∉ C) ∨ (VNode.swU α t ∉ C ∧ VNode.swV α t ∈ C))) ∧
      (VNode.offS α ∈ C → VNode.offSc α ∈ C →
        4 * q + 4 ≤ (C ∩ pieceBlock α).sum wtNode ∧
        ((C ∩ pieceBlock α).sum wtNode = 4 * q + 4 ↔
          (VNode.onS α ∉ C ∧ VNode.onSc α ∉ C ∧ ∀ t : Fin q, VNode.swU α t ∈ C ∧ VNode.swV α t ∈ C))) := by
    intro C hC α
    have he1 : VNode.offS α ∈ C ∨ VNode.onSc α ∈ C :=
      hC _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, Or.inl ⟨rfl, rfl⟩⟩))))
    have he2 : VNode.offSc α ∈ C ∨ VNode.onS α ∈ C :=
      hC _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, Or.inr ⟨rfl, rfl⟩⟩))))
    have hsw_edge : ∀ t : Fin q, VNode.swU α t ∈ C ∨ VNode.swV α t ∈ C := fun t =>
      hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, t, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)))))
    have honSc_swU : ∀ t : Fin q, VNode.onSc α ∈ C ∨ VNode.swU α t ∈ C := fun t =>
      hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, t, Or.inl ⟨rfl, rfl⟩⟩)))))
    have honS_swV : ∀ t : Fin q, VNode.onS α ∈ C ∨ VNode.swV α t ∈ C := fun t =>
      hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, t, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)))))
    let swSum := ∑ t : Fin q, ((if VNode.swU α t ∈ C then 1 else 0) + (if VNode.swV α t ∈ C then 1 else 0))
    have hsw_ge_q : q ≤ swSum := by
      have hterm : ∀ t : Fin q, 1 ≤ (if VNode.swU α t ∈ C then 1 else 0) + (if VNode.swV α t ∈ C then 1 else 0) := by
        intro t; rcases hsw_edge t with h | h <;> simp [h]
      calc q = ∑ _t : Fin q, 1 := by simp
        _ ≤ swSum := Finset.sum_le_sum (fun t _ => hterm t)
    have hsw_eq_q : swSum = q ↔ ∀ t : Fin q,
        (VNode.swU α t ∈ C ∧ VNode.swV α t ∉ C) ∨ (VNode.swU α t ∉ C ∧ VNode.swV α t ∈ C) := by
      have hterm : ∀ t : Fin q, 1 ≤ (if VNode.swU α t ∈ C then 1 else 0) + (if VNode.swV α t ∈ C then 1 else 0) := by
        intro t; rcases hsw_edge t with h | h <;> simp [h]
      constructor
      · intro hEq t
        have h1 : (if VNode.swU α t ∈ C then 1 else 0) + (if VNode.swV α t ∈ C then 1 else 0) = 1 := by
          by_contra hne
          have hge2 : 2 ≤ (if VNode.swU α t ∈ C then 1 else 0) + (if VNode.swV α t ∈ C then 1 else 0) := by
            have := hterm t; omega
          have hlt : q < swSum := by
            calc q = ∑ _t' : Fin q, 1 := by simp
              _ < swSum := Finset.sum_lt_sum (fun t' _ => hterm t') ⟨t, Finset.mem_univ t, by omega⟩
          omega
        by_cases hu : VNode.swU α t ∈ C <;> by_cases hv : VNode.swV α t ∈ C <;> simp [hu, hv] at h1 ⊢
      · intro hall
        calc swSum = ∑ _t : Fin q, 1 := Finset.sum_congr rfl (fun t _ => by
              rcases hall t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
          _ = q := by simp
    have hsw_2q : VNode.onS α ∉ C → VNode.onSc α ∉ C → swSum = 2 * q := by
      intro hns hnsc
      have hall : ∀ t : Fin q, VNode.swU α t ∈ C ∧ VNode.swV α t ∈ C := fun t =>
        ⟨(honSc_swU t).resolve_left hnsc, (honS_swV t).resolve_left hns⟩
      calc swSum = ∑ _t : Fin q, 2 := Finset.sum_congr rfl (fun t _ => by simp [(hall t).1, (hall t).2])
        _ = 2 * q := by simp [mul_comm]
    rw [hpiece_sum C α]
    change (3 * q + 2 ≤ _ + swSum) ∧ (_ + swSum = 3 * q + 2 ↔ _) ∧ _
    refine ⟨?_, ?_, ?_⟩
    · by_cases hf1 : VNode.offS α ∈ C <;> by_cases hf2 : VNode.offSc α ∈ C <;>
        by_cases hn1 : VNode.onS α ∈ C <;> by_cases hn2 : VNode.onSc α ∈ C <;>
        simp [hf1, hf2, hn1, hn2] at he1 he2 ⊢
      · omega
      · omega
      · omega
      · have := hsw_2q hn1 hn2; omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · constructor
      · intro hEq
        by_cases hf1 : VNode.offS α ∈ C <;> by_cases hf2 : VNode.offSc α ∈ C <;>
          by_cases hn1 : VNode.onS α ∈ C <;> by_cases hn2 : VNode.onSc α ∈ C <;>
          simp [hf1, hf2, hn1, hn2] at he1 he2 hEq ⊢
        · omega
        · omega
        · omega
        · have := hsw_2q hn1 hn2; omega
        · omega
        · omega
        · omega
        · omega
        · exact hsw_eq_q.mp (by omega)
      · rintro ⟨hf1, hf2, hn1, hn2, hsw⟩
        simp [hf1, hf2, hn1, hn2, hsw_eq_q.mpr hsw]; omega
    · intro hf1 hf2
      refine ⟨?_, ?_⟩
      · by_cases hn1 : VNode.onS α ∈ C <;> by_cases hn2 : VNode.onSc α ∈ C <;>
          simp [hf1, hf2, hn1, hn2]
        · omega
        · omega
        · omega
        · have := hsw_2q hn1 hn2; omega
      · constructor
        · intro hEq
          by_cases hn1 : VNode.onS α ∈ C <;> by_cases hn2 : VNode.onSc α ∈ C <;>
            simp [hf1, hf2, hn1, hn2] at hEq ⊢
          · omega
          · omega
          · omega
          · intro t
            exact ⟨(honSc_swU t).resolve_left hn2, (honS_swV t).resolve_left hn1⟩
        · rintro ⟨hn1, hn2, hall⟩
          have h2q := hsw_2q hn1 hn2
          dsimp only [swSum] at h2q
          simp [hf1, hf2, hn1, hn2, h2q]; omega

  have hglobal_lb : ∀ C : Finset (VNode n d q), covN C → OPT ≤ C.sum wtNode := by
    intro C hC
    rw [hsum_decomp C]
    have hport_sum : Fintype.card (Port n) ≤ ∑ z : Port n, (C ∩ portBlock z).sum wtNode := by
      calc Fintype.card (Port n) = ∑ _z : Port n, 1 := by simp
        _ ≤ ∑ z : Port n, (C ∩ portBlock z).sum wtNode :=
            Finset.sum_le_sum (fun z _ => (hport_lb C hC z).1)
    by_cases hclean : ∀ i : Fin d, (C ∩ selBlock i).sum wtNode = 2 * Wsel
    · have hsel_sum : (∑ i : Fin d, (C ∩ selBlock i).sum wtNode) = 2 * d * Wsel := by
        rw [Finset.sum_congr rfl (fun i _ => hclean i), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]; ring
      let αC : Fin d → Bool := fun i => decide (VNode.sel i ∈ C)
      have hαC_spec : ∀ i : Fin d,
          (αC i = true → VNode.sel i ∈ C ∧ VNode.negS i ∉ C ∧ VNode.negSc i ∉ C) ∧
          (αC i = false → VNode.sel i ∉ C ∧ VNode.negS i ∈ C ∧ VNode.negSc i ∈ C) := by
        intro i
        rcases (hsel_lb C hC i).2.mp (hclean i) with h | h
        · exact ⟨fun _ => h, fun hf => by simp [αC, h.1] at hf⟩
        · exact ⟨fun ht => by simp [αC, h.1] at ht, fun _ => h⟩
      have hinact : ∀ α : Fin d → Bool, α ≠ αC →
          VNode.offS α ∈ C ∧ VNode.offSc α ∈ C := by
        intro α hne
        have hex : ∃ i : Fin d, α i ≠ αC i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨i, hi⟩ := hex
        cases hαi : α i
        · have hCi : αC i = true := by
            cases hc : αC i
            · exact (hi (hαi.trans hc.symm)).elim
            · rfl
          have hnotS := (hαC_spec i).1 hCi
          exact ⟨(hC _ _ (Or.inr (Or.inr (Or.inl ⟨α, i, Or.inr ⟨hαi, Or.inl ⟨rfl, rfl⟩⟩⟩)))).resolve_left hnotS.2.2,
                 (hC _ _ (Or.inr (Or.inr (Or.inl ⟨α, i, Or.inr ⟨hαi, Or.inr ⟨rfl, rfl⟩⟩⟩)))).resolve_left hnotS.2.1⟩
        · have hCi : αC i = false := by
            cases hc : αC i
            · rfl
            · exact (hi (hαi.trans hc.symm)).elim
          have hnotSel := (hαC_spec i).2 hCi
          exact ⟨(hC _ _ (Or.inr (Or.inr (Or.inl ⟨α, i, Or.inl ⟨hαi, rfl, Or.inl rfl⟩⟩)))).resolve_left hnotSel.1,
                 (hC _ _ (Or.inr (Or.inr (Or.inl ⟨α, i, Or.inl ⟨hαi, rfl, Or.inr rfl⟩⟩)))).resolve_left hnotSel.1⟩
      have hpiece_tot : (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2) ≤
          ∑ α : Fin d → Bool, (C ∩ pieceBlock α).sum wtNode := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ αC)]
        have h1 := (hpiece_lb C hC αC).1
        have h2 : (2 ^ d - 1) * (4 * q + 4) ≤
            ∑ α ∈ Finset.univ.erase αC, (C ∩ pieceBlock α).sum wtNode := by
          have hcard : (Finset.univ.erase αC).card = 2 ^ d - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
            simp
          calc (2 ^ d - 1) * (4 * q + 4)
              = ∑ _α ∈ Finset.univ.erase αC, (4 * q + 4) := by rw [Finset.sum_const, hcard, smul_eq_mul]
            _ ≤ ∑ α ∈ Finset.univ.erase αC, (C ∩ pieceBlock α).sum wtNode := by
                apply Finset.sum_le_sum
                intro α hα
                have hne : α ≠ αC := (Finset.mem_erase.mp hα).1
                have hoff := hinact α hne
                exact ((hpiece_lb C hC α).2.2 hoff.1 hoff.2).1
        omega
      rw [hsel_sum]
      dsimp only [OPT]
      omega
    ·
      push Not at hclean
      obtain ⟨i0, hi0⟩ := hclean
      have hi0_ge : 3 * Wsel ≤ (C ∩ selBlock i0).sum wtNode := by
        have hlb := (hsel_lb C hC i0).1
        have h1 : VNode.sel i0 ∈ C ∨ VNode.negS i0 ∈ C := hC _ _ (Or.inl ⟨i0, rfl, Or.inl rfl⟩)
        have h2 : VNode.sel i0 ∈ C ∨ VNode.negSc i0 ∈ C := hC _ _ (Or.inl ⟨i0, rfl, Or.inr rfl⟩)
        have hsum : (C ∩ selBlock i0).sum wtNode =
            (if VNode.sel i0 ∈ C then 2 * Wsel else 0) +
            (if VNode.negS i0 ∈ C then Wsel else 0) +
            (if VNode.negSc i0 ∈ C then Wsel else 0) := by
          have hne1 : (VNode.sel i0 : VNode n d q) ∉ ({VNode.negS i0, VNode.negSc i0} : Finset _) := by simp
          have hne2 : (VNode.negS i0 : VNode n d q) ∉ ({VNode.negSc i0} : Finset _) := by simp
          have hfilt : (C ∩ selBlock i0) = (selBlock i0).filter (· ∈ C) := by ext v; simp [and_comm]
          rw [hfilt, Finset.sum_filter]
          simp only [selBlock, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton, wtNode]
          ring
        rw [hsum] at hi0 ⊢
        by_cases hs : VNode.sel i0 ∈ C <;> by_cases hns : VNode.negS i0 ∈ C <;> by_cases hnsc : VNode.negSc i0 ∈ C <;>
          simp [hs, hns, hnsc] at h1 h2 hi0 ⊢ <;> omega
      have hsel_sum : 2 * d * Wsel + Wsel ≤ ∑ i : Fin d, (C ∩ selBlock i).sum wtNode := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hrest : (d - 1) * (2 * Wsel) ≤ ∑ i ∈ Finset.univ.erase i0, (C ∩ selBlock i).sum wtNode := by
          have hcard : (Finset.univ.erase i0).card = d - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          calc (d - 1) * (2 * Wsel)
              = ∑ _i ∈ Finset.univ.erase i0, 2 * Wsel := by rw [Finset.sum_const, hcard, smul_eq_mul]
            _ ≤ ∑ i ∈ Finset.univ.erase i0, (C ∩ selBlock i).sum wtNode :=
                Finset.sum_le_sum (fun i _ => (hsel_lb C hC i).1)
        have hdpos : 1 ≤ d := Fin.pos i0
        have : 2 * d * Wsel = (d - 1) * (2 * Wsel) + 2 * Wsel := by
          cases d with | zero => omega | succ d' => simp; ring
        omega
      have hpiece_sum_lb : 2 ^ d * (3 * q + 2) ≤ ∑ α : Fin d → Bool, (C ∩ pieceBlock α).sum wtNode := by
        calc 2 ^ d * (3 * q + 2)
            = ∑ _α : Fin d → Bool, (3 * q + 2) := by simp [smul_eq_mul]
          _ ≤ ∑ α : Fin d → Bool, (C ∩ pieceBlock α).sum wtNode :=
              Finset.sum_le_sum (fun α _ => (hpiece_lb C hC α).1)
      have hWbig : (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2) ≤ Wsel + 2 ^ d * (3 * q + 2) := by
        have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
        dsimp only [Wsel]
        have : (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2) + (q + 2) = 2 ^ d * (4 * q + 4) := by
          have h1 : (2 ^ d - 1) + 1 = 2 ^ d := Nat.sub_add_cancel h2d
          calc (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2) + (q + 2)
              = (2 ^ d - 1) * (4 * q + 4) + 1 * (4 * q + 4) := by ring
            _ = ((2 ^ d - 1) + 1) * (4 * q + 4) := by rw [← add_mul]
            _ = 2 ^ d * (4 * q + 4) := by rw [h1]
        have h2 : 2 ^ d * (4 * q + 4) = 2 ^ d * (q + 2) + 2 ^ d * (3 * q + 2) := by ring
        omega
      dsimp only [OPT]
      omega

  let canCov (α : Fin d → Bool) (y : Fin q → Bool) : Finset (VNode n d q) :=
    let X := permPortSet ((P α).eval y)
    Finset.univ.filter fun v =>
      match v with
      | .sel i => α i = true
      | .negS i => α i = false
      | .negSc i => α i = false
      | .port z => z ∈ X
      | .portBar z => z ∉ X
      | .offS α' => α' ≠ α
      | .offSc α' => α' ≠ α
      | .onS α' => α' = α
      | .onSc α' => α' = α
      | .swU α' t => α' ≠ α ∨ y t = false
      | .swV α' t => α' ≠ α ∨ y t = true
  have hcan_ok : ∀ (α : Fin d → Bool) (y : Fin q → Bool),
      (∀ t, dormant α t → y t = false) →
      covN (canCov α y) ∧ (canCov α y).sum wtNode = OPT ∧
      ∀ z : Port n, (z ∈ permPortSet ((P α).eval y) ↔ VNode.port z ∈ canCov α y) := by
    intro α y hy
    let C := canCov α y
    let X := permPortSet ((P α).eval y)
    refine ⟨?_, ?_, fun z => by simp [C, canCov, X]⟩
    · intro u v huv
      rcases huv with
        ⟨i, rfl, rfl | rfl⟩ |
        ⟨z, rfl, rfl⟩ |
        ⟨α', i, ⟨hαi, rfl, rfl | rfl⟩ | ⟨hαi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ |
        ⟨α', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨α', t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hdormant, rfl, rfl⟩⟩ |
        ⟨α', z, ⟨hz1, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩ | ⟨hz0, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩⟩ |
        ⟨α', t, z, ⟨hz0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hz1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
      · cases h : α i <;> simp [C, canCov, h]
      · cases h : α i <;> simp [C, canCov, h]
      · by_cases hz : z ∈ X <;> simp [C, canCov, X, hz]
      · by_cases heq : α' = α
        · subst heq; simp [C, canCov, hαi]
        · simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst heq; simp [C, canCov, hαi]
        · simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst heq; simp [C, canCov, hαi]
        · simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst heq; simp [C, canCov, hαi]
        · simp [C, canCov, heq]
      · by_cases heq : α' = α <;> simp [C, canCov, heq]
      · by_cases heq : α' = α <;> simp [C, canCov, heq]
      · by_cases heq : α' = α <;> simp [C, canCov, heq]
      · by_cases heq : α' = α <;> simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst heq; cases hy : y t <;> simp [C, canCov, hy]
        · simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'; right; simp [C, canCov, hy _ hdormant]
        · simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'; right; simp only [C, canCov, X, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ((P α).eval_spec y z).1.mpr (Or.inl hz1)
        · left; simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'; right; simp only [C, canCov, X, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ((P α).eval_spec y z).1.mpr (Or.inl hz1)
        · left; simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'; right; simp only [C, canCov, X, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ((P α).eval_spec y z).2.mpr (Or.inl hz0)
        · left; simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'; right; simp only [C, canCov, X, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ((P α).eval_spec y z).2.mpr (Or.inl hz0)
        · left; simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'
          cases hy : y t
          · right; simp only [C, canCov, X, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ((P α).eval_spec y z).1.mpr (Or.inr ⟨t, Or.inl ⟨hy, hz0⟩⟩)
          · left; simp [C, canCov, hy]
        · left; simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'
          cases hy : y t
          · left; simp [C, canCov, hy]
          · right; simp only [C, canCov, X, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ((P α).eval_spec y z).2.mpr (Or.inr ⟨t, Or.inl ⟨hy, hz0⟩⟩)
        · left; simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'
          cases hy : y t
          · left; simp [C, canCov, hy]
          · right; simp only [C, canCov, X, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ((P α).eval_spec y z).1.mpr (Or.inr ⟨t, Or.inr ⟨hy, hz1⟩⟩)
        · left; simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'
          cases hy : y t
          · right; simp only [C, canCov, X, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ((P α).eval_spec y z).2.mpr (Or.inr ⟨t, Or.inr ⟨hy, hz1⟩⟩)
          · left; simp [C, canCov, hy]
        · left; simp [C, canCov, heq]
    · rw [hsum_decomp C]
      have hs1 : (∑ i : Fin d, (C ∩ selBlock i).sum wtNode) = 2 * d * Wsel := by
        have hterm : ∀ i : Fin d, (C ∩ selBlock i).sum wtNode = 2 * Wsel := by
          intro i
          have hne1 : (VNode.sel i : VNode n d q) ∉ ({VNode.negS i, VNode.negSc i} : Finset _) := by simp
          have hne2 : (VNode.negS i : VNode n d q) ∉ ({VNode.negSc i} : Finset _) := by simp
          have hfilt : (C ∩ selBlock i) = (selBlock i).filter (· ∈ C) := by ext v; simp [and_comm]
          rw [hfilt, Finset.sum_filter]
          simp only [selBlock, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton, wtNode]
          cases h : α i <;> simp [C, canCov, h] <;> omega
        rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]; ring
      have hs2 : (∑ z : Port n, (C ∩ portBlock z).sum wtNode) = Fintype.card (Port n) := by
        have hterm : ∀ z : Port n, (C ∩ portBlock z).sum wtNode = 1 := by
          intro z
          have hfilt : (C ∩ portBlock z) = (portBlock z).filter (· ∈ C) := by ext v; simp [and_comm]
          have hne : (VNode.port z : VNode n d q) ≠ VNode.portBar z := by intro h; cases h
          rw [hfilt, Finset.sum_filter]
          by_cases hz : z ∈ X <;> simp [portBlock, Finset.sum_pair hne, wtNode, C, canCov, X, hz]
        rw [Finset.sum_congr rfl (fun z _ => hterm z), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      have hs3 : (∑ α' : Fin d → Bool, (C ∩ pieceBlock α').sum wtNode) =
          (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
        have hact : (C ∩ pieceBlock α).sum wtNode = 3 * q + 2 := by
          rw [hpiece_sum C α]
          have hsw : (∑ t : Fin q, ((if VNode.swU α t ∈ C then 1 else 0) + (if VNode.swV α t ∈ C then 1 else 0))) = q := by
            calc _ = ∑ _t : Fin q, 1 := Finset.sum_congr rfl (fun t _ => by
                  cases hy : y t <;> simp [C, canCov, hy])
              _ = q := by simp
          rw [hsw]
          simp [C, canCov]; omega
        have hinact : ∀ α' ∈ Finset.univ.erase α, (C ∩ pieceBlock α').sum wtNode = 4 * q + 4 := by
          intro α' hα'
          have hne : α' ≠ α := (Finset.mem_erase.mp hα').1
          rw [hpiece_sum C α']
          have hsw : (∑ t : Fin q, ((if VNode.swU α' t ∈ C then 1 else 0) + (if VNode.swV α' t ∈ C then 1 else 0))) = 2 * q := by
            calc _ = ∑ _t : Fin q, 2 := Finset.sum_congr rfl (fun t _ => by simp [C, canCov, hne])
              _ = 2 * q := by simp [mul_comm]
          rw [hsw]
          simp [C, canCov, hne]; omega
        have hcard : (Finset.univ.erase α).card = 2 ^ d - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; simp
        rw [hact, Finset.sum_congr rfl hinact, Finset.sum_const, hcard, smul_eq_mul, add_comm]
      rw [hs1, hs2, hs3]
      dsimp only [OPT]; ring

  have hopt_legal : ∀ C : Finset (VNode n d q), covN C → C.sum wtNode = OPT →
      ∃ α y, (∀ t, dormant α t → y t = false) ∧ C = canCov α y := by
    intro C hC hsumOPT

    have hclean : ∀ i : Fin d, (C ∩ selBlock i).sum wtNode = 2 * Wsel := by
      by_contra hnot
      push Not at hnot
      obtain ⟨i0, hi0⟩ := hnot
      have hi0_ge : 3 * Wsel ≤ (C ∩ selBlock i0).sum wtNode := by
        have h1 : VNode.sel i0 ∈ C ∨ VNode.negS i0 ∈ C := hC _ _ (Or.inl ⟨i0, rfl, Or.inl rfl⟩)
        have h2 : VNode.sel i0 ∈ C ∨ VNode.negSc i0 ∈ C := hC _ _ (Or.inl ⟨i0, rfl, Or.inr rfl⟩)
        have hsum : (C ∩ selBlock i0).sum wtNode =
            (if VNode.sel i0 ∈ C then 2 * Wsel else 0) +
            (if VNode.negS i0 ∈ C then Wsel else 0) +
            (if VNode.negSc i0 ∈ C then Wsel else 0) := by
          have hne1 : (VNode.sel i0 : VNode n d q) ∉ ({VNode.negS i0, VNode.negSc i0} : Finset _) := by simp
          have hne2 : (VNode.negS i0 : VNode n d q) ∉ ({VNode.negSc i0} : Finset _) := by simp
          have hfilt : (C ∩ selBlock i0) = (selBlock i0).filter (· ∈ C) := by ext v; simp [and_comm]
          rw [hfilt, Finset.sum_filter]
          simp only [selBlock, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton, wtNode]
          ring
        rw [hsum] at hi0 ⊢
        by_cases hs : VNode.sel i0 ∈ C <;> by_cases hns : VNode.negS i0 ∈ C <;> by_cases hnsc : VNode.negSc i0 ∈ C <;>
          simp [hs, hns, hnsc] at h1 h2 hi0 ⊢ <;> omega
      have hsel_sum : 2 * d * Wsel + Wsel ≤ ∑ i : Fin d, (C ∩ selBlock i).sum wtNode := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hrest : (d - 1) * (2 * Wsel) ≤ ∑ i ∈ Finset.univ.erase i0, (C ∩ selBlock i).sum wtNode := by
          have hcard : (Finset.univ.erase i0).card = d - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          calc (d - 1) * (2 * Wsel)
              = ∑ _i ∈ Finset.univ.erase i0, 2 * Wsel := by rw [Finset.sum_const, hcard, smul_eq_mul]
            _ ≤ ∑ i ∈ Finset.univ.erase i0, (C ∩ selBlock i).sum wtNode :=
                Finset.sum_le_sum (fun i _ => (hsel_lb C hC i).1)
        have hdpos : 1 ≤ d := Fin.pos i0
        have : 2 * d * Wsel = (d - 1) * (2 * Wsel) + 2 * Wsel := by
          cases d with | zero => omega | succ d' => simp; ring
        omega
      have hport_sum : Fintype.card (Port n) ≤ ∑ z : Port n, (C ∩ portBlock z).sum wtNode := by
        calc Fintype.card (Port n) = ∑ _z : Port n, 1 := by simp
          _ ≤ ∑ z : Port n, (C ∩ portBlock z).sum wtNode :=
              Finset.sum_le_sum (fun z _ => (hport_lb C hC z).1)
      have hpiece_sum_lb : 2 ^ d * (3 * q + 2) ≤ ∑ α : Fin d → Bool, (C ∩ pieceBlock α).sum wtNode := by
        calc 2 ^ d * (3 * q + 2) = ∑ _α : Fin d → Bool, (3 * q + 2) := by simp [smul_eq_mul]
          _ ≤ ∑ α : Fin d → Bool, (C ∩ pieceBlock α).sum wtNode :=
              Finset.sum_le_sum (fun α _ => (hpiece_lb C hC α).1)
      have hWstrict : (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2) < Wsel + 2 ^ d * (3 * q + 2) := by
        have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
        dsimp only [Wsel]
        have : (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2) + (q + 2) = 2 ^ d * (4 * q + 4) := by
          have h1 : (2 ^ d - 1) + 1 = 2 ^ d := Nat.sub_add_cancel h2d
          calc (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2) + (q + 2)
              = (2 ^ d - 1) * (4 * q + 4) + 1 * (4 * q + 4) := by ring
            _ = ((2 ^ d - 1) + 1) * (4 * q + 4) := by rw [← add_mul]
            _ = 2 ^ d * (4 * q + 4) := by rw [h1]
        have h2 : 2 ^ d * (4 * q + 4) = 2 ^ d * (q + 2) + 2 ^ d * (3 * q + 2) := by ring
        omega
      rw [hsum_decomp C] at hsumOPT
      dsimp only [OPT] at hsumOPT
      omega
    let αC : Fin d → Bool := fun i => decide (VNode.sel i ∈ C)
    have hαC_spec : ∀ i : Fin d,
        (αC i = true → VNode.sel i ∈ C ∧ VNode.negS i ∉ C ∧ VNode.negSc i ∉ C) ∧
        (αC i = false → VNode.sel i ∉ C ∧ VNode.negS i ∈ C ∧ VNode.negSc i ∈ C) := by
      intro i
      rcases (hsel_lb C hC i).2.mp (hclean i) with h | h
      · exact ⟨fun _ => h, fun hf => by simp [αC, h.1] at hf⟩
      · exact ⟨fun ht => by simp [αC, h.1] at ht, fun _ => h⟩
    have hinact : ∀ α : Fin d → Bool, α ≠ αC → VNode.offS α ∈ C ∧ VNode.offSc α ∈ C := by
      intro α hne
      have hex : ∃ i : Fin d, α i ≠ αC i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      cases hαi : α i
      · have hCi : αC i = true := by
          cases hc : αC i
          · exact (hi (hαi.trans hc.symm)).elim
          · rfl
        have hnotS := (hαC_spec i).1 hCi
        exact ⟨(hC _ _ (Or.inr (Or.inr (Or.inl ⟨α, i, Or.inr ⟨hαi, Or.inl ⟨rfl, rfl⟩⟩⟩)))).resolve_left hnotS.2.2,
               (hC _ _ (Or.inr (Or.inr (Or.inl ⟨α, i, Or.inr ⟨hαi, Or.inr ⟨rfl, rfl⟩⟩⟩)))).resolve_left hnotS.2.1⟩
      · have hCi : αC i = false := by
          cases hc : αC i
          · rfl
          · exact (hi (hαi.trans hc.symm)).elim
        have hnotSel := (hαC_spec i).2 hCi
        exact ⟨(hC _ _ (Or.inr (Or.inr (Or.inl ⟨α, i, Or.inl ⟨hαi, rfl, Or.inl rfl⟩⟩)))).resolve_left hnotSel.1,
               (hC _ _ (Or.inr (Or.inr (Or.inl ⟨α, i, Or.inl ⟨hαi, rfl, Or.inr rfl⟩⟩)))).resolve_left hnotSel.1⟩

    have hsel_sum : (∑ i : Fin d, (C ∩ selBlock i).sum wtNode) = 2 * d * Wsel := by
      rw [Finset.sum_congr rfl (fun i _ => hclean i), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]; ring
    have hport_lb_sum : Fintype.card (Port n) ≤ ∑ z : Port n, (C ∩ portBlock z).sum wtNode := by
      calc Fintype.card (Port n) = ∑ _z : Port n, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun z _ => (hport_lb C hC z).1)
    have hinact_sum : (2 ^ d - 1) * (4 * q + 4) ≤
        ∑ α ∈ Finset.univ.erase αC, (C ∩ pieceBlock α).sum wtNode := by
      have hcard : (Finset.univ.erase αC).card = 2 ^ d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; simp
      calc (2 ^ d - 1) * (4 * q + 4)
          = ∑ _α ∈ Finset.univ.erase αC, (4 * q + 4) := by rw [Finset.sum_const, hcard, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun α hα =>
            ((hpiece_lb C hC α).2.2 (hinact α (Finset.mem_erase.mp hα).1).1
              (hinact α (Finset.mem_erase.mp hα).1).2).1)
    have hact_lb := (hpiece_lb C hC αC).1
    rw [hsum_decomp C, hsel_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ αC)] at hsumOPT
    have hport_exact : (∑ z : Port n, (C ∩ portBlock z).sum wtNode) = Fintype.card (Port n) := by
      dsimp only [OPT] at hsumOPT; omega
    have hact_exact : (C ∩ pieceBlock αC).sum wtNode = 3 * q + 2 := by
      dsimp only [OPT] at hsumOPT; omega
    have hport_bar : ∀ z : Port n, VNode.portBar z ∈ C ↔ VNode.port z ∉ C := by
      intro z
      refine (hport_lb C hC z).2.mp ?_
      by_contra hne
      have hge2 : 2 ≤ (C ∩ portBlock z).sum wtNode := by have := (hport_lb C hC z).1; omega
      have hlt : Fintype.card (Port n) < ∑ z' : Port n, (C ∩ portBlock z').sum wtNode := by
        calc Fintype.card (Port n) = ∑ _z' : Port n, 1 := by simp
          _ < _ := Finset.sum_lt_sum (fun z' _ => (hport_lb C hC z').1) ⟨z, Finset.mem_univ z, by omega⟩
      omega
    obtain ⟨hoffS, hoffSc, honS, honSc, hsw_act⟩ := (hpiece_lb C hC αC).2.1.mp hact_exact
    let yC : Fin q → Bool := fun t => decide (VNode.swV αC t ∈ C)
    have hyC_spec : ∀ t : Fin q,
        (yC t = false → VNode.swU αC t ∈ C ∧ VNode.swV αC t ∉ C) ∧
        (yC t = true → VNode.swU αC t ∉ C ∧ VNode.swV αC t ∈ C) := by
      intro t
      rcases hsw_act t with h | h
      · exact ⟨fun _ => h, fun ht => by simp [yC, h.2] at ht⟩
      · exact ⟨fun hf => by simp [yC, h.2] at hf, fun _ => h⟩
    have hport : ∀ z : Port n, z ∈ permPortSet ((P αC).eval yC) ↔ VNode.port z ∈ C := by
      intro z
      constructor
      · intro hz
        rcases ((P αC).eval_spec yC z).1.mp hz with hz1 | ⟨t, ⟨hy, hz0⟩ | ⟨hy, hz1⟩⟩
        · cases hS : isPortS z
          · exact (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨αC, z, Or.inl ⟨hz1, Or.inr ⟨hS, rfl, rfl⟩⟩⟩))))))).resolve_left hoffS
          · exact (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨αC, z, Or.inl ⟨hz1, Or.inl ⟨hS, rfl, rfl⟩⟩⟩))))))).resolve_left hoffSc
        · have hnotV := ((hyC_spec t).1 hy).2
          exact (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨αC, t, z, Or.inl ⟨hz0, Or.inl ⟨rfl, rfl⟩⟩⟩))))))).resolve_left hnotV
        · have hnotU := ((hyC_spec t).2 hy).1
          exact (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨αC, t, z, Or.inr ⟨hz1, Or.inl ⟨rfl, rfl⟩⟩⟩))))))).resolve_left hnotU
      · intro hzC
        by_contra hnot
        have hbar : VNode.portBar z ∈ C := by
          rcases ((P αC).eval_spec yC z).2.mp hnot with hz0 | ⟨t, ⟨hy, hz0⟩ | ⟨hy, hz1⟩⟩
          · cases hS : isPortS z
            · exact (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨αC, z, Or.inr ⟨hz0, Or.inr ⟨hS, rfl, rfl⟩⟩⟩))))))).resolve_left hoffSc
            · exact (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨αC, z, Or.inr ⟨hz0, Or.inl ⟨hS, rfl, rfl⟩⟩⟩))))))).resolve_left hoffS
          · have hnotU := ((hyC_spec t).2 hy).1
            exact (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨αC, t, z, Or.inl ⟨hz0, Or.inr ⟨rfl, rfl⟩⟩⟩))))))).resolve_left hnotU
          · have hnotV := ((hyC_spec t).1 hy).2
            exact (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨αC, t, z, Or.inr ⟨hz1, Or.inr ⟨rfl, rfl⟩⟩⟩))))))).resolve_left hnotV
        exact (hport_bar z).mp hbar hzC
    have hinact_exact : ∑ α ∈ Finset.univ.erase αC, (C ∩ pieceBlock α).sum wtNode =
        (2 ^ d - 1) * (4 * q + 4) := by
      rw [hport_exact, hact_exact] at hsumOPT
      dsimp only [OPT] at hsumOPT
      omega
    have hinact_each : ∀ α ≠ αC, (C ∩ pieceBlock α).sum wtNode = 4 * q + 4 := by
      intro α hne
      have term_ge : ∀ β ∈ Finset.univ.erase αC, 4 * q + 4 ≤ (C ∩ pieceBlock β).sum wtNode := by
        intro β hβ
        have hoff := hinact β (Finset.mem_erase.mp hβ).1
        exact ((hpiece_lb C hC β).2.2 hoff.1 hoff.2).1
      have hmem : α ∈ Finset.univ.erase αC := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      by_contra hne'
      have hlt := Finset.sum_lt_sum term_ge ⟨α, hmem, lt_of_le_of_ne (term_ge α hmem) (Ne.symm hne')⟩
      simpa [hinact_exact, Finset.card_erase_of_mem (Finset.mem_univ αC), smul_eq_mul] using hlt
    have hinact_full : ∀ α ≠ αC, VNode.offS α ∈ C ∧ VNode.offSc α ∈ C ∧
        VNode.onS α ∉ C ∧ VNode.onSc α ∉ C ∧ ∀ t, VNode.swU α t ∈ C ∧ VNode.swV α t ∈ C := by
      intro α hne
      have hf := hinact α hne
      exact ⟨hf.1, hf.2, ((hpiece_lb C hC α).2.2 hf.1 hf.2).2.mp (hinact_each α hne)⟩
    have hdorm : ∀ t, dormant αC t → yC t = false := by
      intro t ht
      have hu := (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨αC, t, Or.inr (Or.inr (Or.inr ⟨ht, rfl, rfl⟩))⟩)))))).resolve_left hoffSc
      cases hy : yC t
      · rfl
      · exact (((hyC_spec t).2 hy).1 hu).elim
    refine ⟨αC, yC, hdorm, ?_⟩
    ext v
    simp only [canCov, Finset.mem_filter, Finset.mem_univ, true_and]
    cases v with
    | sel i => simp [αC]
    | negS i => cases hi : αC i <;> simp [hi, (hαC_spec i).1, (hαC_spec i).2]
    | negSc i => cases hi : αC i <;> simp [hi, (hαC_spec i).1, (hαC_spec i).2]
    | port z => exact (hport z).symm
    | portBar z => exact (hport_bar z).trans (not_congr (hport z).symm)
    | offS α => by_cases heq : α = αC <;> simp [heq, hoffS, hinact]
    | offSc α => by_cases heq : α = αC <;> simp [heq, hoffSc, hinact]
    | onS α => by_cases heq : α = αC <;> simp [heq, honS, hinact_full]
    | onSc α => by_cases heq : α = αC <;> simp [heq, honSc, hinact_full]
    | swU α t =>
        by_cases heq : α = αC
        · subst α
          cases hy : yC t <;> simp [hy, (hyC_spec t).1, (hyC_spec t).2]
        · simp [heq, hinact_full α heq]
    | swV α t =>
        by_cases heq : α = αC
        · subst α
          cases hy : yC t <;> simp [hy, (hyC_spec t).1, (hyC_spec t).2]
        · simp [heq, hinact_full α heq]

  let N := Fintype.card (VNode n d q)
  let eV : VNode n d q ≃ Fin N := Fintype.equivFin (VNode n d q)
  let G : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun e => e.1 < e.2 ∧ (dirEdge (eV.symm e.1) (eV.symm e.2) ∨ dirEdge (eV.symm e.2) (eV.symm e.1))
  let w : Fin N → ℕ := fun x => wtNode (eV.symm x)
  let p : Port n → Fin N := fun z => eV (.port z)
  let D : Finset (Fin N) := Finset.univ.filter fun x => isDNode (eV.symm x) = true
  let S : Finset (Fin N) := Finset.univ.filter fun x => isSNode (eV.symm x) = true
  have hcov_iff : ∀ C : Finset (Fin N),
      (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ↔ covN (C.map eV.symm.toEmbedding) := by
    intro C
    constructor
    · intro h u v huv
      have hne : eV u ≠ eV v := fun heq => (hdir_bip u v huv).1 (eV.injective heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have he : (eV u, eV v) ∈ G := by
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact ⟨hlt, Or.inl huv⟩
        rcases h (eV u, eV v) he with h1 | h2
        · left; exact Finset.mem_map.mpr ⟨eV u, h1, Equiv.symm_apply_apply _ _⟩
        · right; exact Finset.mem_map.mpr ⟨eV v, h2, Equiv.symm_apply_apply _ _⟩
      · have he : (eV v, eV u) ∈ G := by
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact ⟨hgt, Or.inr huv⟩
        rcases h (eV v, eV u) he with h1 | h2
        · right; exact Finset.mem_map.mpr ⟨eV v, h1, Equiv.symm_apply_apply _ _⟩
        · left; exact Finset.mem_map.mpr ⟨eV u, h2, Equiv.symm_apply_apply _ _⟩
    · intro h e he
      obtain ⟨_, huv | hvu⟩ := (Finset.mem_filter.mp he).2
      · rcases h _ _ huv with h1 | h2
        · left; obtain ⟨x, hx, hxeq⟩ := Finset.mem_map.mp h1; rwa [← eV.symm.injective hxeq]
        · right; obtain ⟨x, hx, hxeq⟩ := Finset.mem_map.mp h2; rwa [← eV.symm.injective hxeq]
      · rcases h _ _ hvu with h1 | h2
        · right; obtain ⟨x, hx, hxeq⟩ := Finset.mem_map.mp h1; rwa [← eV.symm.injective hxeq]
        · left; obtain ⟨x, hx, hxeq⟩ := Finset.mem_map.mp h2; rwa [← eV.symm.injective hxeq]
  have hsum_map : ∀ C : Finset (Fin N), C.sum w = (C.map eV.symm.toEmbedding).sum wtNode := by
    intro C; rw [Finset.sum_map]; rfl
  let Can (α : Fin d → Bool) (y : Fin q → Bool) := (canCov α y).map eV.toEmbedding
  let Label (α : Fin d → Bool) : Finset (Fin N) :=
    Finset.univ.image (fun i : Fin d => eV (.sel i)) |>.filter (fun z => ∃ i, eV (.sel i) = z ∧ α i = true)
  have hD_eq : D = Finset.univ.image (fun i : Fin d => eV (.sel i)) := by
    ext x
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      cases h : eV.symm x <;> simp [isDNode, h] at hx
      rename_i i
      exact ⟨i, by rw [← h, Equiv.apply_symm_apply]⟩
    · rintro ⟨i, rfl⟩; simp [isDNode]
  have hlabel (α : Fin d → Bool) (i : Fin d) : eV (VNode.sel i) ∈ Label α ↔ α i = true := by
    simp only [Label, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Equiv.apply_eq_iff_eq, VNode.sel.injEq]
    exact ⟨fun ⟨_, j, hji, hj⟩ => hji ▸ hj, fun hi => ⟨⟨i,rfl⟩,i,rfl,hi⟩⟩
  have hlabel_inj : Function.Injective Label := by
    intro α β eq
    funext i
    have h : (α i = true) ↔ β i = true := by rw [← hlabel α i, eq, hlabel β i]
    exact Bool.eq_iff_iff.mpr h
  have hCan_map (α : Fin d → Bool) (y : Fin q → Bool) :
      (Can α y).map eV.symm.toEmbedding = canCov α y := by
    ext v; simp [Can]
  have hCan_label (α : Fin d → Bool) (y : Fin q → Bool) : Can α y ∩ D = Label α := by
    ext z
    simp only [Finset.mem_inter, hD_eq, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hm, i, rfl⟩
      rw [hlabel]; simpa [Can, canCov] using hm
    · intro hm
      have hmem := Finset.mem_filter.mp hm |>.1
      rw [Finset.mem_image] at hmem
      obtain ⟨i, _, rfl⟩ := hmem
      exact ⟨by simpa [Can, canCov] using (hlabel α i).mp hm, i, rfl⟩
  have hCan_port (α : Fin d → Bool) (y : Fin q → Bool) (z : Port n) :
      p z ∈ Can α y ↔ z ∈ permPortSet ((P α).eval y) := by simp [p, Can, canCov]
  have hCan_opt (α : Fin d → Bool) (y : Fin q → Bool) (hy : ∀ t, dormant α t → y t = false) :
      (∀ e ∈ G, e.1 ∈ Can α y ∨ e.2 ∈ Can α y) ∧
        (∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → (Can α y).sum w ≤ B.sum w) := by
    obtain ⟨hc, hsum, _⟩ := hcan_ok α y hy
    refine ⟨(hcov_iff _).mpr (by rw [hCan_map]; exact hc), fun B hB => ?_⟩
    rw [hsum_map, hsum_map, hCan_map, hsum]
    exact hglobal_lb _ ((hcov_iff B).mp hB)
  have hCan_all (C : Finset (Fin N))
      (hc : ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C)
      (hm : ∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) :
      ∃ (α : Fin d → Bool) (y : Fin q → Bool), (∀ t, dormant α t → y t = false) ∧ C = Can α y := by
    let Z := Can (fun _ => false) (fun _ => false)
    have hle := hm Z (hCan_opt _ _ (fun _ _ => rfl)).1
    rw [hsum_map, hsum_map, hCan_map, (hcan_ok _ _ (fun _ _ => rfl)).2.1] at hle
    have hge := hglobal_lb _ ((hcov_iff C).mp hc)
    obtain ⟨α,y,hy,eq⟩ := hopt_legal _ ((hcov_iff C).mp hc) (le_antisymm hle hge)
    refine ⟨α,y,hy,?_⟩
    apply Finset.map_injective eV.symm.toEmbedding
    rw [eq, hCan_map]
  refine ⟨N, G, w, p, D, S, Can, Label, ?_, ?_, ?_, ?_, ?_, ?_, hlabel_inj,
    hCan_label, hCan_port, hCan_opt, fun C hC => hCan_all C hC.1 hC.2⟩
  · rw [hD_eq, Finset.card_image_of_injective _ (fun i1 i2 h => by
        have := eV.injective h; cases this; rfl), Finset.card_univ, Fintype.card_fin]
  · intro e he h1D h2D
    have hb (x y : Fin N) (hx : x ∉ D) (hy : y ∉ D)
        (h : dirEdge (eV.symm x) (eV.symm y)) : x ∈ S ↔ y ∉ S := by
      have dx : isDNode (eV.symm x) = false := by simpa [D] using hx
      have dy : isDNode (eV.symm y) = false := by simpa [D] using hy
      have hne := (hdir_bip _ _ h).2 dx dy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h1 : isSNode (eV.symm x) <;> cases h2 : isSNode (eV.symm y) <;> simp [h1,h2] at hne ⊢
    obtain ⟨_, h | h⟩ := (Finset.mem_filter.mp he).2
    · exact hb _ _ h1D h2D h
    · have rev := hb _ _ h2D h1D h
      exact ⟨fun hx hy => (rev.mp hy) hx, fun h => Classical.byContradiction (fun hn => h (rev.mpr hn))⟩
  · intro z1 z2 h; exact VNode.port.inj (eV.injective h)
  · intro z; simp [D, p, isDNode]
  · intro v; dsimp only [w]; cases eV.symm v <;> simp [wtNode] <;> positivity
  · intro e he; exact (Finset.mem_filter.mp he).2.1
end PEqualNP.Outside.L_pcx_585.Aux

namespace PEqualNP.Outside.L_pcx_585.Sampling
noncomputable section
open Finset

private theorem average_drop {O X : Type} [Fintype O] [Fintype X] [Nonempty O] [DecidableEq O]
    (H : X → Finset O) (K : ℕ) (hK : 0 < K)
    (prob : ∀ x, Fintype.card O ≤ K * (H x).card)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ o : O, (∑ x, if o ∈ H x then w x / 2 else w x) ≤
      (1 - 1/(2*(K:ℝ))) * ∑ x, w x := by
  classical
  let N := Fintype.card O
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  by_contra! h
  have lt := Finset.sum_lt_sum_of_nonempty
    (show (Finset.univ : Finset O).Nonempty from Finset.univ_nonempty) (fun o _ => h o)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Finset.sum_comm] at lt
  have alloc (x : X) : (∑ o : O, if o ∈ H x then w x/2 else w x) ≤
      (N : ℝ) * ((1-1/(2*(K:ℝ))) * w x) := by
    have hc : (N : ℝ) ≤ (K:ℝ)*((H x).card : ℝ) := by exact_mod_cast prob x
    have hc' : (N : ℝ)/(K:ℝ) ≤ (H x).card := (div_le_iff₀ hK').2 (by linarith only [hc])
    have align (o : O) : (if o ∈ H x then w x / 2 else w x) =
        w x - (if o ∈ H x then w x / 2 else 0) := by split_ifs <;> ring
    simp_rw [align, Finset.sum_sub_distrib, ← Finset.sum_filter]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hu : univ.filter (fun o => o ∈ H x) = H x := by ext o; simp
    rw [hu, Finset.sum_const, nsmul_eq_mul]
    have hprod := mul_le_mul_of_nonneg_right hc' (div_nonneg (hw x) (by norm_num : (0:ℝ) ≤ 2))
    change (N : ℝ)*w x - (H x).card * (w x/2) ≤ _
    calc
      _ ≤ (N : ℝ)*w x - ((N : ℝ)/(K:ℝ))*(w x/2) := sub_le_sub_left hprod _
      _ = _ := by ring
  have le := Finset.sum_le_sum (fun x (_ : x ∈ (univ : Finset X)) => alloc x)
  simp_rw [← mul_assoc, ← Finset.mul_sum] at le
  rw [← mul_assoc] at lt
  exact (not_lt_of_ge le) lt

private theorem decay_block (K : ℕ) (hK : 0 < K) :
    (1-1/(2*(K:ℝ)))^(2*K) ≤ (1:ℝ)/2 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  let p : ℝ := 1/(2*(K:ℝ))
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp' : p ≤ 1 := by
    unfold p
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have mulp : ((2*K : ℕ) : ℝ) * p = 1 := by push_cast; dsimp [p]; field_simp
  have hB := one_add_mul_le_pow (show (-2 : ℝ) ≤ p by linarith) (2*K)
  rw [mulp] at hB
  have hc : (1-p) ≤ (1+p)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (show 0 < 1+p by positivity)).2
    nlinarith [sq_nonneg p]
  calc
    _ ≤ ((1+p)⁻¹)^(2*K) := pow_le_pow_left₀ (by linarith) hc _
    _ = ((1+p)^(2*K))⁻¹ := inv_pow _ _
    _ ≤ 1/2 := by
      apply (inv_le_iff_one_le_mul₀ (show 0 < (1+p)^(2*K) by positivity)).2
      nlinarith only [hB]

open Classical in
private theorem choose_quota {O X : Type} [Fintype O] [Fintype X] [Nonempty O] [DecidableEq O]
    (H : X → Finset O) (K t b : ℕ) (hK : 0 < K)
    (prob : ∀ x, Fintype.card O ≤ K * (H x).card) (ht : Fintype.card X ≤ 2^t) :
    ∃ f : Fin (2*K*(b+t+1)) → O, ∀ x, b ≤ (univ.filter (fun i => f i ∈ H x)).card := by
  classical
  let base : ℝ := 1-1/(2*(K:ℝ))
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hb : 0 ≤ base := by
    dsimp [base]
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  let weight {m : ℕ} (f : Fin m → O) (x : X) : ℝ :=
    (1/2 : ℝ)^(univ.filter (fun i => f i ∈ H x)).card
  have plans : ∀ m : ℕ, ∃ f : Fin m → O, (∑ x, weight f x) ≤ base^m * Fintype.card X := by
    intro m
    induction m with
    | zero => exact ⟨Fin.elim0, by simp [weight]⟩
    | succ m ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨o, ho⟩ := average_drop H K hK prob (weight f) (by intro x; dsimp [weight]; positivity)
      let g : Fin (m+1) → O := Fin.cons o f
      have hweight (x : X) : weight g x = if o ∈ H x then weight f x/2 else weight f x := by
        have hcard : (univ.filter (fun i => g i ∈ H x)).card =
            (if o ∈ H x then 1 else 0) + (univ.filter (fun i => f i ∈ H x)).card := by
          rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
          simp [g]
        unfold weight
        rw [hcard, pow_add]
        split_ifs <;> ring
      refine ⟨g, ?_⟩
      simp_rw [hweight]
      change _ ≤ base * _ at ho
      exact ho.trans (by simpa only [pow_succ', mul_assoc] using mul_le_mul_of_nonneg_left hf hb)
  obtain ⟨f,hf⟩ := plans (2*K*(b+t+1))
  refine ⟨f, fun x => ?_⟩
  have final : (∑ y, weight f y) ≤ (1/2:ℝ)^(b+1) := by
    rw [pow_mul] at hf
    have q := pow_le_pow_left₀ (pow_nonneg hb (2*K)) (decay_block K hK) (b+t+1)
    have count : (Fintype.card X : ℝ) ≤ (2:ℝ)^t := by exact_mod_cast ht
    calc
      _ ≤ (base^(2*K))^(b+t+1) * Fintype.card X := hf
      _ ≤ (1/2:ℝ)^(b+t+1) * (2:ℝ)^t := mul_le_mul q count (by positivity) (by positivity)
      _ = (1/2:ℝ)^(b+1) := by
        rw [show b+t+1 = (b+1)+t by omega, pow_add, mul_assoc, ← mul_pow]
        norm_num
  have hx : weight f x ≤ ∑ y, weight f y := Finset.single_le_sum
    (fun y _ => by dsimp [weight]; positivity) (Finset.mem_univ x)
  have hexp := hx.trans final
  dsimp only [weight] at hexp
  have ht' : b+1 ≤ (univ.filter (fun i => f i ∈ H x)).card :=
    (pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num)).mp hexp
  omega

end
end PEqualNP.Outside.L_pcx_585.Sampling

namespace PEqualNP.Outside.L_pcx_585.Upper
noncomputable section
open Finset Equiv
open PEqualNP.Outside.L_pcx_585.Exposure
open PEqualNP.Outside.L_pcx_585.PairSwitches
open PEqualNP.Outside.L_pcx_585.Average
open PEqualNP.Outside.L_pcx_585.Aux
open PEqualNP.Outside.L_pcx_585.Lower

private def active {n : ℕ} (c : Fin n → Bool) (σ : Equiv.Perm (Fin n)) : Finset (Rows n) :=
  univ.filter (fun t => c (σ (index t false)) ≠ c (σ (index t true)))

private theorem active_eq {n : ℕ} (c : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    active c σ = compatible (colorA c) (colorB c) σ := by
  classical
  ext t
  have h0 : r0 t = index t false := rfl
  have h1 : r1 t = index t true := rfl
  simp [active,compatible,good,colorA,colorB,h0,h1]
  cases h0' : c (σ (index t false)) <;> cases h1' : c (σ (index t true)) <;> simp [h0',h1']

private def flips {n : ℕ} (c : Fin n → Bool) (σ : Equiv.Perm (Fin n)) : Finset (Rows n) :=
  (active c σ).filter (fun t => c (σ (index t false)) = false)

private def normalize {n : ℕ} (c : Fin n → Bool) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  σ * turn (flips c σ)

private theorem active_turn {n : ℕ} (c : Fin n → Bool) (σ : Equiv.Perm (Fin n)) (K : Finset (Rows n)) :
    active c (σ * turn K) = active c σ := by
  ext t
  by_cases h : t ∈ K <;> simp [active, Equiv.Perm.mul_apply,turn_index,h,ne_comm]

private theorem normal_active {n : ℕ} (c : Fin n → Bool) (σ : Equiv.Perm (Fin n)) (t : Rows n)
    (ht : t ∈ active c (normalize c σ)) :
    c (normalize c σ (index t false)) = true ∧ c (normalize c σ (index t true)) = false := by
  have ht' : t ∈ active c σ := by simpa only [normalize,active_turn] using ht
  have hcolor := (Finset.mem_filter.mp ht').2
  cases h0 : c (σ (index t false)) <;> cases h1 : c (σ (index t true)) <;>
    simp [normalize,Equiv.Perm.mul_apply,turn_index,flips,ht',h0,h1] at hcolor ⊢

private theorem normalization_turn {n : ℕ} (c : Fin n → Bool) (σ : Equiv.Perm (Fin n))
    (K : Finset (Rows n)) (hK : K ⊆ active c σ) : normalize c (σ * turn K) = normalize c σ := by
  apply Equiv.ext
  intro i
  obtain ⟨u,rfl⟩ := (fromPair n).surjective i
  rcases u with ⟨t,b⟩ | i
  · change normalize c (σ * turn K) (index t b) = normalize c σ (index t b)
    by_cases hk : t ∈ K
    · have hactive := hK hk
      have hcolor := (Finset.mem_filter.mp hactive).2
      cases b <;> cases h0 : c (σ (index t false)) <;> cases h1 : c (σ (index t true)) <;>
        simp [normalize,Equiv.Perm.mul_apply,turn_index,flips,active_turn,hk,hactive,h0,h1] at hcolor ⊢
    · cases b <;> simp [normalize,Equiv.Perm.mul_apply,turn_index,flips,active_turn,hk]
  · change normalize c (σ * turn K) (tail i) = normalize c σ (tail i)
    simp [normalize, Equiv.Perm.mul_apply,turn_tail]

private theorem turn_inj {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun K : Finset (Rows n) => σ * turn K) := by
  intro K T h
  change σ * turn K = σ * turn T at h
  ext t
  rw [← truth_get σ K, ← truth_get σ T, h]

private theorem normalize_flip {n : ℕ} (c : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    normalize c σ * turn (flips c σ) = σ := by
  apply Equiv.ext
  intro i
  obtain ⟨u,rfl⟩ := (fromPair n).surjective i
  rcases u with ⟨t,b⟩ | i
  · change (normalize c σ * turn (flips c σ)) (index t b) = σ (index t b)
    by_cases ht : t ∈ flips c σ <;> cases b <;> simp [normalize,Equiv.Perm.mul_apply,turn_index,ht]
  · change (normalize c σ * turn (flips c σ)) (tail i) = σ (tail i)
    simp [normalize, Equiv.Perm.mul_apply,turn_tail]

private theorem class_card {n : ℕ} (c : Fin n → Bool) (σ₀ : Equiv.Perm (Fin n))
    (hbase : σ₀ ∈ univ.image (normalize c)) :
    (univ.filter (fun σ => normalize c σ = σ₀)).card = 2^(active c σ₀).card := by
  classical
  obtain ⟨σ',_,rfl⟩ := Finset.mem_image.mp hbase
  let σ₀ := normalize c σ'
  have hid : normalize c σ₀ = σ₀ := by
    apply normalization_turn c σ' (flips c σ')
    exact Finset.filter_subset _ _
  have eq : univ.filter (fun σ => normalize c σ = σ₀) =
      (active c σ₀).powerset.image (fun K => σ₀ * turn K) := by
    ext σ
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Finset.mem_powerset]
    constructor
    · intro h
      refine ⟨flips c σ,?_ ,?_⟩
      · rw [← h, normalize,active_turn]; exact Finset.filter_subset _ _
      · rw [← h,normalize_flip]
    · rintro ⟨K,hK,rfl⟩
      rw [normalization_turn c σ₀ K hK, hid]
  change (univ.filter (fun σ => normalize c σ = σ₀)).card = _
  rw [eq, Finset.card_image_of_injective _ (turn_inj σ₀),Finset.card_powerset]

private theorem class_cost {n b : ℕ} (c : Fin n → Bool)
    (hc : (∑ σ : Equiv.Perm (Fin n), weight (colorA c) (colorB c) σ) ≤ (n.factorial : ℝ) * average^(n/2)) :
    let Bases := (Finset.univ : Finset (Equiv.Perm (Fin n))).image (normalize c)
    ∑ ρ ∈ Bases, (2 * 2^(((active c ρ).card+3)/2) * (b+(active c ρ).card+1):Nat) ≤
      64*((b+n/2+1 : Nat):ℝ) * ((n.factorial:ℝ)*average^(n/2)) := by
  classical
  intro Bases
  have chunk (g : ℕ) : (2:ℝ)^((g+3)/2) ≤ (2 : ℝ)^(g+2)*ratio^g := by
    have sq : ratio^2 = (1:ℝ)/2 := by dsimp [ratio]; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    have gsplit : g = 2*(g/2)+g % 2 := by omega
    have pown : ((2:ℝ)*ratio)^2 = 2 := by
      calc
        _ = 4*ratio^2 := by ring
        _ = _ := by rw [sq]; norm_num
    have equal : (2:ℝ)^g * ratio^g = (2:ℝ)^(g/2) * (2*ratio)^(g % 2) := by
      rw [← mul_pow]
      conv_lhs => rw [gsplit,pow_add,pow_mul,pown]
    have ge : 1 ≤ (2*ratio)^(g % 2) := one_le_pow₀ (by dsimp [ratio]; linarith [sqrt_box.1])
    have hm : (g+3)/2 ≤ g/2+2 := by omega
    calc
      _ ≤ (2:ℝ)^(g/2+2) := pow_le_pow_right₀ (by norm_num) hm
      _ ≤ (2:ℝ)^(g+2)*ratio^g := by
        rw [pow_add, pow_add (2:ℝ) g 2]
        calc
          _ = (2:ℝ)^2 * (2:ℝ)^(g/2) := by ring
          _ ≤ (2:ℝ)^2 * ((2:ℝ)^(g/2) * (2*ratio)^(g % 2)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) ge) (by positivity)
          _ = _ := by rw [← equal]; ring
  have mass (ρ : Equiv.Perm (Fin n)) (hρ : ρ ∈ Bases) :
      (∑ σ ∈ univ.filter (fun σ => normalize c σ = ρ), weight (colorA c) (colorB c) σ) =
        (2:ℝ)^(active c ρ).card * ratio^(active c ρ).card := by
    have c' : ((univ.filter (fun σ => normalize c σ = ρ)).card : ℝ) = (2:ℝ)^(active c ρ).card := by exact_mod_cast class_card c ρ hρ
    rw [← c', ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [weight_compatible,← active_eq, ← (Finset.mem_filter.mp hσ).2]
    simp [normalize,active_turn]
  have sum_mass : (∑ ρ ∈ Bases, ∑ σ ∈ univ.filter (fun σ => normalize c σ = ρ),
      weight (colorA c) (colorB c) σ) = ∑ σ : Equiv.Perm (Fin n), weight (colorA c) (colorB c) σ := by
    exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Bases)
      (fun σ _ => Finset.mem_image_of_mem _ (Finset.mem_univ σ)) _
  have term (ρ) (hρ : ρ ∈ Bases) : (2 * 2^(((active c ρ).card+3)/2) * (b+(active c ρ).card+1):Nat) ≤
      8*((b+n/2+1:Nat):ℝ) * ∑ σ ∈ univ.filter (fun σ => normalize c σ = ρ), weight (colorA c) (colorB c) σ := by
    rw [mass ρ hρ]
    let g := (active c ρ).card
    have hz : g ≤ n/2 := by simpa [g] using Finset.card_le_univ (active c ρ)
    push_cast
    have hB : ((b:ℝ)+(g:ℝ)+1) ≤ b+(n/2:Nat)+1 := by exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left hz b) 1
    have h := mul_le_mul (chunk g) hB (by positivity) (by positivity)
    rw [pow_add (2:ℝ) g 2] at h
    dsimp only [g] at h
    nlinarith only [h]
  push_cast
  calc
    _ ≤ ∑ ρ ∈ Bases, 8*((b+n/2+1:Nat):ℝ) * ∑ σ ∈ univ.filter (fun σ => normalize c σ = ρ),
        weight (colorA c) (colorB c) σ := by exact Finset.sum_le_sum (fun ρ hρ => by exact_mod_cast term ρ hρ)
    _ = 8*((b+n/2+1:Nat):ℝ) * ∑ σ : Equiv.Perm (Fin n),weight (colorA c) (colorB c) σ := by rw [← Finset.mul_sum,sum_mass]
    _ ≤ _ := by
      have hD : 0 ≤ ((b+n/2+1:Nat):ℝ) := by positivity
      have hP : 0 ≤ (n.factorial:ℝ)*average^(n/2) := by positivity
      have h64 : 8*((b+n/2+1:Nat):ℝ) ≤ 64*((b+n/2+1:Nat):ℝ) := by linarith
      have h0 := (mul_le_mul_of_nonneg_left hc (show 0 ≤ 8*((b+n/2+1:Nat):ℝ) by positivity)).trans
        (mul_le_mul_of_nonneg_right h64 hP)
      exact_mod_cast h0


open PEqualNP.Outside.L_pcx_585.Sampling

private def paint {n : ℕ} (c : Fin n → Bool) : Aux.Port n → Bool
  | none => true
  | some (i,j) => c j == decide (i.val % 2 = 0)

private theorem paint_index {n : ℕ} (c : Fin n → Bool) (t : Rows n) (a : Bool) (j : Fin n) :
    paint c (some (index t a,j)) = (c j == !a) := by
  have hh : ((index t a).val % 2 = 0) ↔ a = false := by cases a <;> simp [index,Nat.mul_mod]
  cases a <;> simp [paint,hh]

private def enumeration {n : ℕ} (G : Finset (Rows n)) : Fin G.card ≃ G :=
  ((Fintype.equivFin G).trans (finCongr (Fintype.card_coe G))).symm

private def switchSet {n : ℕ} (G : Finset (Rows n)) (x : Fin G.card → Bool) : Finset (Rows n) :=
  (univ.filter (fun j => x j = true)).map ((enumeration G).toEmbedding.trans (Function.Embedding.subtype _))

private theorem switchSet_mem {n : ℕ} (G : Finset (Rows n)) (x : Fin G.card → Bool) (j : Fin G.card) :
    ((enumeration G j).val) ∈ switchSet G x ↔ x j = true := by
  classical
  let e := (enumeration G).toEmbedding.trans (Function.Embedding.subtype (· ∈ G))
  unfold switchSet
  rw [show (enumeration G j).val = e j from rfl, Finset.mem_map' e]
  simp

private theorem switchSet_sub {n : ℕ} (G : Finset (Rows n)) (x : Fin G.card → Bool) : switchSet G x ⊆ G := by
  intro t ht
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp ht
  exact (enumeration G j).property

private theorem switchSet_card {n : ℕ} (G : Finset (Rows n)) (x : Fin G.card → Bool) :
    (switchSet G x).card = (univ.filter (fun j => x j = true)).card := Finset.card_map _

private theorem x_exists {n : ℕ} (G K : Finset (Rows n)) (h : K ⊆ G) : ∃ x, switchSet G x = K := by
  classical
  refine ⟨fun j => decide ((enumeration G j).val ∈ K),?_⟩
  ext t
  by_cases ht : t ∈ G
  · let j := (enumeration G).symm ⟨t,ht⟩
    have eq : (enumeration G j).val = t := by simp [j]
    have hm := switchSet_mem G (fun j => decide ((enumeration G j).val ∈ K)) j
    simpa [eq] using hm
  · exact iff_of_false (fun hm => ht (switchSet_sub _ _ hm)) (fun hm => ht (h hm))

private def signedBits {n : ℕ} (G : Finset (Rows n)) (ρ : Equiv.Perm (Fin n))
    (x : Fin G.card → Bool) : Fin (G.card+1) → Bool :=
  Fin.snoc x (decide ((ρ * turn (switchSet G x)).sign = 1))

private def fields {n : ℕ} (c : Fin n → Bool) (ρ : Equiv.Perm (Fin n)) : Aux.Port n → (Fin ((active c ρ).card+1) ⊕ Bool)
  | none => Sum.inl (Fin.last _)
  | some (i,j) =>
      match (fromPair n).symm i with
      | Sum.inr _ => Sum.inr (decide (ρ i = j))
      | Sum.inl (t,_) =>
        if ht : t ∈ active c ρ then
          if j ∈ images ρ t then Sum.inl ((enumeration (active c ρ)).symm ⟨t,ht⟩).castSucc
          else Sum.inr false
        else Sum.inr (decide (ρ i = j))

private theorem field_reads {n : ℕ} (c : Fin n → Bool) (ρ : Equiv.Perm (Fin n))
    (hn : ∀ t ∈ active c ρ, c (ρ (index t false)) = true ∧ c (ρ (index t true)) = false)
    (x : Fin (active c ρ).card → Bool) (z : Aux.Port n) :
    z ∈ permPortSet (ρ * turn (switchSet (active c ρ) x)) ↔
      match fields c ρ z with
      | Sum.inl v => signedBits (active c ρ) ρ x v = !paint c z
      | Sum.inr b => b = true := by
  classical
  let G := active c ρ
  let K := switchSet G x
  cases z with
  | none =>
    rw [mem_permPortSet_none]
    change (ρ*turn K).sign = -1 ↔ signedBits G ρ x (Fin.last G.card) = false
    dsimp [signedBits]
    rw [Fin.snoc_last]
    rcases Int.units_eq_one_or ((ρ*turn K).sign) with h|h <;> simp [h,K]
  | some z =>
    obtain ⟨i,j⟩ := z
    obtain ⟨u,rfl⟩ := (fromPair n).surjective i
    rcases u with ⟨t,a⟩ | s
    · change some (index t a,j) ∈ _ ↔ _
      rw [mem_permPortSet_some]
      have hu : (fromPair n).symm (index t a) = Sum.inl (t,a) := (fromPair n).symm_apply_eq.mpr rfl
      simp only [fields, Equiv.symm_apply_apply, Equiv.Perm.mul_apply,turn_index]
      by_cases ht : t ∈ G
      · rw [dif_pos ht]
        by_cases hj : j ∈ images ρ t
        · rw [if_pos hj]
          let s := (enumeration G).symm ⟨t,ht⟩
          have hskill : t ∈ K ↔ x s = true := by
            simpa [s,K] using switchSet_mem G x s
          have hbit : signedBits G ρ x s.castSucc = x s := by simp [signedBits]
          change ρ (index t (a ^^ decide (t ∈ K))) = j ↔
            signedBits G ρ x s.castSucc = !paint c (some (index t a,j))
          rw [hbit,paint_index]
          have hneq : index t false ≠ index t true := fun h => by simpa using (index_inj.mp h).2
          simp only [images,Finset.mem_insert,Finset.mem_singleton] at hj
          obtain h | h := hj <;> subst j <;> cases a <;> cases hx : x s <;>
            simp [hskill,hx, (hn t ht).1,(hn t ht).2,hneq,Ne.symm hneq]
        · rw [if_neg hj]
          have bad (v : Bool) : ρ (index t v) ≠ j := by
            intro eq
            apply hj
            rw [← eq]
            cases v <;> simp [images]
          simpa using bad (a ^^ decide (t ∈ K))
      · rw [dif_neg ht]
        have hv : t ∉ K := fun h => ht (switchSet_sub G x h)
        simp only [decide_eq_true_eq]
        change ρ (index t (a ^^ decide (t ∈ K))) = j ↔ ρ (index t a) = j
        simp [hv]
    · change some (tail s,j) ∈ _ ↔ _
      rw [mem_permPortSet_some]
      have hu : (fromPair n).symm (tail s) = Sum.inr s := (fromPair n).symm_apply_eq.mpr rfl
      simp only [fields, Equiv.symm_apply_apply, Equiv.Perm.mul_apply,turn_tail,decide_eq_true_eq]
      rfl

private theorem signatures_distinct {n : ℕ} (G : Finset (Rows n)) (ρ : Equiv.Perm (Fin n)) :
    Function.Injective (fun x => ρ * turn (switchSet G x)) := by
  intro x y eq
  have h := turn_inj ρ eq
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [← switchSet_mem G x, ← switchSet_mem G y, h]


private lemma le_of_sq_le_sq {a b : ℕ} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private lemma choose_mul_sub_eq (n k : ℕ) :
    n.choose k * (n - k) = n.choose (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      rw [Nat.choose_succ_succ, Nat.choose_succ_succ]
      by_cases hkn : k < n
      · have hs1 : n + 1 - (k + 1) = n - k := by omega
        have hs2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hs1]
        nlinarith
      · have hs1 : n + 1 - (k + 1) = 0 := by omega
        have hc1 : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hc2 : n.choose (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hs1, hc1, hc2]; simp

private lemma choose_two_mul_odd (m : ℕ) :
    (m + 1) * (2 * m + 1).choose m = (2 * m + 1) * (2 * m).choose m := by
  have h1 := Nat.choose_mul_succ_eq (2 * m) m
  have hsub : 2 * m + 1 - m = m + 1 := by omega
  rw [hsub] at h1
  linarith

private lemma choose_two_mul_succ (m : ℕ) :
    (m + 1) * (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have h3 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m :=
    Nat.choose_symm_of_eq_add (by omega : 2 * m + 1 = (m + 1) + m)
  have h4 : (2 * m + 2).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
    Nat.choose_succ_succ (2 * m + 1) m
  have h5 := choose_two_mul_odd m
  rw [h4, h3]
  linarith

private lemma wallis_upper (m : ℕ) :
    (3 * m + 1) * ((2 * m).choose m) ^ 2 ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := choose_two_mul_succ m
    have hmul : (m + 1) ^ 2 * (3 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2 =
        4 * (3 * m + 4) * (2 * m + 1) ^ 2 * ((2 * m).choose m) ^ 2 := by
      have hsq : ((m + 1) * (2 * m + 2).choose (m + 1)) ^ 2 =
          (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := congrArg (· ^ 2) hstep
      have heq : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [heq]
      nlinarith
    have hpoly : 4 * (3 * m + 4) * (2 * m + 1) ^ 2 ≤ 16 * (m + 1) ^ 2 * (3 * m + 1) := by
      nlinarith
    have hbound : (m + 1) ^ 2 * ((3 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc (m + 1) ^ 2 * ((3 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2)
          = 4 * (3 * m + 4) * (2 * m + 1) ^ 2 * ((2 * m).choose m) ^ 2 := by linarith [hmul]
        _ ≤ 16 * (m + 1) ^ 2 * (3 * m + 1) * ((2 * m).choose m) ^ 2 :=
            Nat.mul_le_mul_right _ hpoly
        _ = (m + 1) ^ 2 * 16 * ((3 * m + 1) * ((2 * m).choose m) ^ 2) := by ring
        _ ≤ (m + 1) ^ 2 * 16 * 16 ^ m := Nat.mul_le_mul_left _ ih
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hbound (by positivity)

private lemma wallis_lower (m : ℕ) :
    16 ^ m ≤ (4 * m + 1) * ((2 * m).choose m) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := choose_two_mul_succ m
    have hmul : (m + 1) ^ 2 * (4 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2 =
        4 * (4 * m + 5) * (2 * m + 1) ^ 2 * ((2 * m).choose m) ^ 2 := by
      have hsq : ((m + 1) * (2 * m + 2).choose (m + 1)) ^ 2 =
          (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := congrArg (· ^ 2) hstep
      have heq : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [heq]
      nlinarith
    have hpoly : 16 * (m + 1) ^ 2 * (4 * m + 1) ≤ 4 * (4 * m + 5) * (2 * m + 1) ^ 2 := by
      nlinarith
    have hbound : (m + 1) ^ 2 * 16 ^ (m + 1) ≤
        (m + 1) ^ 2 * ((4 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2) := by
      calc (m + 1) ^ 2 * 16 ^ (m + 1)
          = (m + 1) ^ 2 * 16 * 16 ^ m := by rw [pow_succ]; ring
        _ ≤ (m + 1) ^ 2 * 16 * ((4 * m + 1) * ((2 * m).choose m) ^ 2) :=
            Nat.mul_le_mul_left _ ih
        _ = 16 * (m + 1) ^ 2 * (4 * m + 1) * ((2 * m).choose m) ^ 2 := by ring
        _ ≤ 4 * (4 * m + 5) * (2 * m + 1) ^ 2 * ((2 * m).choose m) ^ 2 :=
            Nat.mul_le_mul_right _ hpoly
        _ = (m + 1) ^ 2 * ((4 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2) := by
            linarith [hmul]
    exact Nat.le_of_mul_le_mul_left hbound (by positivity)

private lemma binom_even_bound (k h : ℕ) :
    2 ^ k * k.choose h ≤ 2 * (2 * k).choose k := by
  have hmid : k.choose h ≤ k.choose (k / 2) := Nat.choose_le_middle h k
  refine le_trans (Nat.mul_le_mul_left _ hmid) ?_
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · have hdiv : 2 * t / 2 = t := by omega
    rw [hdiv]
    have h1 := wallis_upper t
    have h2 := wallis_lower (2 * t)
    have hsq : (3 * t + 1) * (2 ^ (2 * t) * (2 * t).choose t) ^ 2 ≤
        (3 * t + 1) * (2 * (2 * (2 * t)).choose (2 * t)) ^ 2 := by
      have h16 : (2 ^ (2 * t)) ^ 2 = 16 ^ t := by
        rw [← pow_mul, show 2 * t * 2 = 4 * t by ring, show (16 : ℕ) = 2 ^ 4 by rfl, ← pow_mul]
      have h16_2 : 16 ^ t * 16 ^ t = 16 ^ (2 * t) := by rw [← pow_add]; congr 1; ring
      have hlin : 4 * (2 * t) + 1 ≤ 4 * (3 * t + 1) := by omega
      calc (3 * t + 1) * (2 ^ (2 * t) * (2 * t).choose t) ^ 2
          = 16 ^ t * ((3 * t + 1) * ((2 * t).choose t) ^ 2) := by rw [mul_pow, h16]; ring
        _ ≤ 16 ^ t * 16 ^ t := Nat.mul_le_mul_left _ h1
        _ = 16 ^ (2 * t) := h16_2
        _ ≤ (4 * (2 * t) + 1) * ((2 * (2 * t)).choose (2 * t)) ^ 2 := h2
        _ ≤ 4 * (3 * t + 1) * ((2 * (2 * t)).choose (2 * t)) ^ 2 :=
            Nat.mul_le_mul_right _ hlin
        _ = (3 * t + 1) * (2 * (2 * (2 * t)).choose (2 * t)) ^ 2 := by ring
    have hsq' := Nat.le_of_mul_le_mul_left hsq (by omega : 0 < 3 * t + 1)
    exact le_of_sq_le_sq hsq'
  · have hdiv : (2 * t + 1) / 2 = t := by omega
    rw [hdiv]
    have h1 := wallis_upper t
    have h2 := wallis_lower (2 * t + 1)
    have hodd := choose_two_mul_odd t
    have hsq : 4 * (t + 1) ^ 2 * (3 * t + 1) * (2 ^ (2 * t + 1) * (2 * t + 1).choose t) ^ 2 ≤
        4 * (t + 1) ^ 2 * (3 * t + 1) * (2 * (2 * (2 * t + 1)).choose (2 * t + 1)) ^ 2 := by
      have hpow : (2 ^ (2 * t + 1)) ^ 2 = 4 * 16 ^ t := by
        rw [← pow_mul, show (2 * t + 1) * 2 = 2 + 4 * t by ring, pow_add, pow_mul]
        norm_num
      have hpow2 : 16 * 16 ^ t * 16 ^ t = 16 ^ (2 * t + 1) := by
        rw [show 2 * t + 1 = t + t + 1 by omega, pow_succ, pow_add]; ring
      have hpoly : (2 * t + 1) ^ 2 * (4 * (2 * t + 1) + 1) ≤ 16 * (t + 1) ^ 2 * (3 * t + 1) := by
        nlinarith
      have hsq_odd : ((t + 1) * (2 * t + 1).choose t) ^ 2 = ((2 * t + 1) * (2 * t).choose t) ^ 2 :=
        congrArg (· ^ 2) hodd
      calc 4 * (t + 1) ^ 2 * (3 * t + 1) * (2 ^ (2 * t + 1) * (2 * t + 1).choose t) ^ 2
          = 16 * 16 ^ t * (3 * t + 1) * ((t + 1) * (2 * t + 1).choose t) ^ 2 := by
              rw [mul_pow, hpow]; ring
        _ = 16 * 16 ^ t * (2 * t + 1) ^ 2 * ((3 * t + 1) * ((2 * t).choose t) ^ 2) := by
              rw [hsq_odd]; ring
        _ ≤ 16 * 16 ^ t * (2 * t + 1) ^ 2 * 16 ^ t := Nat.mul_le_mul_left _ h1
        _ = (2 * t + 1) ^ 2 * 16 ^ (2 * t + 1) := by rw [← hpow2]; ring
        _ ≤ (2 * t + 1) ^ 2 * ((4 * (2 * t + 1) + 1) * ((2 * (2 * t + 1)).choose (2 * t + 1)) ^ 2) :=
            Nat.mul_le_mul_left _ h2
        _ = (2 * t + 1) ^ 2 * (4 * (2 * t + 1) + 1) * ((2 * (2 * t + 1)).choose (2 * t + 1)) ^ 2 := by
            ring
        _ ≤ 16 * (t + 1) ^ 2 * (3 * t + 1) * ((2 * (2 * t + 1)).choose (2 * t + 1)) ^ 2 :=
            Nat.mul_le_mul_right _ hpoly
        _ = 4 * (t + 1) ^ 2 * (3 * t + 1) * (2 * (2 * (2 * t + 1)).choose (2 * t + 1)) ^ 2 := by
            ring
    have hsq' := Nat.le_of_mul_le_mul_left hsq (by positivity)
    exact le_of_sq_le_sq hsq'

private lemma binom_odd_bound (k h : ℕ) :
    2 ^ k * (k + 1).choose h ≤ 2 * (2 * k + 1).choose k := by
  have hmid : (k + 1).choose h ≤ (k + 1).choose ((k + 1) / 2) := Nat.choose_le_middle h (k + 1)
  refine le_trans (Nat.mul_le_mul_left _ hmid) ?_
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · have hdiv : (2 * t + 1) / 2 = t := by omega
    rw [hdiv]
    have hA := binom_even_bound (2 * t) t
    have h1 := choose_two_mul_odd t
    have h2 := choose_two_mul_odd (2 * t)
    have hmul : (t + 1) * (2 * t + 1) * (2 ^ (2 * t) * (2 * t + 1).choose t) ≤
        (t + 1) * (2 * t + 1) * (2 * (2 * (2 * t) + 1).choose (2 * t)) := by
      have hpoly : (2 * t + 1) ^ 2 ≤ (t + 1) * (4 * t + 1) := by nlinarith
      calc (t + 1) * (2 * t + 1) * (2 ^ (2 * t) * (2 * t + 1).choose t)
          = (2 * t + 1) * 2 ^ (2 * t) * ((t + 1) * (2 * t + 1).choose t) := by ring
        _ = (2 * t + 1) ^ 2 * (2 ^ (2 * t) * (2 * t).choose t) := by rw [h1]; ring
        _ ≤ (2 * t + 1) ^ 2 * (2 * (2 * (2 * t)).choose (2 * t)) := Nat.mul_le_mul_left _ hA
        _ ≤ (t + 1) * (4 * t + 1) * (2 * (2 * (2 * t)).choose (2 * t)) :=
            Nat.mul_le_mul_right _ hpoly
        _ = 2 * (t + 1) * ((2 * (2 * t) + 1) * (2 * (2 * t)).choose (2 * t)) := by ring
        _ = 2 * (t + 1) * ((2 * t + 1) * (2 * (2 * t) + 1).choose (2 * t)) := by rw [← h2]
        _ = (t + 1) * (2 * t + 1) * (2 * (2 * (2 * t) + 1).choose (2 * t)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  · have hdiv : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    rw [hdiv]
    have h1 := wallis_upper (t + 1)
    have h2 := wallis_lower (2 * t + 1)
    have hodd := choose_two_mul_odd (2 * t + 1)
    have hsq : 4 * (3 * t + 4) * (4 * t + 3) ^ 2 *
        (2 ^ (2 * t + 1) * (2 * t + 1 + 1).choose (t + 1)) ^ 2 ≤
        4 * (3 * t + 4) * (4 * t + 3) ^ 2 *
        (2 * (2 * (2 * t + 1) + 1).choose (2 * t + 1)) ^ 2 := by
      have hpow : (2 ^ (2 * t + 1)) ^ 2 = 4 * 16 ^ t := by
        rw [← pow_mul, show (2 * t + 1) * 2 = 2 + 4 * t by ring, pow_add, pow_mul]
        norm_num
      have hpow2 : 16 * 16 ^ t * 16 ^ (t + 1) = 16 * 16 ^ (2 * t + 1) := by
        rw [show 2 * t + 1 = t + (t + 1) by omega, pow_add]; ring
      have heq1 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
      have heq2 : 3 * (t + 1) + 1 = 3 * t + 4 := by omega
      have heq3 : 2 * (2 * t + 1) + 1 = 4 * t + 3 := by omega
      have hsq_odd : ((2 * t + 2) * (4 * t + 3).choose (2 * t + 1)) ^ 2 =
          ((4 * t + 3) * (2 * (2 * t + 1)).choose (2 * t + 1)) ^ 2 := by
        have h' : (2 * t + 2) * (4 * t + 3).choose (2 * t + 1) =
            (4 * t + 3) * (2 * (2 * t + 1)).choose (2 * t + 1) := by
          simpa [heq3] using hodd
        exact congrArg (· ^ 2) h'
      have hpoly : (4 * (2 * t + 1) + 1) * (2 * t + 2) ^ 2 ≤ (3 * t + 4) * (4 * t + 3) ^ 2 := by
        nlinarith
      rw [heq1, heq3]
      calc 4 * (3 * t + 4) * (4 * t + 3) ^ 2 * (2 ^ (2 * t + 1) * (2 * (t + 1)).choose (t + 1)) ^ 2
          = 16 * 16 ^ t * (4 * t + 3) ^ 2 * ((3 * (t + 1) + 1) * ((2 * (t + 1)).choose (t + 1)) ^ 2) := by
              rw [mul_pow, hpow, heq2]; ring
        _ ≤ 16 * 16 ^ t * (4 * t + 3) ^ 2 * 16 ^ (t + 1) := Nat.mul_le_mul_left _ h1
        _ = 16 * (4 * t + 3) ^ 2 * 16 ^ (2 * t + 1) := by rw [show 16 * 16 ^ t * (4 * t + 3) ^ 2 * 16 ^ (t + 1) = (4 * t + 3) ^ 2 * (16 * 16 ^ t * 16 ^ (t + 1)) by ring, hpow2]; ring
        _ ≤ 16 * (4 * t + 3) ^ 2 * ((4 * (2 * t + 1) + 1) * ((2 * (2 * t + 1)).choose (2 * t + 1)) ^ 2) :=
            Nat.mul_le_mul_left _ h2
        _ = 16 * (4 * (2 * t + 1) + 1) * ((4 * t + 3) * (2 * (2 * t + 1)).choose (2 * t + 1)) ^ 2 := by
            ring
        _ = 16 * ((4 * (2 * t + 1) + 1) * (2 * t + 2) ^ 2) * ((4 * t + 3).choose (2 * t + 1)) ^ 2 := by
            rw [← hsq_odd]; ring
        _ ≤ 16 * ((3 * t + 4) * (4 * t + 3) ^ 2) * ((4 * t + 3).choose (2 * t + 1)) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpoly)
        _ = 4 * (3 * t + 4) * (4 * t + 3) ^ 2 * (2 * (4 * t + 3).choose (2 * t + 1)) ^ 2 := by
            ring
    have hsq' := Nat.le_of_mul_le_mul_left hsq (by positivity)
    exact le_of_sq_le_sq hsq'

private lemma choose_two_mul_step_even (t : ℕ) :
    (2 * t + 2) * (2 * t + 1) * (4 * t + 4).choose (2 * t + 2) =
      4 * (4 * t + 3) * (4 * t + 1) * (4 * t).choose (2 * t) := by
  have h1 := choose_two_mul_succ (2 * t + 1)
  have h2 := choose_two_mul_succ (2 * t)
  have h3 : 2 * (2 * t + 1) + 2 = 4 * t + 4 := by omega
  have h4 : 2 * (2 * t + 1) + 1 = 4 * t + 3 := by omega
  have h5 : 2 * (2 * t + 1) = 4 * t + 2 := by omega
  have h6 : 2 * (2 * t) + 2 = 4 * t + 2 := by omega
  have h7 : 2 * (2 * t) + 1 = 4 * t + 1 := by omega
  have h8 : 2 * (2 * t) = 4 * t := by omega
  rw [h3, h4, h5] at h1
  rw [h6, h7, h8] at h2
  have hmul : (2 * t + 1) * ((2 * t + 2) * (4 * t + 4).choose (2 * t + 2)) =
      2 * (4 * t + 3) * ((2 * t + 1) * (4 * t + 2).choose (2 * t + 1)) := by
    rw [h1]; ring
  rw [h2] at hmul
  linarith

private lemma binom_pair_mid_even (t : ℕ) :
    (4 * t).choose (2 * t) ≤ 2 ^ (2 * t) * (2 * t).choose t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hL := choose_two_mul_step_even t
    have hR := choose_two_mul_succ t
    have h4 : 4 * (t + 1) = 4 * t + 4 := by omega
    have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
    rw [h4, h2]
    have hmul : (2 * t + 2) * (2 * t + 1) * (4 * t + 4).choose (2 * t + 2) ≤
        (2 * t + 2) * (2 * t + 1) * (2 ^ (2 * t + 2) * (2 * t + 2).choose (t + 1)) := by
      have hpoly : 4 * (4 * t + 3) * (4 * t + 1) ≤ 16 * (2 * t + 1) ^ 2 := by nlinarith
      calc (2 * t + 2) * (2 * t + 1) * (4 * t + 4).choose (2 * t + 2)
          = 4 * (4 * t + 3) * (4 * t + 1) * (4 * t).choose (2 * t) := hL
        _ ≤ 16 * (2 * t + 1) ^ 2 * (2 ^ (2 * t) * (2 * t).choose t) :=
            Nat.mul_le_mul hpoly ih
        _ = 2 * (2 * t + 1) * 2 ^ (2 * t + 2) * (2 * (2 * t + 1) * (2 * t).choose t) := by
            rw [pow_succ, pow_succ]; ring
        _ = 2 * (2 * t + 1) * 2 ^ (2 * t + 2) * ((t + 1) * (2 * t + 2).choose (t + 1)) := by
            rw [← hR]
        _ = (2 * t + 2) * (2 * t + 1) * (2 ^ (2 * t + 2) * (2 * t + 2).choose (t + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma binom_pair_mid_odd (t : ℕ) :
    (4 * t + 2).choose (2 * t) ≤ 2 ^ (2 * t + 1) * (2 * t + 1).choose t := by
  have hev := binom_pair_mid_even t
  have h1 : (2 * t + 2) * (2 * t + 1) * (4 * t + 2).choose (2 * t) =
      (4 * t + 2) * (4 * t + 1) * (4 * t).choose (2 * t) := by
    have ha := Nat.choose_mul_succ_eq (4 * t) (2 * t)
    have hb := Nat.choose_mul_succ_eq (4 * t + 1) (2 * t)
    have hs1 : 4 * t + 1 - 2 * t = 2 * t + 1 := by omega
    have hs2 : 4 * t + 1 + 1 - 2 * t = 2 * t + 2 := by omega
    have hs3 : 4 * t + 1 + 1 = 4 * t + 2 := by omega
    rw [hs1] at ha
    rw [hs2, hs3] at hb
    calc (2 * t + 2) * (2 * t + 1) * (4 * t + 2).choose (2 * t)
        = (2 * t + 1) * ((4 * t + 2).choose (2 * t) * (2 * t + 2)) := by ring
      _ = (2 * t + 1) * ((4 * t + 1).choose (2 * t) * (4 * t + 2)) := by rw [← hb]
      _ = (4 * t + 2) * ((4 * t + 1).choose (2 * t) * (2 * t + 1)) := by ring
      _ = (4 * t + 2) * ((4 * t).choose (2 * t) * (4 * t + 1)) := by rw [← ha]
      _ = (4 * t + 2) * (4 * t + 1) * (4 * t).choose (2 * t) := by ring
  have h2 := choose_two_mul_odd t
  have hmul : (2 * t + 2) * (2 * t + 1) * (4 * t + 2).choose (2 * t) ≤
      (2 * t + 2) * (2 * t + 1) * (2 ^ (2 * t + 1) * (2 * t + 1).choose t) := by
    have hpoly : (4 * t + 2) * (4 * t + 1) ≤ 4 * (2 * t + 1) ^ 2 := by nlinarith
    calc (2 * t + 2) * (2 * t + 1) * (4 * t + 2).choose (2 * t)
        = (4 * t + 2) * (4 * t + 1) * (4 * t).choose (2 * t) := h1
      _ ≤ 4 * (2 * t + 1) ^ 2 * (2 ^ (2 * t) * (2 * t).choose t) := Nat.mul_le_mul hpoly hev
      _ = 2 * (2 * t + 1) * 2 ^ (2 * t + 1) * ((2 * t + 1) * (2 * t).choose t) := by
          rw [pow_succ]; ring
      _ = 2 * (2 * t + 1) * 2 ^ (2 * t + 1) * ((t + 1) * (2 * t + 1).choose t) := by rw [← h2]
      _ = (2 * t + 2) * (2 * t + 1) * (2 ^ (2 * t + 1) * (2 * t + 1).choose t) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma binom_pair_step (m a : ℕ) (ha : 2 * a + 1 ≤ m) :
    (2 * m).choose (2 * a) * m.choose (a + 1) ≤ (2 * m).choose (2 * a + 2) * m.choose a := by
  have h1 : (2 * a + 2) * (2 * a + 1) * (2 * m).choose (2 * a + 2) =
      (2 * m - 2 * a) * (2 * m - 2 * a - 1) * (2 * m).choose (2 * a) := by
    have e1 : (2 * m).choose (2 * a) * (2 * m - 2 * a) =
        (2 * m).choose (2 * a + 1) * (2 * a + 1) := choose_mul_sub_eq (2 * m) (2 * a)
    have e2 : (2 * m).choose (2 * a + 1) * (2 * m - 2 * a - 1) =
        (2 * m).choose (2 * a + 2) * (2 * a + 2) := by
      have := choose_mul_sub_eq (2 * m) (2 * a + 1)
      have heq1 : 2 * m - (2 * a + 1) = 2 * m - 2 * a - 1 := by omega
      have heq2 : 2 * a + 1 + 1 = 2 * a + 2 := by omega
      rwa [heq1, heq2] at this
    calc (2 * a + 2) * (2 * a + 1) * (2 * m).choose (2 * a + 2)
        = (2 * a + 1) * ((2 * m).choose (2 * a + 2) * (2 * a + 2)) := by ring
      _ = (2 * a + 1) * ((2 * m).choose (2 * a + 1) * (2 * m - 2 * a - 1)) := by rw [← e2]
      _ = (2 * m - 2 * a - 1) * ((2 * m).choose (2 * a + 1) * (2 * a + 1)) := by ring
      _ = (2 * m - 2 * a - 1) * ((2 * m).choose (2 * a) * (2 * m - 2 * a)) := by rw [← e1]
      _ = (2 * m - 2 * a) * (2 * m - 2 * a - 1) * (2 * m).choose (2 * a) := by ring
  have h2 : m.choose a * (m - a) = m.choose (a + 1) * (a + 1) := choose_mul_sub_eq m a
  have hmul : (2 * a + 2) * (2 * a + 1) * (a + 1) * ((2 * m).choose (2 * a) * m.choose (a + 1)) ≤
      (2 * a + 2) * (2 * a + 1) * (a + 1) * ((2 * m).choose (2 * a + 2) * m.choose a) := by
    have hlin : (2 * a + 1) * 2 * (m - a) ≤ (2 * m - 2 * a) * (2 * m - 2 * a - 1) := by
      have hma : 2 * m - 2 * a = 2 * (m - a) := by omega
      have hle : 2 * a + 1 ≤ 2 * m - 2 * a - 1 := by omega
      rw [hma] at hle ⊢
      calc (2 * a + 1) * 2 * (m - a) = 2 * (m - a) * (2 * a + 1) := by ring
        _ ≤ 2 * (m - a) * (2 * (m - a) - 1) := Nat.mul_le_mul_left _ hle
    calc (2 * a + 2) * (2 * a + 1) * (a + 1) * ((2 * m).choose (2 * a) * m.choose (a + 1))
        = (2 * a + 2) * (2 * a + 1) * (2 * m).choose (2 * a) * (m.choose (a + 1) * (a + 1)) := by ring
      _ = (2 * a + 2) * (2 * a + 1) * (2 * m).choose (2 * a) * (m.choose a * (m - a)) := by rw [← h2]
      _ = (a + 1) * ((2 * a + 1) * 2 * (m - a)) * ((2 * m).choose (2 * a) * m.choose a) := by ring
      _ ≤ (a + 1) * ((2 * m - 2 * a) * (2 * m - 2 * a - 1)) * ((2 * m).choose (2 * a) * m.choose a) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlin)
      _ = (a + 1) * ((2 * m - 2 * a) * (2 * m - 2 * a - 1) * (2 * m).choose (2 * a)) * m.choose a := by ring
      _ = (a + 1) * ((2 * a + 2) * (2 * a + 1) * (2 * m).choose (2 * a + 2)) * m.choose a := by rw [← h1]
      _ = (2 * a + 2) * (2 * a + 1) * (a + 1) * ((2 * m).choose (2 * a + 2) * m.choose a) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma binom_pair_bound (m a : ℕ) (ha : a ≤ m) :
    (2 * m).choose (2 * a) ≤ 2 ^ m * m.choose a := by
  have hmid : (2 * m).choose (2 * (m / 2)) ≤ 2 ^ m * m.choose (m / 2) := by
    rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
    · have : 2 * t / 2 = t := by omega
      rw [this, show 2 * (2 * t) = 4 * t by omega]
      exact binom_pair_mid_even t
    · have : (2 * t + 1) / 2 = t := by omega
      rw [this, show 2 * (2 * t + 1) = 4 * t + 2 by omega]
      exact binom_pair_mid_odd t
  have hhalf : ∀ b : ℕ, b ≤ m / 2 → (2 * m).choose (2 * b) * m.choose (m / 2) ≤
      (2 * m).choose (2 * (m / 2)) * m.choose b := by
    intro b hb
    obtain ⟨d, hd⟩ : ∃ d, b + d = m / 2 := ⟨m / 2 - b, by omega⟩
    induction d generalizing b with
    | zero =>
      have : b = m / 2 := by omega
      subst this; exact le_refl _
    | succ d ih =>
      have hb1 : b + 1 ≤ m / 2 := by omega
      have hstep := binom_pair_step m b (by omega)
      have hih := ih (b + 1) hb1 (by omega)
      have hpos : 0 < m.choose (b + 1) := Nat.choose_pos (by omega)
      have hmul : m.choose (b + 1) * ((2 * m).choose (2 * b) * m.choose (m / 2)) ≤
          m.choose (b + 1) * ((2 * m).choose (2 * (m / 2)) * m.choose b) := by
        calc m.choose (b + 1) * ((2 * m).choose (2 * b) * m.choose (m / 2))
            = ((2 * m).choose (2 * b) * m.choose (b + 1)) * m.choose (m / 2) := by ring
          _ ≤ ((2 * m).choose (2 * b + 2) * m.choose b) * m.choose (m / 2) :=
              Nat.mul_le_mul_right _ hstep
          _ = ((2 * m).choose (2 * (b + 1)) * m.choose (m / 2)) * m.choose b := by ring
          _ ≤ ((2 * m).choose (2 * (m / 2)) * m.choose (b + 1)) * m.choose b :=
              Nat.mul_le_mul_right _ hih
          _ = m.choose (b + 1) * ((2 * m).choose (2 * (m / 2)) * m.choose b) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hpos
  have hcore : ∀ b : ℕ, b ≤ m / 2 → (2 * m).choose (2 * b) ≤ 2 ^ m * m.choose b := by
    intro b hb
    have hpos : 0 < m.choose (m / 2) := Nat.choose_pos (by omega)
    have hmul : m.choose (m / 2) * (2 * m).choose (2 * b) ≤
        m.choose (m / 2) * (2 ^ m * m.choose b) := by
      calc m.choose (m / 2) * (2 * m).choose (2 * b)
          = (2 * m).choose (2 * b) * m.choose (m / 2) := by ring
        _ ≤ (2 * m).choose (2 * (m / 2)) * m.choose b := hhalf b hb
        _ ≤ (2 ^ m * m.choose (m / 2)) * m.choose b := Nat.mul_le_mul_right _ hmid
        _ = m.choose (m / 2) * (2 ^ m * m.choose b) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hpos
  by_cases hle : a ≤ m / 2
  · exact hcore a hle
  · have hsym1 : (2 * m).choose (2 * a) = (2 * m).choose (2 * (m - a)) :=
      Nat.choose_symm_of_eq_add (by omega : 2 * m = 2 * a + 2 * (m - a))
    have hsym2 : m.choose a = m.choose (m - a) :=
      Nat.choose_symm_of_eq_add (by omega : m = a + (m - a))
    rw [hsym1, hsym2]
    exact hcore (m - a) (by omega)

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] : (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
  congr 1; ext x; simp; tauto

private lemma card_perm_with_even_pairs (m a : ℕ) (v : Fin (2 * m) → Bool)
    (hv : (Finset.univ.filter (fun i => v i = true)).card = 2 * a) :
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * m)) =>
      ∀ r : Fin m, v (τ ⟨2 * r.1, by omega⟩) = v (τ ⟨2 * r.1 + 1, by omega⟩))).card =
      m.choose a * (2 * a).factorial * (2 * (m - a)).factorial := by
  classical
  have ha_le : a ≤ m := by
    have hle := Finset.card_le_univ (Finset.univ.filter (fun i : Fin (2 * m) => v i = true))
    rw [hv, Fintype.card_fin] at hle; omega
  let Tset : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => v i = true)
  let Fset : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => v i = false)
  have hTcard : Tset.card = 2 * a := hv
  have hFcard : Fset.card = 2 * (m - a) := by
    have htot := card_filter_add_not (Finset.univ : Finset (Fin (2 * m))) (fun i => v i = true)
    have hFeq : Fset = Finset.univ.filter (fun i : Fin (2 * m) => ¬ v i = true) := by
      ext i; simp [Fset]
    rw [hFeq, Finset.card_univ, Fintype.card_fin] at *
    omega
  let goodPerms : Finset (Equiv.Perm (Fin (2 * m))) :=
    Finset.univ.filter (fun τ =>
      ∀ r : Fin m, v (τ ⟨2 * r.1, by omega⟩) = v (τ ⟨2 * r.1 + 1, by omega⟩))

  let pairA (τ : Equiv.Perm (Fin (2 * m))) : Finset (Fin m) :=
    Finset.univ.filter (fun r : Fin m => v (τ ⟨2 * r.1, by omega⟩) = true)
  have hA_card : ∀ τ ∈ goodPerms, (pairA τ).card = a := by
    intro τ hτ
    have hgood := (Finset.mem_filter.mp hτ).2
    have h2 : 2 * (pairA τ).card = Tset.card := by
      let ev (r : Fin m) : Fin (2 * m) := ⟨2 * r.1, by omega⟩
      let od (r : Fin m) : Fin (2 * m) := ⟨2 * r.1 + 1, by omega⟩
      let S1 := (pairA τ).image (fun r => τ (ev r))
      let S2 := (pairA τ).image (fun r => τ (od r))
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨r2, _, hEq⟩ := Finset.mem_image.mp hx2
        have := congrArg Fin.val (τ.injective hEq)
        dsimp only [ev, od] at this
        omega
      have hunion : S1 ∪ S2 = Tset := by
        ext x
        simp only [S1, S2, Tset, pairA, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
          · exact hr
          · rw [← hgood r]; exact hr
        · intro hx
          let j := τ.symm x
          have hj : τ j = x := τ.apply_symm_apply x
          let r : Fin m := ⟨j.1 / 2, by omega⟩
          by_cases hev : j.1 % 2 = 0
          · left
            have hje : j = ev r := by ext; simp [ev, r]; omega
            refine ⟨r, ?_, by rw [← hje, hj]⟩
            change v (τ (ev r)) = true
            rw [← hje, hj]; exact hx
          · right
            have hjo : j = od r := by ext; simp [od, r]; omega
            refine ⟨r, ?_, by rw [← hjo, hj]⟩
            change v (τ (ev r)) = true
            rw [hgood r]
            change v (τ (od r)) = true
            rw [← hjo, hj]; exact hx
      have hc1 : S1.card = (pairA τ).card := Finset.card_image_of_injective _ (fun r1 r2 h => by
        have := congrArg Fin.val (τ.injective h); ext; dsimp only [ev] at this; omega)
      have hc2 : S2.card = (pairA τ).card := Finset.card_image_of_injective _ (fun r1 r2 h => by
        have := congrArg Fin.val (τ.injective h); ext; dsimp only [od] at this; omega)
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2]; omega
    omega

  have hpart : goodPerms.card = ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard a,
      (goodPerms.filter (fun τ => pairA τ = A)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext τ
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_filter]
      exact ⟨fun h => ⟨pairA τ, hA_card τ h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    · intro A1 _ A2 _ hne
      change Disjoint (goodPerms.filter (fun τ => pairA τ = A1)) (goodPerms.filter (fun τ => pairA τ = A2))
      rw [Finset.disjoint_left]
      intro τ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]

  have hfiber : ∀ A ∈ (Finset.univ : Finset (Fin m)).powersetCard a,
      (goodPerms.filter (fun τ => pairA τ = A)).card = (2 * a).factorial * (2 * (m - a)).factorial := by
    intro A hA
    have hAcard : A.card = a := (Finset.mem_powersetCard.mp hA).2
    let domT : Finset (Fin (2 * m)) := Finset.univ.filter (fun j => ⟨j.1 / 2, by omega⟩ ∈ A)
    let domF : Finset (Fin (2 * m)) := Finset.univ.filter (fun j => ⟨j.1 / 2, by omega⟩ ∉ A)
    have hdomT_card : domT.card = 2 * a := by
      have h1 : domT = A.image (fun r : Fin m => (⟨2 * r.1, by omega⟩ : Fin (2 * m))) ∪
          A.image (fun r : Fin m => (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * m))) := by
        ext j
        simp only [domT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image]
        constructor
        · intro hj
          by_cases hev : j.1 % 2 = 0
          · left; exact ⟨⟨j.1 / 2, by omega⟩, hj, by ext; dsimp only; omega⟩
          · right; exact ⟨⟨j.1 / 2, by omega⟩, hj, by ext; dsimp only; omega⟩
        · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
          · have : (⟨2 * r.1 / 2, by omega⟩ : Fin m) = r := by ext; simp
            rwa [this]
          · have : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin m) = r := by ext; dsimp only; omega
            rwa [this]
      have hdisj : Disjoint (A.image (fun r : Fin m => (⟨2 * r.1, by omega⟩ : Fin (2 * m))))
          (A.image (fun r : Fin m => (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * m)))) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r2, _, hEq⟩ := Finset.mem_image.mp h2
        have := congrArg Fin.val hEq; dsimp only at this; omega
      rw [h1, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun r1 r2 h => by have := congrArg Fin.val h; ext; dsimp only at this; omega),
          Finset.card_image_of_injective _ (fun r1 r2 h => by have := congrArg Fin.val h; ext; dsimp only at this; omega),
          hAcard]
      omega
    have hdomF_card : domF.card = 2 * (m - a) := by
      have htot := card_filter_add_not
        (Finset.univ : Finset (Fin (2 * m))) (fun j => (⟨j.1 / 2, by omega⟩ : Fin m) ∈ A)
      rw [Finset.card_univ, Fintype.card_fin] at htot
      change domT.card + domF.card = 2 * m at htot
      omega
    have hmem_fiber : ∀ τ : Equiv.Perm (Fin (2 * m)),
        (τ ∈ goodPerms.filter (fun τ => pairA τ = A)) ↔ (∀ j : Fin (2 * m), j ∈ domT ↔ τ j ∈ Tset) := by
      intro τ
      simp only [Finset.mem_filter, goodPerms, pairA, domT, Tset, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hgood, hAeq⟩ j
        let r : Fin m := ⟨j.1 / 2, by omega⟩
        have hr_iff : r ∈ A ↔ v (τ ⟨2 * r.1, by omega⟩) = true := by
          rw [← hAeq]; simp [r]
        change r ∈ A ↔ v (τ j) = true
        rw [hr_iff]
        by_cases hev : j.1 % 2 = 0
        · have hj : τ j = τ ⟨2 * r.1, by omega⟩ := congrArg τ (by ext; dsimp only [r]; omega)
          rw [hj]
        · have hj : τ j = τ ⟨2 * r.1 + 1, by omega⟩ := congrArg τ (by ext; dsimp only [r]; omega)
          rw [hj, hgood r]
      · intro hiff
        refine ⟨fun r => ?_, ?_⟩
        · have h1 := hiff ⟨2 * r.1, by omega⟩
          have h2 := hiff ⟨2 * r.1 + 1, by omega⟩
          have hd1 : (⟨2 * r.1 / 2, by omega⟩ : Fin m) = r := by ext; simp
          have hd2 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin m) = r := by ext; dsimp only; omega
          rw [hd1] at h1; rw [hd2] at h2
          exact Bool.eq_iff_iff.mpr (h1.symm.trans h2)
        · ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 := hiff ⟨2 * r.1, by omega⟩
          have hd1 : (⟨2 * r.1 / 2, by omega⟩ : Fin m) = r := by ext; simp
          rw [hd1] at h1
          exact h1.symm

    let Fib := goodPerms.filter (fun τ => pairA τ = A)
    have hbij : Nonempty ({ τ : Equiv.Perm (Fin (2 * m)) // τ ∈ Fib } ≃
        (({ j // j ∈ domT } ≃ { x // x ∈ Tset }) × ({ j // j ∈ domF } ≃ { x // x ∈ Fset }))) := by
      let toP : { τ : Equiv.Perm (Fin (2 * m)) // τ ∈ Fib } →
          ({ j // j ∈ domT } ≃ { x // x ∈ Tset }) × ({ j // j ∈ domF } ≃ { x // x ∈ Fset }) :=
        fun ⟨τ, hτ⟩ =>
          have hiff := (hmem_fiber τ).mp hτ
          (⟨fun j => ⟨τ j.1, (hiff j.1).mp j.2⟩,
            fun x => ⟨τ.symm x.1, (hiff (τ.symm x.1)).mpr (by rw [τ.apply_symm_apply]; exact x.2)⟩,
            fun j => Subtype.ext (τ.symm_apply_apply j.1),
            fun x => Subtype.ext (τ.apply_symm_apply x.1)⟩,
           ⟨fun j => ⟨τ j.1, by
              have hnotT : τ j.1 ∉ Tset := fun ht => (Finset.mem_filter.mp j.2).2
                ((Finset.mem_filter.mp ((hiff j.1).mpr ht)).2)
              simp only [Tset, Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hnotT ⊢
              exact Bool.eq_false_iff.mpr hnotT⟩,
            fun x => ⟨τ.symm x.1, by
              have hnotT : x.1 ∉ Tset := by
                have hx := (Finset.mem_filter.mp x.2).2
                simp [Tset, hx]
              have hnotD : τ.symm x.1 ∉ domT := fun hd => hnotT (by simpa using (hiff (τ.symm x.1)).mp hd)
              simp only [domT, domF, Finset.mem_filter, Finset.mem_univ, true_and] at hnotD ⊢
              exact hnotD⟩,
            fun j => Subtype.ext (τ.symm_apply_apply j.1),
            fun x => Subtype.ext (τ.apply_symm_apply x.1)⟩)
      let ofP : ({ j // j ∈ domT } ≃ { x // x ∈ Tset }) × ({ j // j ∈ domF } ≃ { x // x ∈ Fset }) →
          { τ : Equiv.Perm (Fin (2 * m)) // τ ∈ Fib } :=
        fun ⟨e1, e2⟩ =>
          let fwd : Fin (2 * m) → Fin (2 * m) := fun j =>
            if h : j ∈ domT then (e1 ⟨j, h⟩).1 else (e2 ⟨j, by
              simp only [domT, domF, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h⟩).1
          let bwd : Fin (2 * m) → Fin (2 * m) := fun x =>
            if h : x ∈ Tset then (e1.symm ⟨x, h⟩).1 else (e2.symm ⟨x, by
              simp only [Tset, Fset, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
              exact Bool.eq_false_iff.mpr h⟩).1
          let τ : Equiv.Perm (Fin (2 * m)) :=
            ⟨fwd, bwd,
             fun j => by
               dsimp only [fwd, bwd]
               split_ifs with h1 h2 h3
               · exact congrArg Subtype.val (e1.symm_apply_apply ⟨j, h1⟩)
               · exact (h2 (e1 ⟨j, h1⟩).2).elim
               · exfalso
                 have hjF : j ∈ domF := by
                   simp only [domT, domF, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢; exact h1
                 have hf := (Finset.mem_filter.mp (e2 ⟨j, hjF⟩).2).2
                 have ht := (Finset.mem_filter.mp h3).2
                 rw [hf] at ht; cases ht
               · exact congrArg Subtype.val (e2.symm_apply_apply _),
             fun x => by
               dsimp only [fwd, bwd]
               split_ifs with h1 h2 h3
               · exact congrArg Subtype.val (e1.apply_symm_apply ⟨x, h1⟩)
               · exact (h2 (e1.symm ⟨x, h1⟩).2).elim
               · exfalso
                 have hxF : x ∈ Fset := by
                   simp only [Tset, Fset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
                   exact Bool.eq_false_iff.mpr h1
                 have hf := (Finset.mem_filter.mp (e2.symm ⟨x, hxF⟩).2).2
                 have ht := (Finset.mem_filter.mp h3).2
                 exact hf ht
               · exact congrArg Subtype.val (e2.apply_symm_apply _)⟩
          ⟨τ, (hmem_fiber τ).mpr (fun j => by
            change j ∈ domT ↔ fwd j ∈ Tset
            dsimp only [fwd]
            split_ifs with h
            · simp [h, (e1 ⟨j, h⟩).2]
            · simp only [h, false_iff]
              intro hT
              have hjF : j ∈ domF := by
                simp only [domT, domF, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h
              have hf := (Finset.mem_filter.mp (e2 ⟨j, hjF⟩).2).2
              have ht := (Finset.mem_filter.mp hT).2
              rw [hf] at ht; cases ht)⟩
      refine ⟨⟨toP, ofP, ?_, ?_⟩⟩
      · rintro ⟨τ, hτ⟩
        apply Subtype.ext; apply Equiv.ext; intro j
        change (if h : j ∈ domT then τ j else τ j) = τ j
        split_ifs <;> rfl
      · rintro ⟨e1, e2⟩
        apply Prod.ext
        · ext ⟨j, hj⟩; simp [toP, ofP, hj]
        · ext ⟨j, hj⟩
          have hnot : j ∉ domT := by
            simp only [domT, domF, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
          simp [toP, ofP, hnot]
    have hcard_eq : Fib.card = Fintype.card
        (({ j // j ∈ domT } ≃ { x // x ∈ Tset }) × ({ j // j ∈ domF } ≃ { x // x ∈ Fset })) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr hbij.some
    rw [hcard_eq, Fintype.card_prod]
    have hc1 : Fintype.card ({ j // j ∈ domT } ≃ { x // x ∈ Tset }) = (2 * a).factorial := by
      have e := Fintype.equivOfCardEq (by simp [hdomT_card, hTcard] : Fintype.card { j // j ∈ domT } = Fintype.card { x // x ∈ Tset })
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm), Fintype.card_perm,
          Fintype.card_coe, hdomT_card]
    have hc2 : Fintype.card ({ j // j ∈ domF } ≃ { x // x ∈ Fset }) = (2 * (m - a)).factorial := by
      have e := Fintype.equivOfCardEq (by simp [hdomF_card, hFcard] : Fintype.card { j // j ∈ domF } = Fintype.card { x // x ∈ Fset })
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm), Fintype.card_perm,
          Fintype.card_coe, hdomF_card]
    rw [hc1, hc2]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]



private abbrev halfwidth (g : ℕ) := (g+3)/2
private abbrev width (g : ℕ) := 2*halfwidth g

private def restrictBit {g : ℕ} (i : Fin (g+1)) : Fin (width g) := ⟨i.val,by dsimp [width,halfwidth]; omega⟩
private def appendCase (g : ℕ) : Fin (width g) := ⟨g+1,by dsimp [width,halfwidth]; omega⟩

private def padded {n : ℕ} (G : Finset (Rows n)) (ρ : Equiv.Perm (Fin n))
    (x : Fin G.card → Bool) (i : Fin (width G.card)) : Bool :=
  if hi : i.val < G.card+1 then signedBits G ρ x ⟨i.val,hi⟩
  else if i.val = G.card+1 then decide (ρ.sign = 1) else false

private theorem padded_real {n : ℕ} (G : Finset (Rows n)) (ρ : Equiv.Perm (Fin n))
    (x : Fin G.card → Bool) (i : Fin (G.card+1)) : padded G ρ x (restrictBit i) = signedBits G ρ x i := by
  unfold padded
  have h : (restrictBit i).val < G.card+1 := i.isLt
  rw [dif_pos h]
  rfl

private theorem padded_fixed {n : ℕ} (G : Finset (Rows n)) (ρ : Equiv.Perm (Fin n))
    (x y : Fin G.card → Bool) (i : Fin (width G.card)) (hi : G.card+1 ≤ i.val) :
    padded G ρ x i = padded G ρ y i := by simp [padded,not_lt_of_ge hi]

private theorem padded_even {n : ℕ} (G : Finset (Rows n)) (ρ : Equiv.Perm (Fin n))
    (x : Fin G.card → Bool) : (univ.filter (fun i => padded G ρ x i = true)).card % 2 = 0 := by
  classical
  let K := switchSet G x
  let τ := ρ * turn K
  let g := G.card
  let J : Fin g ↪ Fin (width g) := ⟨fun i => restrictBit i.castSucc,fun i j eq => Fin.ext (by simpa [restrictBit] using congrArg (fun k : Fin (width g) => k.val) eq)⟩
  let a := restrictBit (Fin.last g)
  let b := appendCase g
  let X := (univ.filter (fun i : Fin g => x i = true)).map J
  let A : Finset (Fin (width g)) := if τ.sign = 1 then {a} else ∅
  let B : Finset (Fin (width g)) := if ρ.sign = 1 then {b} else ∅
  have ha : a.val = g := rfl
  have hb : b.val = g+1 := rfl
  have hc : univ.filter (fun i => padded G ρ x i = true) = X ∪ A ∪ B := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    by_cases hi : i.val < g
    · let j : Fin g := ⟨i.val,hi⟩
      have hj : i = J j := Fin.ext rfl
      rw [hj, show J j = restrictBit j.castSucc from rfl, padded_real]
      have hs : (restrictBit j.castSucc).val < g := j.isLt
      have hXa : restrictBit j.castSucc ∈ X ↔ x j = true := by
        change J j ∈ _ ↔ _
        simp [X,Finset.mem_map' J]
      have hna : restrictBit j.castSucc ≠ a := fun e => by have := congrArg Fin.val e; omega
      have hnb : restrictBit j.castSucc ≠ b := fun e => by have := congrArg Fin.val e; omega
      have hsnotA : restrictBit j.castSucc ∉ A := by dsimp only [A]; split_ifs <;> simp [hna]
      have hsnotB : restrictBit j.castSucc ∉ B := by dsimp only [B]; split_ifs <;> simp [hnb]
      simp only [hXa,signedBits,Fin.snoc_castSucc,hsnotA,hsnotB,or_false]
    · have hnx : i ∉ X := fun hm => by
        obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hm
        exact hi j.isLt
      by_cases hia : i.val = g
      · have he : i = a := Fin.ext (hia.trans ha.symm)
        have hnab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
        subst i
        have notB : a ∉ B := by dsimp only [B]; split_ifs <;> simp [hnab]
        have hp : padded G ρ x a = decide (τ.sign=1) := by
          change padded G ρ x (restrictBit (Fin.last g)) = _
          rw [padded_real]
          exact Fin.snoc_last _ _
        rw [hp]
        by_cases hτ : τ.sign = 1 <;> simp [A,hnx,notB,hτ]
      · have hfar : ¬ i.val < g+1 := by omega
        have hna : i ≠ a := fun e => hia ((congrArg Fin.val e).trans ha)
        have hbe : i = b ↔ i.val = g+1 := by
          constructor
          · exact fun eq => (congrArg Fin.val eq).trans hb
          · exact fun eq => Fin.ext (eq.trans hb.symm)
        have hfloor : ¬ i.val ≤ G.card := by omega
        simp only [padded,dif_neg hfar]
        by_cases hb' : ρ.sign = 1 <;> by_cases ha' : τ.sign = 1 <;>
          simp [A,B,hnx,hna,ha',hb',hbe,g,hfloor]
  have dxA : Disjoint X A := by
    by_cases hτ : τ.sign=1
    · dsimp only [A]
      rw [if_pos hτ,Finset.disjoint_singleton_right]
      intro hh
      obtain ⟨j,_,eq⟩ := Finset.mem_map.mp hh
      have v : j.val = a.val := congrArg Fin.val eq
      have hj := j.isLt
      omega
    · simp [A,hτ]
  have dxB : Disjoint (X ∪ A) B := by
    by_cases hρ : ρ.sign=1
    · dsimp only [B]
      rw [if_pos hρ,Finset.disjoint_singleton_right]
      rw [Finset.mem_union]
      intro hh
      rcases hh with hx|hA
      · obtain ⟨j,_,eq⟩ := Finset.mem_map.mp hx
        have v : j.val = b.val := congrArg Fin.val eq
        have hj := j.isLt
        omega
      · by_cases hτ : τ.sign=1
        · have ne : b ≠ a := fun eq => by have := congrArg Fin.val eq; omega
          simp [A,hτ,ne] at hA
        · simp [A,hτ] at hA
    · simp [B,hρ]
  rw [hc,Finset.card_union_of_disjoint dxB,Finset.card_union_of_disjoint dxA]
  have cx : X.card = K.card := by dsimp only [X]; rw [Finset.card_map,switchSet_card]
  rw [cx]
  have hs : τ.sign = ρ.sign * (-1)^K.card := by dsimp [τ]; rw [map_mul,turn_sign]
  have hh : (-1:ℤˣ)^K.card = (-1:ℤˣ)^(K.card % 2) := by
    conv_lhs => rw [← Nat.div_add_mod K.card 2,pow_add,pow_mul]
    have sq : (-(1:ℤˣ))^2 = 1 := by decide
    rw [sq,one_pow,one_mul]
  rw [hh] at hs
  rcases Nat.mod_two_eq_zero_or_one K.card with h | h <;>
    rcases Int.units_eq_one_or ρ.sign with hr | hr <;>
      simp [h,hr] at hs <;> simp [A,B,hs,hr] <;> omega

private def matchPair {g : ℕ} (π : Equiv.Perm (Fin (width g))) (r : Fin (halfwidth g)) (u : Bool) : Fin (width g) :=
  π ⟨2*r.val+u.toNat,by have hr := r.isLt; dsimp [width] at *; cases u <;> simp <;> omega⟩

private def matchAt {g : ℕ} (π : Equiv.Perm (Fin (width g))) (i : Fin (width g)) : Fin (halfwidth g) :=
  ⟨(π.symm i).val/2,by have h := (π.symm i).isLt; change _ < 2*halfwidth g at h; omega⟩

private theorem matchAt_pair {g : ℕ} (π : Equiv.Perm (Fin (width g))) (r : Fin (halfwidth g)) (b : Bool) :
    matchAt (g:=g) π (matchPair (g:=g) π r b) = r := by
  apply Fin.ext
  simp only [matchAt,matchPair,Equiv.symm_apply_apply]
  cases b <;> simp <;> omega

private theorem matchAt_form {g : ℕ} (π : Equiv.Perm (Fin (width g))) (i : Fin (width g)) :
    i = matchPair (g:=g) π (matchAt (g:=g) π i) (decide ((π.symm i).val % 2=1)) := by
  apply π.symm.injective
  apply Fin.ext
  simp only [matchPair, Equiv.symm_apply_apply, matchAt]
  by_cases h : (π.symm i).val % 2=1 <;> simp [h] <;> omega

private def pairedPattern {g : ℕ} (v : Fin (width g) → Bool) (π : Equiv.Perm (Fin (width g))) : Prop :=
  ∀ r, v (matchPair (g:=g) π r false) = v (matchPair (g:=g) π r true)

open Classical in
private theorem matching_probability {g : ℕ} (v : Fin (width g) → Bool)
    (hv : (univ.filter (fun i => v i = true)).card % 2 = 0) :
    Fintype.card (Equiv.Perm (Fin (width g))) ≤ 2^(halfwidth g) * (univ.filter (pairedPattern (g:=g) v)).card := by
  classical
  let m := halfwidth g
  let a := (univ.filter (fun i => v i = true)).card/2
  have ha : (univ.filter (fun i => v i = true)).card = 2*a := by dsimp [a]; omega
  have hb : a ≤ m := by
    have := Finset.card_le_univ (univ.filter (fun i => v i = true))
    rw [Fintype.card_fin] at this
    change _ ≤ 2*m at this
    omega
  have hc : (univ.filter (pairedPattern (g:=g) v)).card = m.choose a * (2*a).factorial * (2*(m-a)).factorial := by
    convert card_perm_with_even_pairs m a v ha using 2
    ext π
    simp [pairedPattern,matchPair,m]
  rw [hc,Fintype.card_perm,Fintype.card_fin]
  have res := Nat.choose_mul_factorial_mul_factorial (show 2*a ≤ 2*m by omega)
  rw [show 2*m-2*a=2*(m-a) by omega] at res
  change (2*m).factorial ≤ _
  rw [← res]
  exact (Nat.mul_le_mul_right ((2*(m-a)).factorial) (Nat.mul_le_mul_right ((2*a).factorial) (binom_pair_bound m a hb))).trans (le_of_eq (by ring))


private theorem pair_even {g : ℕ} (v : Fin (width g) → Bool) (π : Equiv.Perm (Fin (width g)))
    (h : pairedPattern (g:=g) v π) : (univ.filter (fun i => v i = true)).card % 2 = 0 := by
  classical
  let E : Fin (halfwidth g) × Bool ≃ Fin (width g) := Equiv.ofBijective
    (fun p => matchPair (g:=g) π p.1 p.2) (by
      constructor
      · rintro ⟨p,b⟩ ⟨q,c⟩ eq
        have hh := congrArg (matchAt (g:=g) π) eq
        simp only [matchAt_pair] at hh
        subst q
        have vv := congrArg Fin.val (π.injective eq)
        change 2*p.val+b.toNat = 2*p.val+c.toNat at vv
        have e : b=c := by cases b <;> cases c <;> simp at vv ⊢
        subst c; rfl
      · intro i
        exact ⟨⟨matchAt (g:=g) π i, decide ((π.symm i).val % 2=1)⟩, (matchAt_form (g:=g) π i).symm⟩)
  rw [Finset.card_filter, ← E.sum_comp, Fintype.sum_prod_type]
  have exact_term (r : Fin (halfwidth g)) :
      (∑ b : Bool, if v (E (r,b)) = true then 1 else 0) =
      2*(if v (matchPair (g:=g) π r false) = true then 1 else 0) := by
    rw [Fintype.sum_bool]
    change (if v (matchPair (g:=g) π r true) = true then 1 else 0) +
      (if v (matchPair (g:=g) π r false) = true then 1 else 0) = _
    rw [← h r]
    omega
  simp_rw [exact_term, ← Finset.mul_sum]
  exact Nat.mul_mod_right _ _

private theorem paired_eq {g : ℕ} {v : Fin (width g) → Bool} {π : Equiv.Perm (Fin (width g))}
    (h : pairedPattern (g:=g) v π) {i j : Fin (width g)} (eq : matchAt (g:=g) π i = matchAt (g:=g) π j) : v i = v j := by
  conv_lhs => rw [matchAt_form (g:=g) π i, eq]
  conv_rhs => rw [matchAt_form (g:=g) π j]
  generalize decide ((π.symm i).val % 2=1) = a
  generalize decide ((π.symm j).val % 2=1) = b
  cases a <;> cases b <;> first | rfl | exact h _ | exact (h _).symm

private theorem single_diff_parity {U : Type} [Fintype U] [DecidableEq U] (v w : U → Bool) (u : U)
    (hv : (univ.filter (fun i => v i = true)).card % 2 = 0)
    (hw : (univ.filter (fun i => w i = true)).card % 2 = 0)
    (same : ∀ i, i ≠ u → v i = w i) : v = w := by
  classical
  have eq : ((univ.erase u).filter (fun i => v i = true)) = ((univ.erase u).filter (fun i => w i = true)) := by
    ext i
    by_cases h : i = u
    · simp [h]
    · simp [same i h]
  have c (b : U → Bool) : (univ.filter (fun i => b i = true)).card =
      ((univ.erase u).filter (fun i => b i = true)).card + if b u then 1 else 0 := by
    by_cases hb : b u = true
    · have h := Finset.card_erase_of_mem (show u ∈ univ.filter (fun i => b i = true) from by simp [hb])
      have q : (univ.filter (fun i => b i = true)).erase u = (univ.erase u).filter (fun i => b i = true) := by ext; simp [and_comm]
      rw [q] at h
      have hpos : 0 < (univ.filter (fun i => b i = true)).card := Finset.card_pos.mpr ⟨u,by simp [hb]⟩
      simp [hb]
      omega
    · have h : univ.filter (fun i => b i = true) = (univ.erase u).filter (fun i => b i = true) := by
        ext x; by_cases h : x=u <;> simp [h,hb]
      simp [hb,h]
  rw [c v, eq] at hv
  rw [c w] at hw
  have hu : v u = w u := by cases h₁ : v u <;> cases h₂ : w u <;> simp [h₁,h₂] at hv hw ⊢ <;> omega
  funext i
  by_cases hi : i=u
  · simpa [hi] using hu
  · exact same i hi

private def freePair {g : ℕ} (π : Equiv.Perm (Fin (width g))) (r : Fin (halfwidth g)) : Prop :=
  ∀ i, matchAt (g:=g) π i = r → i.val < g+1

private def rebuild {g : ℕ} (π : Equiv.Perm (Fin (width g))) (v : Fin (width g) → Bool)
    (y : Fin (halfwidth g) → Bool) (i : Fin (width g)) : Bool :=
  open Classical in
  if freePair (g:=g) π (matchAt (g:=g) π i) then y (matchAt (g:=g) π i) else v i

private theorem rebuild_match {g : ℕ} {π : Equiv.Perm (Fin (width g))} {v : Fin (width g) → Bool}
    (h : pairedPattern (g:=g) v π) (y : Fin (halfwidth g) → Bool) : pairedPattern (g:=g) (rebuild π v y) π := by
  classical
  unfold pairedPattern at h ⊢
  intro r
  have at_pair (b : Bool) : rebuild π v y (matchPair (g:=g) π r b) =
      (if freePair (g:=g) π r then y r else v (matchPair (g:=g) π r b)) := by
    unfold rebuild
    exact congrArg (fun u => if freePair (g:=g) π u then y u else v (matchPair (g:=g) π r b))
      (matchAt_pair (g:=g) π r b)
  rw [at_pair false, at_pair true, h r]

private theorem rebuild_padded {n : ℕ} (G : Finset (Rows n)) (ρ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin (width G.card))) (x₀ : Fin G.card → Bool) (h₀ : pairedPattern (g:=G.card) (padded G ρ x₀) π)
    (y : Fin (halfwidth G.card) → Bool) :
    let v := rebuild π (padded G ρ x₀) y
    let x := fun j : Fin G.card => v (restrictBit j.castSucc)
    padded G ρ x = v := by
  classical
  dsimp only
  let v := rebuild π (padded G ρ x₀) y
  let x := fun j : Fin G.card => v (restrictBit j.castSucc)
  apply single_diff_parity _ _ (restrictBit (Fin.last G.card)) (padded_even G ρ x) (pair_even v π (rebuild_match h₀ y))
  intro i hi
  by_cases ht : i.val < G.card
  · let j : Fin G.card := ⟨i.val,ht⟩
    have h : i = restrictBit j.castSucc := Fin.ext rfl
    rw [h,padded_real]
    simp [signedBits,x]
  · have ht' : G.card+1 ≤ i.val := by
      have ne : i.val ≠ G.card := fun e => hi (Fin.ext e)
      omega
    rw [padded_fixed G ρ x x₀ i ht']
    have nf : ¬ freePair π (matchAt (g:=G.card) π i) := fun h => Nat.not_lt_of_ge ht' (h i rfl)
    simp [v,rebuild,nf]

private theorem decoder_complete {n : ℕ} (G : Finset (Rows n)) (ρ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin (width G.card))) (x₀ : Fin G.card → Bool) (h₀ : pairedPattern (g:=G.card) (padded G ρ x₀) π)
    (x : Fin G.card → Bool) (hx : pairedPattern (g:=G.card) (padded G ρ x) π) :
    ∃ y : Fin (halfwidth G.card) → Bool,
      (∀ r, ¬ freePair π r → y r = false) ∧ rebuild π (padded G ρ x₀) y = padded G ρ x := by
  classical
  refine ⟨fun r => if freePair π r then padded G ρ x (matchPair (g:=G.card) π r false) else false,
    fun r hr => by simp [hr], ?_⟩
  funext i
  by_cases f : freePair π (matchAt (g:=G.card) π i)
  · simp only [rebuild,if_pos f]
    exact paired_eq hx (matchAt_pair (g:=G.card) π _ _)
  · have hj : ∃ j, matchAt (g:=G.card) π j = matchAt (g:=G.card) π i ∧ G.card+1 ≤ j.val := by
      simp only [freePair, not_forall, not_lt] at f
      obtain ⟨j,hj,hl⟩ := f
      exact ⟨j,hj,hl⟩
    obtain ⟨j,hj,hl⟩ := hj
    simp only [rebuild,if_neg f]
    exact (paired_eq h₀ hj.symm).trans ((padded_fixed G ρ x₀ x j hl).trans (paired_eq hx hj))


private def interpret {n k : ℕ} (color : Aux.Port n → Bool) (f : Aux.Port n → Fin k ⊕ Bool)
    (y : Fin k → Bool) (z : Aux.Port n) : Prop :=
  match f z with
  | Sum.inl j => y j = !color z
  | Sum.inr b => b = true

private def mkPiece {n k : ℕ} (color : Aux.Port n → Bool)
    (f : Aux.Port n → Fin k ⊕ Bool) (eval : (Fin k → Bool) → Equiv.Perm (Fin n))
    (reads : ∀ y z, z ∈ permPortSet (eval y) ↔ interpret color f y z) : Piece n k color := by
  classical
  refine {fix1 := univ.filter (fun z => f z = Sum.inr true)
          fix0 := univ.filter (fun z => f z = Sum.inr false)
          sw0 := fun t => univ.filter (fun z => f z = Sum.inl t ∧ color z = true)
          sw1 := fun t => univ.filter (fun z => f z = Sum.inl t ∧ color z = false)
          sw0_shore := fun t z hz => (Finset.mem_filter.mp hz).2.2
          sw1_shore := fun t z hz => (Finset.mem_filter.mp hz).2.2
          eval := eval
          eval_spec := ?_}
  intro y z
  rw [reads]
  cases hz : f z with
  | inr b => cases b <;> simp [interpret,hz]
  | inl j => cases hb : color z <;> cases hy : y j <;> simp [interpret,hz,hb,hy]

private structure LabelPiece {n : ℕ} (c : Fin n → Bool) (ρ : Equiv.Perm (Fin n)) (k : ℕ)
    (π : Equiv.Perm (Fin (width (active c ρ).card))) where
  piece : Piece n k (paint c)
  dormant : Fin k → Prop
  image : ∀ y, ∃ x, piece.eval y = ρ * turn (switchSet (active c ρ) x)
  hits : ∀ x, pairedPattern (g:=(active c ρ).card) (padded (active c ρ) ρ x) π →
    ∃ y, (∀ j, dormant j → y j = false) ∧ piece.eval y = ρ * turn (switchSet (active c ρ) x)
  unique : ∀ y z, (∀ j, dormant j → y j = false) → (∀ j, dormant j → z j = false) →
    piece.eval y = piece.eval z → y = z

private def constructLabel {n : ℕ} (c : Fin n → Bool) (ρ : Equiv.Perm (Fin n)) (k : ℕ)
    (π : Equiv.Perm (Fin (width (active c ρ).card)))
    (hn : ∀ t ∈ active c ρ, c (ρ (index t false)) = true ∧ c (ρ (index t true)) = false)
    (hk : halfwidth (active c ρ).card ≤ k) : LabelPiece c ρ k π := by
  classical
  let G := active c ρ
  let g := G.card
  by_cases h : ∃ x : Fin g → Bool, pairedPattern (g:=g) (padded G ρ x) π
  · let x₀ := h.choose
    have h₀ := h.choose_spec
    let e : Fin (halfwidth g) → Fin k := Fin.castLE hk
    have e_inj : Function.Injective e := fun i j he => Fin.ext (congrArg (fun q : Fin k => q.val) he)
    let full (y : Fin k → Bool) := rebuild π (padded G ρ x₀) (fun r => y (e r))
    let x (y : Fin k → Bool) : Fin g → Bool := fun j => full y (restrictBit j.castSucc)
    let eval (y : Fin k → Bool) := ρ * turn (switchSet G (x y))
    let dorm (j : Fin k) := ¬ ∃ r : Fin (halfwidth g), e r = j ∧ freePair π r
    let slot (z : Aux.Port n) : Fin k ⊕ Bool :=
      match fields c ρ z with
      | Sum.inl j =>
        let i := restrictBit j
        let r := matchAt (g:=g) π i
        if freePair π r then Sum.inl (e r) else Sum.inr (decide (padded G ρ x₀ i = !paint c z))
      | Sum.inr b => Sum.inr b
    have hfull (y : Fin k → Bool) : padded G ρ (x y) = full y :=
      rebuild_padded G ρ π x₀ h₀ (fun r => y (e r))
    have hr (y : Fin k → Bool) (z : Aux.Port n) : z ∈ permPortSet (eval y) ↔ interpret (paint c) slot y z := by
      rw [field_reads c ρ hn (x y)]
      cases hfield : fields c ρ z with
      | inr b => simp [interpret,slot,hfield]
      | inl j =>
        change (signedBits G ρ (x y) j = !paint c z) ↔ _
        rw [← padded_real G ρ (x y) j, hfull]
        let r := matchAt (g:=g) π (restrictBit j)
        by_cases hh : freePair π r <;> simp [interpret,slot,hfield,full,rebuild,r,hh]
    refine ⟨mkPiece (paint c) slot eval hr,dorm,fun y => ⟨x y,rfl⟩,?_,?_⟩
    · intro z hz
      obtain ⟨r,hr,he⟩ := decoder_complete G ρ π x₀ h₀ z hz
      let y : Fin k → Bool := fun j => if h : ∃ m, e m = j ∧ freePair π m then r h.choose else false
      refine ⟨y,fun j hj => by simp only [y,dif_neg hj],?_⟩
      have hy (m : Fin (halfwidth g)) : y (e m) = r m := by
        by_cases hm : freePair π m
        · have h : ∃ m', e m' = e m ∧ freePair π m' := ⟨m,rfl,hm⟩
          dsimp only [y]
          rw [dif_pos h, e_inj h.choose_spec.1]
        · have h : ¬ ∃ m', e m' = e m ∧ freePair π m' := by
            rintro ⟨m',heq,hx⟩
            rw [e_inj heq] at hx
            exact hm hx
          simp [y,h,hr m hm]
      have hh : x y = z := by
        funext j
        change rebuild π (padded G ρ x₀) (fun s => y (e s)) (restrictBit j.castSucc) = z j
        rw [show (fun s => y (e s)) = r from funext hy,he,padded_real]
        simp [signedBits]
      change eval y = ρ * turn (switchSet G z)
      simp [eval,hh]
    · intro y z hy hz heq
      have hsame : x y = x z := signatures_distinct G ρ heq
      have hv : full y = full z := by rw [← hfull y,← hfull z,hsame]
      funext j
      by_cases hfix : dorm j
      · rw [hy j hfix, hz j hfix]
      · have hnon : ∃ r : Fin (halfwidth g), e r = j ∧ freePair π r := by simpa [dorm] using hfix
        obtain ⟨r,rfl,hr⟩ := hnon
        let a := matchPair (g:=g) π r false
        have he : matchAt (g:=g) π a = r := matchAt_pair (g:=g) π r false
        have hx (s : Fin k → Bool) : full s a = s (e r) := by
          simp [full,rebuild,he,hr]
        rw [← hx y, ← hx z, hv]
  · let eval : (Fin k → Bool) → Equiv.Perm (Fin n) := fun _ => ρ * turn (switchSet G (fun _ => false))
    let f : Aux.Port n → Fin k ⊕ Bool := fun z => Sum.inr (decide (z ∈ permPortSet (eval (fun _ => false))))
    let P := mkPiece (paint c) f eval (by intro y z; simp [interpret,f,eval])
    exact ⟨P,fun _ => True,fun _ => ⟨fun _ => false,rfl⟩,
      fun y hy => (h ⟨y,hy⟩).elim,
      fun y z hy hz _ => funext (fun j => (hy j trivial).trans (hz j trivial).symm)⟩


private def strictHost (n d b : ℕ) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let q := n/2
  let V := Fin n
  let Port := Option (V × V)
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Port → Fin N) (D S I O : Finset (Fin N)),
      D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let sel := fun (C : Finset (Fin N)) =>
        cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
        (∀ i j, p (some (i,j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)
      let used := fun (C : Finset (Fin N)) (t : Fin q) (j : V) =>
        ∃ i : V, i.val/2 = t.val ∧ p (some (i,j)) ∈ C
      (∀ C, sel C → ∃ σ, reads C σ) ∧
      (∀ σ : Equiv.Perm V, b ≤ (D.powerset.filter (fun Z =>
        ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ)).card) ∧
      (∀ C B, sel C → sel B → C ∩ D = B ∩ D → ∀ t j, used C t j ↔ used B t j) ∧
      (true = true → I = ∅ ∧ O = ∅ ∧ Function.Injective p ∧
        (∀ z, p z ∉ D) ∧ (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧
        ∀ σ C B, sel C → sel B → reads C σ → reads B σ → C ∩ D = B ∩ D → C = B)



open Classical in
private def pickedLabel {n d k : ℕ} {palette : Aux.Port n → Bool}
    (P : (Fin d → Bool) → Piece n k palette) (dormant : (Fin d → Bool) → Fin k → Prop)
    (σ : Equiv.Perm (Fin n)) (a : Fin d → Bool) : Prop :=
  ∃ y, (∀ j, dormant a j → y j = false) ∧ (P a).eval y = σ

set_option maxHeartbeats 1000000 in
open Classical in
private theorem realizeHost (n d b k : ℕ) (palette : Aux.Port n → Bool)
    (P : (Fin d → Bool) → Piece n k palette) (dormant : (Fin d → Bool) → Fin k → Prop)
    (quota : ∀ σ, b ≤ (univ.filter (pickedLabel P dormant σ)).card)
    (fixed : ∀ a y z t, images ((P a).eval y) t = images ((P a).eval z) t)
    (unique : ∀ a y z, (∀ j, dormant a j → y j = false) → (∀ j, dormant a j → z j = false) →
      (P a).eval y = (P a).eval z → y = z) : strictHost n d b := by
  classical
  obtain ⟨N,G,w,p,D,S,Can,Label,hD,hbip,hp,hd,hpos,he,hL,hCanL,hCanP,hopt,hall⟩ :=
    realize n d k palette P dormant
  let cov (C : Finset (Fin N)) := ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
  let sel (C : Finset (Fin N)) := cov C ∧ ∀ B, cov B → C.sum w ≤ B.sum w
  let rd (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) := Lower.reads p C σ
  have rdCanon (a : Fin d → Bool) (y : Fin k → Bool) : rd (Can a y) ((P a).eval y) := by
    constructor
    · intro i j; rw [hCanP,mem_permPortSet_some]
    · rw [hCanP,mem_permPortSet_none]
  have labels (C : Finset (Fin N)) (hC : sel C) :
      ∃ (a : Fin d → Bool) (y : Fin k → Bool), (∀ j, dormant a j → y j = false) ∧ C = Can a y := hall C hC
  have read_exists (C : Finset (Fin N)) (hC : sel C) : ∃ σ, rd C σ := by
    obtain ⟨a,y,_,rfl⟩ := labels C hC
    exact ⟨(P a).eval y,rdCanon a y⟩
  have fixed_images (C B : Finset (Fin N)) (hC : sel C) (hB : sel B) (hCB : C ∩ D = B ∩ D)
      (t : Rows n) (j : Fin n) : Lower.used p C t j ↔ Lower.used p B t j := by
    obtain ⟨a,y,_,rfl⟩ := labels C hC
    obtain ⟨a',z,_,rfl⟩ := labels B hB
    rw [hCanL,hCanL] at hCB
    have eq := hL hCB
    subst a'
    rw [used_images (rdCanon a y), used_images (rdCanon a z), fixed a y z t]
  have read_eq {C : Finset (Fin N)} {σ τ : Equiv.Perm (Fin n)} (hσ : rd C σ) (hτ : rd C τ) : σ = τ := by
    apply Equiv.ext
    intro i
    exact ((hτ.1 i (σ i)).mp ((hσ.1 i (σ i)).mpr rfl)).symm
  have cover_unique (σ : Equiv.Perm (Fin n)) (C B : Finset (Fin N)) (hC : sel C) (hB : sel B)
      (hrC : rd C σ) (hrB : rd B σ) (heq : C ∩ D = B ∩ D) : C = B := by
    obtain ⟨a,y,hy,rfl⟩ := labels C hC
    obtain ⟨a',z,hz,rfl⟩ := labels B hB
    rw [hCanL,hCanL] at heq
    have eq := hL heq
    subst a'
    have same := (read_eq (rdCanon a y) hrC).trans (read_eq hrB (rdCanon a z))
    rw [unique a y z hy hz same]
  have enough (σ : Equiv.Perm (Fin n)) :
      b ≤ (D.powerset.filter (fun Z => ∃ C, sel C ∧ C ∩ D = Z ∧ rd C σ)).card := by
    let S₀ := univ.filter (pickedLabel P dormant σ)
    let T₀ := D.powerset.filter (fun Z => ∃ C, sel C ∧ C ∩ D = Z ∧ rd C σ)
    have hquota : b ≤ S₀.card := by
      have h := quota σ
      convert h using 1
    have hMap : Set.MapsTo Label (↑S₀ : Set _) (↑T₀ : Set _) := by
      intro a ha
      have ha' : pickedLabel P dormant σ a := by simpa only [Finset.mem_coe,S₀,Finset.mem_filter,Finset.mem_univ,true_and] using ha
      obtain ⟨y,hy,heq⟩ := ha'
      have hread := rdCanon a y
      rw [heq] at hread
      have hind : Label a ∈ D.powerset := by
        rw [← hCanL a y]
        exact Finset.mem_powerset.mpr Finset.inter_subset_right
      simpa only [Finset.mem_coe,T₀,Finset.mem_filter] using
        And.intro hind (show ∃ C, sel C ∧ C ∩ D = Label a ∧ rd C σ from ⟨Can a y,hopt a y hy,hCanL a y,hread⟩)
    exact hquota.trans (Finset.card_le_card_of_injOn Label hMap hL.injOn)
  have same_sign (σ : Equiv.Perm (Fin n)) :
      @Equiv.Perm.sign (Fin n) (fun x y => Classical.propDecidable (x = y)) _ σ = Equiv.Perm.sign σ := by
    have eq : (fun x y : Fin n => Classical.propDecidable (x = y)) = instDecidableEqFin n := Subsingleton.elim _ _
    rw [eq]
  have same_eq : (fun x y : Fin N => Classical.propDecidable (x = y)) = instDecidableEqFin N := Subsingleton.elim _ _
  unfold strictHost
  dsimp only
  refine ⟨N,G,w,p,D,S,∅,∅,hD.le,hbip,?_,?_,?_,?_⟩
  · intro C hC
    obtain ⟨σ,hσ⟩ := read_exists C ⟨hC.1,hC.2.1⟩
    refine ⟨σ,hσ.1,?_⟩
    rw [same_sign]
    exact hσ.2
  · intro σ
    have h := enough σ
    convert h using 1
    apply congrArg Finset.card
    ext Z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hz,C,hc,heq,hr⟩
      rw [same_eq] at heq
      refine ⟨hz,C,⟨hc.1,hc.2.1⟩,heq,hr.1,?_⟩
      rw [same_sign] at hr
      exact hr.2
    · rintro ⟨hz,C,hc,heq,hr⟩
      refine ⟨hz,C,⟨hc.1,hc.2,Finset.empty_subset _,Finset.disjoint_empty_left _⟩,?_,hr.1,?_⟩
      · rw [same_eq]
        exact heq
      · rw [same_sign]
        exact hr.2
  · intro C B hC hB eq t j
    rw [same_eq] at eq
    exact fixed_images C B ⟨hC.1,hC.2.1⟩ ⟨hB.1,hB.2.1⟩ eq t j
  · intro _
    refine ⟨rfl,rfl,hp,hd,hpos,he,?_⟩
    intro σ C B hC hB hrC hrB eq
    rw [same_sign] at hrC hrB
    rw [same_eq] at eq
    exact cover_unique σ C B ⟨hC.1,hC.2.1⟩ ⟨hB.1,hB.2.1⟩ hrC hrB eq


private abbrev samples (b g : ℕ) := 2*2^(halfwidth g)*(b+g+1)

open Classical in
private theorem blockSamples {n : ℕ} (c : Fin n → Bool) (ρ : Equiv.Perm (Fin n)) (b : ℕ) :
    let G := active c ρ
    let Ω := Equiv.Perm (Fin (width G.card))
    ∃ f : Fin (samples b G.card) → Ω, ∀ x : Fin G.card → Bool,
      b ≤ (univ.filter (fun j => pairedPattern (g:=G.card) (padded G ρ x) (f j))).card := by
  classical
  dsimp only
  let G := active c ρ
  let g := G.card
  let Ω := Equiv.Perm (Fin (width g))
  let H (x : Fin g → Bool) : Finset Ω := univ.filter (pairedPattern (g:=g) (padded G ρ x))
  have prob (x : Fin g → Bool) : Fintype.card Ω ≤ 2^(halfwidth g)*(H x).card := by
    have h := matching_probability (g:=g) (padded G ρ x) (padded_even G ρ x)
    convert h using 1
  obtain ⟨f,hf⟩ := choose_quota H (2^(halfwidth g)) g b (by positivity) prob (by simp)
  refine ⟨f,fun x => ?_⟩
  have h := hf x
  convert h using 1
  apply congrArg Finset.card
  ext j
  simp [H,G,g]

set_option maxHeartbeats 3000000 in
open Classical in
private theorem upper_main (n d b : ℕ)
    (hb : 0 < b)
    (budget : 64*((b+n/2+1:Nat):ℝ)*((n.factorial:ℝ)*average^(n/2)) ≤ (2:ℝ)^d) :
    strictHost n d b := by
  classical
  obtain ⟨c,hc⟩ := good_palette n
  let Bases : Finset (Equiv.Perm (Fin n)) := univ.image (normalize c)
  let Slot := Fin (n/2+2)
  let Idx := Σ ρ : Bases, Fin (samples b (active c ρ.val).card)
  have spend : (Fintype.card Idx : ℝ) ≤ (2:ℝ)^d := by
    have h := class_cost (b:=b) c hc
    dsimp only at h
    simp only [Idx,Fintype.card_sigma,Fintype.card_fin]
    have sumEq : (∑ ρ : Bases, samples b (active c ρ.val).card) = ∑ ρ ∈ Bases, samples b (active c ρ).card := by
      exact Finset.sum_attach Bases (fun ρ => samples b (active c ρ).card)
    rw [sumEq]
    exact h.trans budget
  have spend' : Fintype.card Idx ≤ Fintype.card (Fin d → Bool) := by
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact_mod_cast spend
  let place : Idx ↪ (Fin d → Bool) := (Fintype.equivFin Idx).toEmbedding.trans
    ((Fin.castLEEmb spend').trans (Fintype.equivFin (Fin d → Bool)).symm.toEmbedding)
  let picked : (ρ : Bases) → Fin (samples b (active c ρ.val).card) → Equiv.Perm (Fin (width (active c ρ.val).card)) :=
    fun ρ => (blockSamples c ρ.val b).choose
  have hPicked (ρ : Bases) (x : Fin (active c ρ.val).card → Bool) :
      b ≤ (univ.filter (fun j => pairedPattern (g:=(active c ρ.val).card) (padded (active c ρ.val) ρ.val x) (picked ρ j))).card := by
    exact (blockSamples c ρ.val b).choose_spec x
  let root : Bases := ⟨normalize c 1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let dummy : Idx := ⟨root,⟨0,by dsimp [samples]; positivity⟩⟩
  let assign (α : Fin d → Bool) : Idx := if h : ∃ l : Idx, place l = α then h.choose else dummy
  have assign_place (l : Idx) : assign (place l) = l := by
    have hh : ∃ l' : Idx, place l' = place l := ⟨l,rfl⟩
    dsimp only [assign]
    rw [dif_pos hh]
    exact place.injective hh.choose_spec
  let model (l : Idx) : LabelPiece c l.1.val (n/2+2) (picked l.1 l.2) :=
    constructLabel c l.1.val (n/2+2) (picked l.1 l.2) (by
      obtain ⟨σ,_,he⟩ := Finset.mem_image.mp l.1.property
      change normalize c σ = l.1.val at he
      rw [← he]
      exact normal_active c σ) (by
        have z := Finset.card_le_univ (active c l.1.val)
        simp only [Finset.card_univ,Fintype.card_fin] at z
        dsimp [halfwidth]
        omega)
  let P (a : Fin d → Bool) := (model (assign a)).piece
  let dormant (a : Fin d → Bool) := (model (assign a)).dormant
  refine realizeHost n d b (n/2+2) (paint c) P dormant ?_ ?_ ?_
  · intro σ
    let ρ : Bases := ⟨normalize c σ,Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩
    let X := flips c σ
    have sub : X ⊆ active c ρ.val := by
      change X ⊆ active c (normalize c σ)
      rw [normalize,active_turn]
      exact Finset.filter_subset _ _
    obtain ⟨x,hx⟩ := x_exists (active c ρ.val) X sub
    have σeq : ρ.val * turn (switchSet (active c ρ.val) x) = σ := by
      rw [hx]; exact normalize_flip c σ
    let good := (univ : Finset (Fin (samples b (active c ρ.val).card))).filter
      (fun j => pairedPattern (g:=(active c ρ.val).card) (padded (active c ρ.val) ρ.val x) (picked ρ j))
    let target := univ.filter (pickedLabel P dormant σ)
    let lookup (j : Fin (samples b (active c ρ.val).card)) := place ⟨ρ,j⟩
    have hgood : b ≤ good.card := by
      unfold good
      exact hPicked ρ x
    have map_ok : Set.MapsTo lookup (↑good : Set _) (↑target : Set _) := by
      intro j hj
      have hit : pairedPattern (g:=(active c ρ.val).card) (padded (active c ρ.val) ρ.val x) (picked ρ j) := by
        simpa only [Finset.mem_coe,good,Finset.mem_filter,Finset.mem_univ,true_and] using hj
      let l : Idx := ⟨ρ,j⟩
      obtain ⟨y, hy, hyσ⟩ := (model l).hits x hit
      let a := place l
      have hassign : assign a = l := assign_place l
      have hdorm : dormant a = (model l).dormant := congrArg (fun l : Idx => (model l).dormant) hassign
      have hP : P a = (model l).piece := congrArg (fun l : Idx => (model l).piece) hassign
      have hy' : ∀ t, dormant a t → y t = false := by rw [hdorm]; exact hy
      have hp' : (P a).eval y = σ := by rw [hP,hyσ,σeq]
      change lookup j ∈ target
      simp only [target, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨y,hy',hp'⟩
    have inj : Set.InjOn lookup (↑good : Set _) := by
      intro i _ j _ h
      have hEq : (⟨ρ,i⟩ : Idx) = ⟨ρ,j⟩ := place.injective h
      exact eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
    exact hgood.trans (Finset.card_le_card_of_injOn lookup map_ok inj)
  · intro a y z t
    obtain ⟨x,ex⟩ := (model (assign a)).image y
    obtain ⟨u,eu⟩ := (model (assign a)).image z
    unfold P
    rw [ex,eu,same_image_turn,same_image_turn]
  · intro a y z hy hz eq
    exact (model (assign a)).unique y z hy hz eq


end
end PEqualNP.Outside.L_pcx_585.Upper

theorem PEqualNP.Outside.L_pcx_585 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n d b : Nat, 0 < b →
  let q := n/2
  let V := Fin n
  let Port := Option (V × V)
  let price : ℝ := (n.factorial : ℝ) * ((2+Real.sqrt 2)/4)^q
  let host := fun (strict : Bool) =>
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Port → Fin N) (D S I O : Finset (Fin N)),
      D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let sel := fun (C : Finset (Fin N)) =>
        cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
        (∀ i j, p (some (i,j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)
      let used := fun (C : Finset (Fin N)) (t : Fin q) (j : V) =>
        ∃ i : V, i.val/2 = t.val ∧ p (some (i,j)) ∈ C
      (∀ C, sel C → ∃ σ, reads C σ) ∧
      (∀ σ : Equiv.Perm V, b ≤ (D.powerset.filter (fun Z =>
        ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ)).card) ∧
      (∀ C B, sel C → sel B → C ∩ D = B ∩ D → ∀ t j, used C t j ↔ used B t j) ∧
      (strict = true → I = ∅ ∧ O = ∅ ∧ Function.Injective p ∧
        (∀ z, p z ∉ D) ∧ (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧
        ∀ σ C B, sel C → sel B → reads C σ → reads B σ → C ∩ D = B ∩ D → C = B)
  (host false → (b : ℝ)*price ≤ 2*((q+1 : Nat) : ℝ)*(2 : ℝ)^d) ∧
    (64*((b+q+1 : Nat) : ℝ)*price ≤ (2 : ℝ)^d → host true)) := by
  classical
  intro n d b hb
  dsimp only
  constructor
  · rintro ⟨N,G,w,p,D,S,I,O,hD,hbip,hlegal,hquota,hsame,_⟩
    have eqDec (m : ℕ) : (fun x y : Fin m => Classical.propDecidable (x = y)) = instDecidableEqFin m := Subsingleton.elim _ _
    try rw [eqDec n] at hlegal
    try rw [eqDec n] at hquota
    try rw [eqDec N] at hquota
    try rw [eqDec N] at hsame
    have hl : ∀ C, PEqualNP.Outside.L_pcx_585.Lower.sel G w I O C →
        ∃ σ, PEqualNP.Outside.L_pcx_585.Lower.reads p C σ := by
      intro C hc
      exact hlegal C hc
    have same' : ∀ C B, PEqualNP.Outside.L_pcx_585.Lower.sel G w I O C →
        PEqualNP.Outside.L_pcx_585.Lower.sel G w I O B → C ∩ D = B ∩ D →
        ∀ t j, PEqualNP.Outside.L_pcx_585.Lower.used p C t j ↔ PEqualNP.Outside.L_pcx_585.Lower.used p B t j := by
      exact hsame
    have quota' := PEqualNP.Outside.L_pcx_585.Lower.lower_main n N d b G w p D S I O hD hbip hl
    have result : (b:ℝ)*((n.factorial:ℝ)*PEqualNP.Outside.L_pcx_585.Exposure.average^(n/2)) ≤
        2 * ((n/2:Nat)+1:ℝ) * (2:ℝ)^d := by
      apply quota' _ same'
      intro σ
      have h := hquota σ
      convert h using 1
      apply congrArg Finset.card
      ext Z
      simp only [Finset.mem_filter]
      rfl
    simpa only [Nat.cast_add,Nat.cast_one] using result
  · intro h
    exact PEqualNP.Outside.L_pcx_585.Upper.upper_main n d b hb h
