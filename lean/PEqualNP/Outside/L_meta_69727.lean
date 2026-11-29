import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_meta_69727_aux

private lemma four_mul_le_sq_add (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  rcases le_total a b with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith

private lemma two_mul_half_mul_sub (t : Nat) : 2 * ((t / 2) * (t - t / 2)) = t ^ 2 / 2 := by
  have hmod : t = 2 * (t / 2) + t % 2 := (Nat.div_add_mod t 2).symm
  have hlt : t % 2 < 2 := Nat.mod_lt t (by omega)
  set k := t / 2
  set r := t % 2
  have hr : r = 0 ∨ r = 1 := by omega
  rcases hr with hr0 | hr1
  · have ht : t = 2 * k := by omega
    rw [ht]
    have h1 : 2 * k - k = k := by omega
    rw [h1]
    have h2 : (2 * k) ^ 2 = 2 * (2 * (k * k)) := by ring
    rw [h2, Nat.mul_div_right _ (by omega)]
  · have ht : t = 2 * k + 1 := by omega
    rw [ht]
    have h1 : 2 * k + 1 - k = k + 1 := by omega
    rw [h1]
    have h2 : (2 * k + 1) ^ 2 = 2 * (2 * (k * (k + 1))) + 1 := by ring
    rw [h2]
    omega

open Classical in
private lemma card_filter_univ_eq {α : Type*} (p : α → Prop)
    (ft1 ft2 : Fintype α) (d1 d2 : DecidablePred p) :
    (@Finset.filter α p d1 (@Finset.univ α ft1)).card =
    (@Finset.filter α p d2 (@Finset.univ α ft2)).card := by
  rw [Subsingleton.elim ft1 ft2, Subsingleton.elim d1 d2]

open Classical in
private lemma card_filter_filter_univ_eq {α : Type*} (p q : α → Prop)
    (ft1 ft2 : Fintype α) (dp1 dp2 : DecidablePred p) (dq1 dq2 : DecidablePred q) :
    (@Finset.filter α q dq1 (@Finset.filter α p dp1 (@Finset.univ α ft1))).card =
    (@Finset.filter α q dq2 (@Finset.filter α p dp2 (@Finset.univ α ft2))).card := by
  rw [Subsingleton.elim ft1 ft2, Subsingleton.elim dp1 dp2, Subsingleton.elim dq1 dq2]

open Classical in
private lemma sup_univ_eq {α : Type*} (ft1 ft2 : Fintype α) (f1 f2 : α → Nat)
    (h : ∀ x, f1 x = f2 x) :
    (@Finset.univ α ft1).sup f1 = (@Finset.univ α ft2).sup f2 := by
  rw [Subsingleton.elim ft1 ft2]
  exact Finset.sup_congr rfl fun x _ => h x

open Classical in
private lemma clash_mu_decomp {n q : Nat} (z w : Fin n → Fin q) :
    let sites := (Finset.univ : Finset (Fin n))
    let a := fun i : Fin q => (sites.filter (fun v => z v = i)).card
    let edges := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ z e.1 ≠ z e.2)
    let bad := (edges.filter (fun e => w e.1 = w e.2)).card
    let M := sites.filter (fun v => w v ≠ z v)
    let u := fun i : Fin q => (M.filter (fun v => z v = i)).card
    let v := fun i : Fin q => (M.filter (fun x => w x = i)).card
    (∑ i : Fin q, u i = M.card) ∧
    (∑ i : Fin q, v i = M.card) ∧
    (∀ i : Fin q, u i + v i ≤ M.card) ∧
    (2 * ∑ i : Fin q, u i * v i ≤ M.card ^ 2) ∧
    (∑ i : Fin q, v i * a i ≤ bad + ∑ i : Fin q, u i * v i) := by
  intro sites a edges bad M u v
  have hsum_u : ∑ i : Fin q, u i = M.card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := z) (s := M) (t := (Finset.univ : Finset (Fin q)))
      (fun _ _ => Finset.mem_univ _)
    exact h.symm
  have hsum_v : ∑ i : Fin q, v i = M.card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := w) (s := M) (t := (Finset.univ : Finset (Fin q)))
      (fun _ _ => Finset.mem_univ _)
    exact h.symm
  have huv_le : ∀ i : Fin q, u i + v i ≤ M.card := by
    intro i
    have hdisj : Disjoint (M.filter (fun x => z x = i)) (M.filter (fun x => w x = i)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hM : w x ≠ z x := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2
      have hzx : z x = i := (Finset.mem_filter.mp hx1).2
      have hwx : w x = i := (Finset.mem_filter.mp hx2).2
      exact hM (hwx.trans hzx.symm)
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have h2uv : 2 * ∑ i : Fin q, u i * v i ≤ M.card ^ 2 := by
    have h4 : 4 * ∑ i : Fin q, u i * v i ≤ 2 * (M.card * M.card) := by
      calc 4 * ∑ i : Fin q, u i * v i
          = ∑ i : Fin q, 4 * (u i * v i) := by rw [Finset.mul_sum]
        _ ≤ ∑ i : Fin q, (u i + v i) * (u i + v i) :=
            Finset.sum_le_sum fun i _ => four_mul_le_sq_add (u i) (v i)
        _ ≤ ∑ i : Fin q, M.card * (u i + v i) :=
            Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right (u i + v i) (huv_le i)
        _ = M.card * ∑ i : Fin q, (u i + v i) := by rw [Finset.mul_sum]
        _ = M.card * (∑ i : Fin q, u i + ∑ i : Fin q, v i) := by rw [Finset.sum_add_distrib]
        _ = 2 * (M.card * M.card) := by rw [hsum_u, hsum_v]; ring
    have hsq : M.card ^ 2 = M.card * M.card := sq M.card
    omega
  let U := sites.filter (fun x => w x = z x)
  have hu_add_U : ∀ i : Fin q, u i + (U.filter (fun x => z x = i)).card = a i := by
    intro i
    have hdisj : Disjoint (M.filter (fun x => z x = i)) (U.filter (fun x => z x = i)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, M, U, sites]
    by_cases hwx : w x = z x <;> simp [hwx]
  let MU : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ∈ M ∧ p.2 ∈ U ∧ w p.1 = w p.2)
  have hMU_le_bad : MU.card ≤ bad := by
    let φ : Fin n × Fin n → Fin n × Fin n := fun p => if p.1 < p.2 then p else (p.2, p.1)
    apply Finset.card_le_card_of_injOn φ
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hpM, hpU, hweq⟩
      have hM1 : w p.1 ≠ z p.1 := (Finset.mem_filter.mp hpM).2
      have hU2 : w p.2 = z p.2 := (Finset.mem_filter.mp hpU).2
      have hne : p.1 ≠ p.2 := fun h => hM1 (by rw [h]; exact hU2)
      have hzne : z p.1 ≠ z p.2 := fun h => hM1 (hweq.trans (hU2.trans h.symm))
      simp only [Finset.mem_coe, edges, Finset.mem_filter, Finset.mem_univ, true_and, φ]
      split_ifs with hlt
      · exact ⟨⟨hlt, hzne⟩, hweq⟩
      · have hgt : p.2 < p.1 := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
        exact ⟨⟨hgt, hzne.symm⟩, hweq.symm⟩
    · intro p1 hp1 p2 hp2 heq
      rcases Finset.mem_filter.mp hp1 with ⟨_, hp1M, hp1U, _⟩
      rcases Finset.mem_filter.mp hp2 with ⟨_, hp2M, hp2U, _⟩
      have hdisj : ∀ x ∈ M, ∀ y ∈ U, x ≠ y := fun x hx y hy hxy =>
        (Finset.mem_filter.mp hx).2 (hxy ▸ (Finset.mem_filter.mp hy).2)
      dsimp [φ] at heq
      split_ifs at heq with h1 h2 h2
      · exact heq
      · have h12 : p1.1 = p2.2 := congrArg Prod.fst heq
        exact False.elim (hdisj p1.1 hp1M p2.2 hp2U h12)
      · have h12 : p1.2 = p2.1 := congrArg Prod.fst heq
        exact False.elim (hdisj p2.1 hp2M p1.2 hp1U h12.symm)
      · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  have hMU_card : MU.card = ∑ i : Fin q, v i * (U.filter (fun y => z y = i)).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n => w p.1)
      (s := MU) (t := (Finset.univ : Finset (Fin q))) (fun _ _ => Finset.mem_univ _)
    rw [hpart]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.card_product]
    congr 1; ext ⟨x, y⟩
    simp only [MU, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨⟨hxM, hyU, hxy⟩, hwx⟩
      have hwy : w y = z y := (Finset.mem_filter.mp hyU).2
      exact ⟨⟨hxM, hwx⟩, ⟨hyU, hwy.symm.trans (hxy.symm.trans hwx)⟩⟩
    · rintro ⟨⟨hxM, hwx⟩, ⟨hyU, hzy⟩⟩
      have hwy : w y = z y := (Finset.mem_filter.mp hyU).2
      exact ⟨⟨hxM, hyU, hwx.trans (hzy.symm.trans hwy.symm)⟩, hwx⟩
  have hsum_ineq : ∑ i : Fin q, v i * a i ≤ bad + ∑ i : Fin q, u i * v i := by
    have hsplit : ∑ i : Fin q, v i * a i =
        ∑ i : Fin q, v i * (U.filter (fun y => z y = i)).card + ∑ i : Fin q, u i * v i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← hu_add_U i]; ring
    rw [hsplit, ← hMU_card]
    omega
  exact ⟨hsum_u, hsum_v, huv_le, h2uv, hsum_ineq⟩

open Classical in
private lemma main_thm (n q m : Nat) (hq : 2 ≤ q) (hm : 3 ≤ m)
    (z : Fin n → Fin q)
    (ha : ∀ i : Fin q, m ≤ ((Finset.univ : Finset (Fin n)).filter (fun v => z v = i)).card) :
    let C := Fin q
    let V := Fin n
    let W := V → C
    let sites := (Finset.univ : Finset V)
    let colors := (Finset.univ : Finset C)
    let perms := (Finset.univ : Finset (Equiv.Perm C))
    let a := fun i : C => (sites.filter (fun v => z v = i)).card
    let edges := (Finset.univ : Finset (V × V)).filter (fun e => e.1 < e.2 ∧ z e.1 ≠ z e.2)
    let bad := fun w : W => (edges.filter (fun e => w e.1 = w e.2)).card
    let d := fun w : W => n - perms.sup (fun g => (sites.filter (fun v => w v = g (z v))).card)
    (∀ w, m * d w ≤ bad w + (d w)^2 / 2) ∧
    ((∃ i j, i ≠ j ∧ a i = m ∧ a j = m) →
      ∀ t ≤ m, ∃ w, d w = t ∧ bad w + t^2 / 2 = m*t) ∧
    ∀ w, bad w ≤ 2*m-2 → d w ≤ 1 ∨
      (d w = 2 ∧ bad w = 2*m-2 ∧ ∃ x y : V, z x ≠ z y ∧ a (z x) = m ∧ a (z y) = m ∧
        ∃ g : Equiv.Perm C, ∀ v, w v = g (if v=x then z y else if v=y then z x else z v)) := by
  intro C V W sites colors perms a edges bad d
  have ha' : ∀ i : C, m ≤ a i := ha
  have hbad_perm : ∀ (g : Equiv.Perm C) (w : W), bad (fun v => g (w v)) = bad w := by
    intro g w
    dsimp [bad]
    congr 1; ext e
    simp only [Finset.mem_filter, g.injective.eq_iff]
  have hex_opt : ∀ w : W, ∃ g : Equiv.Perm C,
      perms.sup (fun k => (sites.filter (fun v => w v = k (z v))).card) =
        (sites.filter (fun v => w v = g (z v))).card := by
    intro w
    have hne : perms.Nonempty := ⟨1, Finset.mem_univ 1⟩
    obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image perms
      (fun k => (sites.filter (fun v => w v = k (z v))).card) hne
    refine ⟨g, le_antisymm ?_ (Finset.le_sup (f := fun k : Equiv.Perm C => (sites.filter (fun v => w v = k (z v))).card) hg)⟩
    exact Finset.sup_le fun k hk => hmax k hk
  have hcard_eq_ne : ∀ (f1 f2 : V → C),
      (sites.filter (fun v => f1 v = f2 v)).card + (sites.filter (fun v => f1 v ≠ f2 v)).card = n := by
    intro f1 f2
    have h := Finset.card_filter_add_card_filter_not (s := sites) (p := fun v => f1 v = f2 v)
    have hne : (sites.filter (fun v => ¬ f1 v = f2 v)) = (sites.filter (fun v => f1 v ≠ f2 v)) := by
      ext v; simp only [sites, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hne] at h
    dsimp [sites] at h ⊢
    rw [Fintype.card_fin] at h
    exact h
  have hd_eq_ne_of_opt : ∀ (w : W) (g : Equiv.Perm C),
      perms.sup (fun k => (sites.filter (fun v => w v = k (z v))).card) =
        (sites.filter (fun v => w v = g (z v))).card →
      d w = (sites.filter (fun v => g⁻¹ (w v) ≠ z v)).card := by
    intro w g hopt
    have hsplit := hcard_eq_ne (fun v => g⁻¹ (w v)) z
    have heq : (sites.filter (fun v => w v = g (z v))).card =
        (sites.filter (fun v => g⁻¹ (w v) = z v)).card := by
      congr 1; ext v
      simp only [sites, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv; rw [hv]; simp
      · intro hv; rw [← hv]; simp
    dsimp [d]; rw [hopt, heq, ← hsplit, Nat.add_sub_cancel_left]; convert rfl
  have hpart1 : ∀ w : W, m * d w ≤ bad w + (d w) ^ 2 / 2 := by
    intro w
    obtain ⟨g, hopt⟩ := hex_opt w
    let w' : W := fun v => g⁻¹ (w v)
    have hdw : d w = (sites.filter (fun v => w' v ≠ z v)).card := hd_eq_ne_of_opt w g hopt
    have hbw : bad w' = bad w := hbad_perm g⁻¹ w
    have hdec := clash_mu_decomp z w'
    dsimp only at hdec
    obtain ⟨_, hsum_v, _, h2uv, hsum_ineq⟩ := hdec
    have hmr : m * ((Finset.univ : Finset (Fin n)).filter (fun v => w' v ≠ z v)).card ≤
        ∑ i : Fin q, (((Finset.univ : Finset (Fin n)).filter (fun v => w' v ≠ z v)).filter (fun x => w' x = i)).card *
          ((Finset.univ : Finset (Fin n)).filter (fun v => z v = i)).card := by
      calc m * ((Finset.univ : Finset (Fin n)).filter (fun v => w' v ≠ z v)).card
          = ∑ i : Fin q, (((Finset.univ : Finset (Fin n)).filter (fun v => w' v ≠ z v)).filter (fun x => w' x = i)).card * m := by
            rw [← Finset.sum_mul, hsum_v, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (ha i)
    have huv_div : (∑ i : Fin q,
        (((Finset.univ : Finset (Fin n)).filter (fun v => w' v ≠ z v)).filter (fun v => z v = i)).card *
        (((Finset.univ : Finset (Fin n)).filter (fun v => w' v ≠ z v)).filter (fun x => w' x = i)).card) ≤
        ((Finset.univ : Finset (Fin n)).filter (fun v => w' v ≠ z v)).card ^ 2 / 2 :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h2uv)
    rw [hdw, ← hbw]
    change m * ((Finset.univ : Finset (Fin n)).filter (fun v => w' v ≠ z v)).card ≤
      (((Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ z e.1 ≠ z e.2)).filter
        (fun e => w' e.1 = w' e.2)).card +
      ((Finset.univ : Finset (Fin n)).filter (fun v => w' v ≠ z v)).card ^ 2 / 2
    exact hmr.trans (hsum_ineq.trans (Nat.add_le_add_left huv_div _))
  refine ⟨hpart1, ?_, ?_⟩
  · rintro ⟨i0, j0, hij, hai0, haj0⟩ t ht
    let Ai := sites.filter (fun v => z v = i0)
    let Aj := sites.filter (fun v => z v = j0)
    let p := t / 2
    let q' := t - t / 2
    have hp_le : p ≤ Ai.card := by change t / 2 ≤ a i0; omega
    have hq'_le : q' ≤ Aj.card := by change t - t / 2 ≤ a j0; omega
    obtain ⟨Si, hSi_sub, hSi_card⟩ := Finset.exists_subset_card_eq hp_le
    obtain ⟨Sj, hSj_sub, hSj_card⟩ := Finset.exists_subset_card_eq hq'_le
    have hSi_z : ∀ v ∈ Si, z v = i0 := fun v hv => (Finset.mem_filter.mp (hSi_sub hv)).2
    have hSj_z : ∀ v ∈ Sj, z v = j0 := fun v hv => (Finset.mem_filter.mp (hSj_sub hv)).2
    have hSiSj_disj : Disjoint Si Sj := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      exact hij ((hSi_z v h1).symm.trans (hSj_z v h2))
    let w : W := fun v => if v ∈ Si then j0 else if v ∈ Sj then i0 else z v
    have hw_ne_z : ∀ v, w v ≠ z v ↔ v ∈ Si ∪ Sj := by
      intro v
      dsimp [w]
      by_cases h1 : v ∈ Si
      · rw [if_pos h1, hSi_z v h1]
        simp [h1, hij.symm]
      · by_cases h2 : v ∈ Sj
        · rw [if_neg h1, if_pos h2, hSj_z v h2]
          simp [h2, hij]
        · rw [if_neg h1, if_neg h2]
          simp [h1, h2]
    have hdis_one : (sites.filter (fun v => w v ≠ z v)).card = t := by
      have hfilt : sites.filter (fun v => w v ≠ z v) = Si ∪ Sj := by
        ext v; simp [sites, hw_ne_z]
      rw [hfilt, Finset.card_union_of_disjoint hSiSj_disj, hSi_card, hSj_card]
      dsimp [p, q']; omega
    have hdis_ge : ∀ g : Equiv.Perm C, t ≤ (sites.filter (fun v => w v ≠ g (z v))).card := by
      intro g
      by_cases hg1 : g = 1
      · subst hg1
        simp only [Equiv.Perm.coe_one, id_eq]
        exact le_of_eq hdis_one.symm
      · by_cases hex : ∃ k : C, k ≠ i0 ∧ k ≠ j0 ∧ g k ≠ k
        · obtain ⟨k, hki, hkj, hgk⟩ := hex
          have hsub : sites.filter (fun v => z v = k) ⊆ sites.filter (fun v => w v ≠ g (z v)) := by
            intro v hv
            have hzk : z v = k := (Finset.mem_filter.mp hv).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hv1 : v ∉ Si := fun h => hki (hzk.symm.trans (hSi_z v h))
            have hv2 : v ∉ Sj := fun h => hkj (hzk.symm.trans (hSj_z v h))
            dsimp [w]; rw [if_neg hv1, if_neg hv2, hzk]; exact hgk.symm
          have hle := Finset.card_le_card hsub
          have hak : m ≤ (sites.filter (fun v => z v = k)).card := ha' k
          exact ht.trans (hak.trans hle)
        · push_neg at hex
          have hgi_ne_i : g i0 ≠ i0 := by
            intro hgi
            have hgj : g j0 = j0 := by
              by_contra hne
              have hne_i : g j0 ≠ i0 := fun h => hij (g.injective (hgi.trans h.symm))
              have hfix := hex (g j0) hne_i hne
              exact hne (g.injective hfix)
            apply hg1; apply Equiv.ext; intro k
            by_cases h1 : k = i0
            · rw [h1, hgi]; rfl
            · by_cases h2 : k = j0
              · rw [h2, hgj]; rfl
              · exact hex k h1 h2
          have hgi : g i0 = j0 := by
            by_contra hne
            have hfix := hex (g i0) hgi_ne_i hne
            exact hgi_ne_i (g.injective hfix)
          have hgj : g j0 = i0 := by
            by_contra hne
            have hne_j : g j0 ≠ j0 := fun h => hij (g.injective (hgi.trans h.symm))
            have hfix := hex (g j0) hne hne_j
            exact hne_j (g.injective hfix)
          have hsub : (Ai \ Si) ∪ (Aj \ Sj) ⊆ sites.filter (fun v => w v ≠ g (z v)) := by
            intro v hv
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases Finset.mem_union.mp hv with h1 | h2
            · rcases Finset.mem_sdiff.mp h1 with ⟨hvA, hvS⟩
              have hzv : z v = i0 := (Finset.mem_filter.mp hvA).2
              have hvSj : v ∉ Sj := fun h => hij (hzv.symm.trans (hSj_z v h))
              dsimp [w]; rw [if_neg hvS, if_neg hvSj, hzv, hgi]; exact hij
            · rcases Finset.mem_sdiff.mp h2 with ⟨hvA, hvS⟩
              have hzv : z v = j0 := (Finset.mem_filter.mp hvA).2
              have hvSi : v ∉ Si := fun h => hij ((hSi_z v h).symm.trans hzv)
              dsimp [w]; rw [if_neg hvSi, if_neg hvS, hzv, hgj]; exact hij.symm
          have hdisjA : Disjoint (Ai \ Si) (Aj \ Sj) := by
            rw [Finset.disjoint_left]
            intro v h1 h2
            exact hij ((Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2.symm.trans
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisjA, Finset.card_sdiff_of_subset hSi_sub,
            Finset.card_sdiff_of_subset hSj_sub, hSi_card, hSj_card] at hle
          have hAi_c : Ai.card = m := hai0
          have hAj_c : Aj.card = m := haj0
          rw [hAi_c, hAj_c] at hle
          dsimp [p, q'] at hle
          exact (by omega : t ≤ (m - t / 2) + (m - (t - t / 2))).trans hle
    have hn_ge_t : t ≤ n := by
      have hle : Ai.card ≤ n := by
        calc Ai.card ≤ sites.card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = n := by rw [Finset.card_univ, Fintype.card_fin]
      have hAi_c : Ai.card = m := hai0
      omega
    have hsup_eq : perms.sup (fun g => (sites.filter (fun v => w v = g (z v))).card) = n - t := by
      apply le_antisymm
      · apply Finset.sup_le; intro g _
        have hsp := hcard_eq_ne w (fun v => g (z v))
        have hdg := hdis_ge g
        omega
      · have hle := Finset.le_sup (f := fun g : Equiv.Perm C => (sites.filter (fun v => w v = g (z v))).card)
          (Finset.mem_univ (1 : Equiv.Perm C))
        have hsp := hcard_eq_ne w z
        have h1 : n - t ≤ (sites.filter (fun v => w v = z v)).card := by omega
        simpa [Equiv.Perm.coe_one, id_eq] using h1.trans hle
    have hdw : d w = t := by dsimp [d]; rw [hsup_eq]; omega
    let P1 := Si ×ˢ (Aj \ Sj)
    let P2 := Sj ×ˢ (Ai \ Si)
    have hP_disj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact Finset.disjoint_left.mp hSiSj_disj (Finset.mem_product.mp hx1).1 (Finset.mem_product.mp hx2).1
    let φ : V × V → V × V := fun e => if e.1 < e.2 then e else (e.2, e.1)
    have hbad_eq : bad w = (P1 ∪ P2).card := by
      symm
      refine Finset.card_bij (fun e _ => φ e) ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · rcases Finset.mem_product.mp h1 with ⟨he1, he2⟩
          rcases Finset.mem_sdiff.mp he2 with ⟨he2A, he2S⟩
          have hz1 : z e.1 = i0 := hSi_z e.1 he1
          have hz2 : z e.2 = j0 := (Finset.mem_filter.mp he2A).2
          have hne : e.1 ≠ e.2 := fun h => hij (hz1.symm.trans (h ▸ hz2))
          have hw1 : w e.1 = j0 := by dsimp [w]; rw [if_pos he1]
          have hw2 : w e.2 = j0 := by
            have hnot1 : e.2 ∉ Si := fun h => hij ((hSi_z e.2 h).symm.trans hz2)
            dsimp [w]; rw [if_neg hnot1, if_neg he2S, hz2]
          simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, φ]
          split_ifs with hlt
          · exact ⟨⟨hlt, hz1.symm ▸ hz2.symm ▸ hij⟩, hw1.trans hw2.symm⟩
          · exact ⟨⟨lt_of_le_of_ne (le_of_not_gt hlt) hne.symm, hz1.symm ▸ hz2.symm ▸ hij.symm⟩, hw2.trans hw1.symm⟩
        · rcases Finset.mem_product.mp h2 with ⟨he1, he2⟩
          rcases Finset.mem_sdiff.mp he2 with ⟨he2A, he2S⟩
          have hz1 : z e.1 = j0 := hSj_z e.1 he1
          have hz2 : z e.2 = i0 := (Finset.mem_filter.mp he2A).2
          have hne : e.1 ≠ e.2 := fun h => hij.symm (hz1.symm.trans (h ▸ hz2))
          have hw1 : w e.1 = i0 := by
            have hnot1 : e.1 ∉ Si := Finset.disjoint_right.mp hSiSj_disj he1
            dsimp [w]; rw [if_neg hnot1, if_pos he1]
          have hw2 : w e.2 = i0 := by
            have hnot2 : e.2 ∉ Sj := fun h => hij (hz2.symm.trans (hSj_z e.2 h))
            dsimp [w]; rw [if_neg he2S, if_neg hnot2, hz2]
          simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, φ]
          split_ifs with hlt
          · exact ⟨⟨hlt, hz1.symm ▸ hz2.symm ▸ hij.symm⟩, hw1.trans hw2.symm⟩
          · exact ⟨⟨lt_of_le_of_ne (le_of_not_gt hlt) hne.symm, hz1.symm ▸ hz2.symm ▸ hij⟩, hw2.trans hw1.symm⟩
      · intro e1 he1 e2 he2 heq
        have h1_in : e1.1 ∈ Si ∪ Sj ∧ e1.2 ∉ Si ∪ Sj := by
          rcases Finset.mem_union.mp he1 with h | h
          · rcases Finset.mem_product.mp h with ⟨ha1, hb1⟩
            rcases Finset.mem_sdiff.mp hb1 with ⟨hbA, hbS⟩
            have hzb : z e1.2 = j0 := (Finset.mem_filter.mp hbA).2
            exact ⟨Finset.mem_union_left _ ha1, fun hm => by
              rcases Finset.mem_union.mp hm with h' | h'
              · exact hij ((hSi_z _ h').symm.trans hzb)
              · exact hbS h'⟩
          · rcases Finset.mem_product.mp h with ⟨ha1, hb1⟩
            rcases Finset.mem_sdiff.mp hb1 with ⟨hbA, hbS⟩
            have hzb : z e1.2 = i0 := (Finset.mem_filter.mp hbA).2
            exact ⟨Finset.mem_union_right _ ha1, fun hm => by
              rcases Finset.mem_union.mp hm with h' | h'
              · exact hbS h'
              · exact hij (hzb.symm.trans (hSj_z _ h'))⟩
        have h2_in : e2.1 ∈ Si ∪ Sj ∧ e2.2 ∉ Si ∪ Sj := by
          rcases Finset.mem_union.mp he2 with h | h
          · rcases Finset.mem_product.mp h with ⟨ha2, hb2⟩
            rcases Finset.mem_sdiff.mp hb2 with ⟨hbA, hbS⟩
            have hzb : z e2.2 = j0 := (Finset.mem_filter.mp hbA).2
            exact ⟨Finset.mem_union_left _ ha2, fun hm => by
              rcases Finset.mem_union.mp hm with h' | h'
              · exact hij ((hSi_z _ h').symm.trans hzb)
              · exact hbS h'⟩
          · rcases Finset.mem_product.mp h with ⟨ha2, hb2⟩
            rcases Finset.mem_sdiff.mp hb2 with ⟨hbA, hbS⟩
            have hzb : z e2.2 = i0 := (Finset.mem_filter.mp hbA).2
            exact ⟨Finset.mem_union_right _ ha2, fun hm => by
              rcases Finset.mem_union.mp hm with h' | h'
              · exact hbS h'
              · exact hij (hzb.symm.trans (hSj_z _ h'))⟩
        dsimp [φ] at heq
        split_ifs at heq with h1 h2 h2
        · exact heq
        · have h12 : e1.1 = e2.2 := congrArg Prod.fst heq
          exact False.elim (h2_in.2 (h12 ▸ h1_in.1))
        · have h12 : e1.2 = e2.1 := congrArg Prod.fst heq
          exact False.elim (h1_in.2 (h12.symm ▸ h2_in.1))
        · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨hedge, hweq⟩
        rcases Finset.mem_filter.mp hedge with ⟨_, hlt, hzne⟩
        by_cases h1i : e.1 ∈ Si
        · have hw1 : w e.1 = j0 := by dsimp [w]; rw [if_pos h1i]
          have h2ni : e.2 ∉ Si := fun h => hzne ((hSi_z _ h1i).trans (hSi_z _ h).symm)
          have h2nj : e.2 ∉ Sj := by
            intro h
            have hw2 : w e.2 = i0 := by dsimp [w]; rw [if_neg h2ni, if_pos h]
            exact hij (hw2.symm.trans (hweq.symm.trans hw1))
          have hz2 : z e.2 = j0 := by
            have hw2 : w e.2 = z e.2 := by dsimp [w]; rw [if_neg h2ni, if_neg h2nj]
            exact hw2.symm.trans (hweq.symm.trans hw1)
          refine ⟨e, Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2⟩, h2nj⟩⟩), ?_⟩
          dsimp [φ]; rw [if_pos hlt]
        · by_cases h1j : e.1 ∈ Sj
          · have hw1 : w e.1 = i0 := by dsimp [w]; rw [if_neg h1i, if_pos h1j]
            have h2nj : e.2 ∉ Sj := fun h => hzne ((hSj_z _ h1j).trans (hSj_z _ h).symm)
            have h2ni : e.2 ∉ Si := by
              intro h
              have hw2 : w e.2 = j0 := by dsimp [w]; rw [if_pos h]
              exact hij (hw1.symm.trans (hweq.trans hw2))
            have hz2 : z e.2 = i0 := by
              have hw2 : w e.2 = z e.2 := by dsimp [w]; rw [if_neg h2ni, if_neg h2nj]
              exact hw2.symm.trans (hweq.symm.trans hw1)
            refine ⟨e, Finset.mem_union_right _ (Finset.mem_product.mpr ⟨h1j, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2⟩, h2ni⟩⟩), ?_⟩
            dsimp [φ]; rw [if_pos hlt]
          · have hw1 : w e.1 = z e.1 := by dsimp [w]; rw [if_neg h1i, if_neg h1j]
            by_cases h2i : e.2 ∈ Si
            · have hw2 : w e.2 = j0 := by dsimp [w]; rw [if_pos h2i]
              have hz1 : z e.1 = j0 := hw1.symm.trans (hweq.trans hw2)
              refine ⟨(e.2, e.1), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h2i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1⟩, h1j⟩⟩), ?_⟩
              dsimp [φ]; rw [if_neg (not_lt.mpr (le_of_lt hlt))]
            · by_cases h2j : e.2 ∈ Sj
              · have hw2 : w e.2 = i0 := by dsimp [w]; rw [if_neg h2i, if_pos h2j]
                have hz1 : z e.1 = i0 := hw1.symm.trans (hweq.trans hw2)
                refine ⟨(e.2, e.1), Finset.mem_union_right _ (Finset.mem_product.mpr ⟨h2j, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1⟩, h1i⟩⟩), ?_⟩
                dsimp [φ]; rw [if_neg (not_lt.mpr (le_of_lt hlt))]
              · have hw2 : w e.2 = z e.2 := by dsimp [w]; rw [if_neg h2i, if_neg h2j]
                exact False.elim (hzne (hw1.symm.trans (hweq.trans hw2)))
    rw [Finset.card_union_of_disjoint hP_disj, Finset.card_product, Finset.card_product,
      Finset.card_sdiff_of_subset hSi_sub, Finset.card_sdiff_of_subset hSj_sub, hSi_card, hSj_card] at hbad_eq
    have hAi_c : Ai.card = m := hai0
    have hAj_c : Aj.card = m := haj0
    rw [hAi_c, hAj_c] at hbad_eq
    refine ⟨w, hdw, ?_⟩
    rw [hbad_eq, ← two_mul_half_mul_sub t]
    have hpq : p + q' = t := by dsimp [p, q']; omega
    have hpm : p ≤ m := by dsimp [p]; omega
    have hqm : q' ≤ m := by dsimp [q']; omega
    have hmul : p * (m - q') + q' * (m - p) + 2 * (p * q') = m * (p + q') := by
      have h1 : p * (m - q') + p * q' = p * m := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hqm]
      have h2 : q' * (m - p) + q' * p = q' * m := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hpm]
      linarith [show p * q' = q' * p from Nat.mul_comm p q', show p * m + q' * m = m * (p + q') by ring]
    rw [hpq] at hmul; exact hmul
  · intro w hbad_le
    have hd_lt4 : d w < 4 := by
      by_contra hge4
      push_neg at hge4
      let Ω := ∀ i : C, {v : V // z v = i}
      have hΩ_ne : Nonempty Ω := by
        have hex : ∀ i : C, ∃ v : V, z v = i := fun i => by
          have hpos : 0 < a i := by have := ha' i; omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
          exact ⟨v, (Finset.mem_filter.mp hv).2⟩
        exact ⟨fun i => ⟨Classical.choose (hex i), Classical.choose_spec (hex i)⟩⟩
      have hΩ_pos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr hΩ_ne
      have hfib_card : ∀ i : C, Fintype.card {v : V // z v = i} = a i := by
        intro i; rw [Fintype.card_subtype]
      have hcoord1 : ∀ (i0 : C) (u : V) (hu : z u = i0),
          a i0 * (Finset.univ.filter (fun f : Ω => (f i0).1 = u)).card = Fintype.card Ω := by
        intro i0 u hu
        rw [← hfib_card i0, ← Finset.card_univ, ← Finset.card_product, ← Finset.card_univ]
        refine Finset.card_bij (fun (vf : {v : V // z v = i0} × Ω) _ =>
          fun i => if h : i = i0 then ⟨vf.1.1, h ▸ vf.1.2⟩ else vf.2 i) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ⟨v1, f1⟩ h1 ⟨v2, f2⟩ h2 heq
          have hf1 : (f1 i0).1 = u := (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).2
          have hf2 : (f2 i0).1 = u := (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).2
          have hv : v1 = v2 := by
            have := congrFun heq i0
            simp only [↓reduceDIte] at this
            exact Subtype.ext (congrArg Subtype.val this)
          have hf : f1 = f2 := by
            funext i
            by_cases hi : i = i0
            · subst hi; exact Subtype.ext (hf1.trans hf2.symm)
            · have := congrFun heq i
              simpa [hi] using this
          exact Prod.ext hv hf
        · intro f' _
          let f : Ω := fun i => if h : i = i0 then ⟨u, h ▸ hu⟩ else f' i
          refine ⟨(f' i0, f), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f]⟩⟩, ?_⟩
          funext i
          by_cases hi : i = i0
          · subst hi; simp
          · simp [f, hi]
      have hcoord2 : ∀ (i0 j0 : C), i0 ≠ j0 → ∀ (u v : V), z u = i0 → z v = j0 →
          a i0 * a j0 * (Finset.univ.filter (fun f : Ω => (f i0).1 = u ∧ (f j0).1 = v)).card = Fintype.card Ω := by
        intro i0 j0 hij u v hu hv
        rw [← hfib_card i0, ← hfib_card j0, ← Finset.card_univ, ← Finset.card_univ,
          ← Finset.card_product, ← Finset.card_product, ← Finset.card_univ]
        refine Finset.card_bij (fun (xyf : ({x : V // z x = i0} × {y : V // z y = j0}) × Ω) _ =>
          fun i => if h1 : i = i0 then ⟨xyf.1.1.1, h1 ▸ xyf.1.1.2⟩
            else if h2 : i = j0 then ⟨xyf.1.2.1, h2 ▸ xyf.1.2.2⟩
            else xyf.2 i) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ⟨⟨x1, y1⟩, f1⟩ h1 ⟨⟨x2, y2⟩, f2⟩ h2 heq
          have hf1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).2
          have hf2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).2
          have hx : x1 = x2 := by
            have := congrFun heq i0; simp only [↓reduceDIte] at this
            exact Subtype.ext (congrArg Subtype.val this)
          have hy : y1 = y2 := by
            have := congrFun heq j0; simp only [hij.symm, ↓reduceDIte] at this
            exact Subtype.ext (congrArg Subtype.val this)
          have hf : f1 = f2 := by
            funext i
            by_cases hi : i = i0
            · subst hi; exact Subtype.ext (hf1.1.trans hf2.1.symm)
            · by_cases hj : i = j0
              · subst hj; exact Subtype.ext (hf1.2.trans hf2.2.symm)
              · have := congrFun heq i; simpa [hi, hj] using this
          exact Prod.ext (Prod.ext hx hy) hf
        · intro f' _
          let f : Ω := fun i => if h1 : i = i0 then ⟨u, h1 ▸ hu⟩ else if h2 : i = j0 then ⟨v, h2 ▸ hv⟩ else f' i
          refine ⟨((f' i0, f' j0), f),
            Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, hij.symm]⟩⟩, ?_⟩
          funext i
          by_cases hi : i = i0
          · subst hi; simp
          · by_cases hj : i = j0
            · subst hj; simp [hij.symm]
            · simp [f, hi, hj]
      let Bad := edges.filter (fun e => w e.1 = w e.2)
      let cf : Ω → Nat := fun f =>
        ∑ e ∈ Bad, ((if (f (z e.1)).1 = e.1 then 1 else 0) + (if (f (z e.2)).1 = e.2 then 1 else 0))
      have hsum_cf : m * ∑ f : Ω, cf f ≤ 2 * Bad.card * Fintype.card Ω := by
        have hswap : ∑ f : Ω, cf f =
            ∑ e ∈ Bad, ((Finset.univ.filter (fun f : Ω => (f (z e.1)).1 = e.1)).card +
              (Finset.univ.filter (fun f : Ω => (f (z e.2)).1 = e.2)).card) := by
          dsimp [cf]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro e _
          rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
        rw [hswap, Finset.mul_sum]
        calc ∑ e ∈ Bad, m * ((Finset.univ.filter (fun f : Ω => (f (z e.1)).1 = e.1)).card +
                (Finset.univ.filter (fun f : Ω => (f (z e.2)).1 = e.2)).card)
            ≤ ∑ _e ∈ Bad, (2 * Fintype.card Ω) := by
              apply Finset.sum_le_sum; intro e _
              have h1 : m * (Finset.univ.filter (fun f : Ω => (f (z e.1)).1 = e.1)).card ≤ Fintype.card Ω := by
                calc m * _ ≤ a (z e.1) * _ := Nat.mul_le_mul_right _ (ha' (z e.1))
                  _ = Fintype.card Ω := hcoord1 (z e.1) e.1 rfl
              have h2 : m * (Finset.univ.filter (fun f : Ω => (f (z e.2)).1 = e.2)).card ≤ Fintype.card Ω := by
                calc m * _ ≤ a (z e.2) * _ := Nat.mul_le_mul_right _ (ha' (z e.2))
                  _ = Fintype.card Ω := hcoord1 (z e.2) e.2 rfl
              linarith
          _ = 2 * Bad.card * Fintype.card Ω := by simp [Finset.sum_const]; ring
      let Ωrep : Finset Ω := Finset.univ.filter (fun f : Ω => ¬ Function.Injective (fun i => w (f i).1))
      let Ωbij : Finset Ω := Finset.univ.filter (fun f : Ω => Function.Injective (fun i => w (f i).1))
      have hrep_ex : ∀ f ∈ Ωrep, ∃ e ∈ Bad, (f (z e.1)).1 = e.1 ∧ (f (z e.2)).1 = e.2 := by
        intro f hf
        have hnotinj := (Finset.mem_filter.mp hf).2
        unfold Function.Injective at hnotinj
        push_neg at hnotinj
        obtain ⟨i, j, hw_eq, hij⟩ := hnotinj
        have hzi : z (f i).1 = i := (f i).2
        have hzj : z (f j).1 = j := (f j).2
        have hne : (f i).1 ≠ (f j).1 := fun h => hij (hzi.symm.trans ((congrArg z h).trans hzj))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨((f i).1, (f j).1), ?_, by rw [hzi], by rw [hzj]⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by rw [hzi, hzj]; exact hij⟩, hw_eq⟩
        · refine ⟨((f j).1, (f i).1), ?_, by rw [hzj], by rw [hzi]⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, by rw [hzi, hzj]; exact hij.symm⟩, hw_eq.symm⟩
      have hrep_ub : m * m * Ωrep.card ≤ Bad.card * Fintype.card Ω := by
        have hsub : Ωrep ⊆ Bad.biUnion (fun e => Finset.univ.filter (fun f : Ω =>
            (f (z e.1)).1 = e.1 ∧ (f (z e.2)).1 = e.2)) := by
          intro f hf
          obtain ⟨e, he, h1, h2⟩ := hrep_ex f hf
          exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
        have hcard_le : Ωrep.card ≤ ∑ e ∈ Bad, (Finset.univ.filter (fun f : Ω =>
            (f (z e.1)).1 = e.1 ∧ (f (z e.2)).1 = e.2)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        calc m * m * Ωrep.card
            ≤ m * m * ∑ e ∈ Bad, (Finset.univ.filter (fun f : Ω =>
                (f (z e.1)).1 = e.1 ∧ (f (z e.2)).1 = e.2)).card := Nat.mul_le_mul_left _ hcard_le
          _ = ∑ e ∈ Bad, m * m * (Finset.univ.filter (fun f : Ω =>
                (f (z e.1)).1 = e.1 ∧ (f (z e.2)).1 = e.2)).card := by rw [Finset.mul_sum]
          _ ≤ ∑ _e ∈ Bad, Fintype.card Ω := by
              apply Finset.sum_le_sum; intro e he
              have hzne : z e.1 ≠ z e.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2
              calc m * m * _ ≤ a (z e.1) * a (z e.2) * _ :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul (ha' (z e.1)) (ha' (z e.2)))
                _ = Fintype.card Ω := hcoord2 (z e.1) (z e.2) hzne e.1 e.2 rfl rfl
          _ = Bad.card * Fintype.card Ω := by simp [Finset.sum_const]
      have hcf_rep : ∀ f ∈ Ωrep, 2 ≤ cf f := by
        intro f hf
        obtain ⟨e0, he0, h1, h2⟩ := hrep_ex f hf
        have hle := Finset.single_le_sum (f := fun e : V × V =>
            (if (f (z e.1)).1 = e.1 then 1 else 0) + (if (f (z e.2)).1 = e.2 then 1 else 0))
          (fun _ _ => Nat.zero_le _) he0
        rw [if_pos h1, if_pos h2] at hle
        exact hle
      have hcf_bij : ∀ f ∈ Ωbij, 4 ≤ cf f := by
        intro f hf
        have hinj : Function.Injective (fun i => w (f i).1) := (Finset.mem_filter.mp hf).2
        let g : Equiv.Perm C := Equiv.ofBijective (fun i => w (f i).1) (Finite.injective_iff_bijective.mp hinj)
        let Dis := sites.filter (fun v => w v ≠ g (z v))
        have hDis_ge : d w ≤ Dis.card := by
          have hsp := hcard_eq_ne w (fun v => g (z v))
          have hle := Finset.le_sup (f := fun k : Equiv.Perm C => (sites.filter (fun v => w v = k (z v))).card)
            (Finset.mem_univ g)
          dsimp [d, perms, Dis]
          calc n - (Finset.univ : Finset (Equiv.Perm C)).sup (fun k => (sites.filter (fun v => w v = k (z v))).card)
              ≤ n - (sites.filter (fun v => w v = g (z v))).card := Nat.sub_le_sub_left hle n
            _ = (sites.filter (fun v => w v ≠ g (z v))).card := by rw [← hsp, Nat.add_sub_cancel_left]
        let φ : V → V × V := fun v =>
          let u := (f (g.symm (w v))).1
          if v < u then (v, u) else (u, v)
        let Hit := Bad.filter (fun e => (f (z e.1)).1 = e.1 ∨ (f (z e.2)).1 = e.2)
        have hDis_le_Hit : Dis.card ≤ Hit.card := by
          apply Finset.card_le_card_of_injOn φ
          · intro v hv
            have hne_g : w v ≠ g (z v) := (Finset.mem_filter.mp hv).2
            let j := g.symm (w v)
            let u := (f j).1
            have hzu : z u = j := (f j).2
            have hwu : w u = w v := Equiv.apply_symm_apply g (w v)
            have hzne : z v ≠ z u := by
              intro h; apply hne_g; rw [h, hzu]; exact hwu.symm
            have hvu_ne : v ≠ u := fun h => hzne (congrArg z h)
            have hfu : (f (z u)).1 = u := by rw [hzu]
            by_cases hlt : v < u
            · have hφv : φ v = (v, u) := by dsimp [φ, u, j]; rw [if_pos hlt]
              rw [hφv]
              simp only [Finset.mem_coe, Hit, Bad, edges, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨⟨⟨hlt, hzne⟩, hwu.symm⟩, Or.inr hfu⟩
            · have hφv : φ v = (u, v) := by dsimp [φ, u, j]; rw [if_neg hlt]
              rw [hφv]
              simp only [Finset.mem_coe, Hit, Bad, edges, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨⟨⟨lt_of_le_of_ne (le_of_not_gt hlt) hvu_ne.symm, hzne.symm⟩, hwu⟩, Or.inl hfu⟩
          · intro v1 hv1 v2 hv2 heq
            have hv_not : ∀ v ∈ Dis, (f (z v)).1 ≠ v := by
              intro v hv hfv
              have hne_g : w v ≠ g (z v) := (Finset.mem_filter.mp hv).2
              apply hne_g; change w v = w (f (z v)).1; rw [hfv]
            let u1 := (f (g.symm (w v1))).1
            let u2 := (f (g.symm (w v2))).1
            have hu1 : (f (z u1)).1 = u1 := by dsimp [u1]; rw [(f (g.symm (w v1))).2]
            have hu2 : (f (z u2)).1 = u2 := by dsimp [u2]; rw [(f (g.symm (w v2))).2]
            dsimp [φ] at heq
            split_ifs at heq with h1 h2 h2
            · exact congrArg Prod.fst heq
            · have h12 : v1 = u2 := congrArg Prod.fst heq
              exact False.elim (hv_not v1 hv1 (h12 ▸ hu2))
            · have h12 : u1 = v2 := congrArg Prod.fst heq
              exact False.elim (hv_not v2 hv2 (h12 ▸ hu1))
            · exact congrArg Prod.snd heq
        have hHit_le_cf : Hit.card ≤ cf f := by
          calc Hit.card = ∑ _e ∈ Hit, 1 := by simp
            _ ≤ ∑ e ∈ Hit, ((if (f (z e.1)).1 = e.1 then 1 else 0) + (if (f (z e.2)).1 = e.2 then 1 else 0)) := by
                apply Finset.sum_le_sum; intro e he
                rcases (Finset.mem_filter.mp he).2 with h1 | h2
                · rw [if_pos h1]; omega
                · rw [if_pos h2]; omega
            _ ≤ cf f := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        omega
      have hlb_sum : 4 * Fintype.card Ω ≤ (∑ f : Ω, cf f) + 2 * Ωrep.card := by
        have hpart : (Finset.univ : Finset Ω) = Ωbij ∪ Ωrep := by
          ext f; simp only [Ωbij, Ωrep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
          exact Classical.em _
        have hdisj : Disjoint Ωbij Ωrep := by
          rw [Finset.disjoint_left]; intro f h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hsum_split : ∑ f : Ω, cf f = ∑ f ∈ Ωbij, cf f + ∑ f ∈ Ωrep, cf f := by
          rw [← Finset.sum_union hdisj, ← hpart]
        have hcard_split : Fintype.card Ω = Ωbij.card + Ωrep.card := by
          rw [← Finset.card_univ, hpart, Finset.card_union_of_disjoint hdisj]
        have h1 : 4 * Ωbij.card ≤ ∑ f ∈ Ωbij, cf f := by
          calc 4 * Ωbij.card = ∑ _f ∈ Ωbij, 4 := by simp [Finset.sum_const, Nat.mul_comm]
            _ ≤ ∑ f ∈ Ωbij, cf f := Finset.sum_le_sum hcf_bij
        have h2 : 2 * Ωrep.card ≤ ∑ f ∈ Ωrep, cf f := by
          calc 2 * Ωrep.card = ∑ _f ∈ Ωrep, 2 := by simp [Finset.sum_const, Nat.mul_comm]
            _ ≤ ∑ f ∈ Ωrep, cf f := Finset.sum_le_sum hcf_rep
        omega
      have hcontra : 4 * m * m * Fintype.card Ω ≤ (2 * m + 2) * Bad.card * Fintype.card Ω := by
        calc 4 * m * m * Fintype.card Ω
            = m * m * (4 * Fintype.card Ω) := by ring
          _ ≤ m * m * ((∑ f : Ω, cf f) + 2 * Ωrep.card) := Nat.mul_le_mul_left _ hlb_sum
          _ = m * (m * ∑ f : Ω, cf f) + 2 * (m * m * Ωrep.card) := by ring
          _ ≤ m * (2 * Bad.card * Fintype.card Ω) + 2 * (Bad.card * Fintype.card Ω) :=
              Nat.add_le_add (Nat.mul_le_mul_left m hsum_cf) (Nat.mul_le_mul_left 2 hrep_ub)
          _ = (2 * m + 2) * Bad.card * Fintype.card Ω := by ring
      have hcancel : 4 * m * m ≤ (2 * m + 2) * Bad.card :=
        Nat.le_of_mul_le_mul_right hcontra hΩ_pos
      have hBad_le : Bad.card ≤ 2 * m - 2 := hbad_le
      have hmul_le : (2 * m + 2) * Bad.card ≤ (2 * m + 2) * (2 * m - 2) :=
        Nat.mul_le_mul_left _ hBad_le
      have hprod : (2 * m + 2) * (2 * m - 2) + 4 = 4 * m * m := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
        have hsub : 2 * (3 + k) - 2 = 2 * k + 4 := by omega
        rw [hsub]; ring
      omega
    have hd_ne3 : d w ≠ 3 := by
      intro hd3
      have h1 := hpart1 w
      rw [hd3] at h1
      omega
    by_cases hd1 : d w ≤ 1
    · exact Or.inl hd1
    · right
      have hd2 : d w = 2 := by omega
      obtain ⟨g, hopt⟩ := hex_opt w
      let w' : W := fun v => g⁻¹ (w v)
      have hM_card : (sites.filter (fun v => w' v ≠ z v)).card = 2 := by
        rw [← hd_eq_ne_of_opt w g hopt]; exact hd2
      have hbw_eq : bad w' = bad w := hbad_perm g⁻¹ w
      have hdec := clash_mu_decomp z w'
      dsimp only at hdec
      obtain ⟨_, hsum_v, _, h2uv, hsum_ineq⟩ := hdec
      let M := (Finset.univ : Finset (Fin n)).filter (fun v => w' v ≠ z v)
      let u := fun i : Fin q => (M.filter (fun v => z v = i)).card
      let v := fun i : Fin q => (M.filter (fun x => w' x = i)).card
      have hM_card' : M.card = 2 := hM_card
      have hsum_v' : ∑ i : Fin q, v i = 2 := by rw [← hM_card']; exact hsum_v
      have h2uv' : 2 * ∑ i : Fin q, u i * v i ≤ 4 := by
        have h := h2uv; rw [hM_card'] at h; exact h
      have hsum_ineq' : ∑ i : Fin q, v i * a i ≤ bad w' + ∑ i : Fin q, u i * v i := hsum_ineq
      have hmr : 2 * m ≤ ∑ i : Fin q, v i * a i := by
        calc 2 * m = ∑ i : Fin q, v i * m := by rw [← Finset.sum_mul, hsum_v']
          _ ≤ ∑ i : Fin q, v i * a i := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left (v i) (ha' i)
      have hbw_le' : bad w' ≤ 2 * m - 2 := by rw [hbw_eq]; exact hbad_le
      have hbw_val : bad w' = 2 * m - 2 := by omega
      have huv_eq2 : ∑ i : Fin q, u i * v i = 2 := by omega
      have hva_eq : ∑ i : Fin q, v i * a i = 2 * m := by omega
      obtain ⟨x, y, hxy, hM_eq⟩ := Finset.card_eq_two.mp hM_card'
      have hxM : x ∈ M := by rw [hM_eq]; simp
      have hyM : y ∈ M := by rw [hM_eq]; simp
      have hwx_ne : w' x ≠ z x := (Finset.mem_filter.mp hxM).2
      have hwy_ne : w' y ≠ z y := (Finset.mem_filter.mp hyM).2
      have hu_eq : ∀ i : C, u i = (if z x = i then 1 else 0) + (if z y = i then 1 else 0) := by
        intro i
        dsimp [u]
        rw [hM_eq, Finset.card_filter, Finset.sum_pair hxy]
      have hv_eq : ∀ i : C, v i = (if w' x = i then 1 else 0) + (if w' y = i then 1 else 0) := by
        intro i
        dsimp [v]
        rw [hM_eq, Finset.card_filter, Finset.sum_pair hxy]
      have huv_eval : ∑ i : C, u i * v i =
          (if z x = w' y then 1 else 0) + (if z y = w' x then 1 else 0) := by
        have hterm : ∀ i : C, u i * v i =
            (if z x = i ∧ w' y = i then 1 else 0) + (if z y = i ∧ w' x = i then 1 else 0) := by
          intro i
          rw [hu_eq i, hv_eq i]
          by_cases h1 : z x = i <;> by_cases h2 : z y = i <;> by_cases h3 : w' x = i <;> by_cases h4 : w' y = i
          all_goals first
            | exact False.elim (hwx_ne (h3.trans h1.symm))
            | exact False.elim (hwy_ne (h4.trans h2.symm))
            | simp [h1, h2, h3, h4]
        simp_rw [hterm, Finset.sum_add_distrib]
        have hs1 : ∑ i : C, (if z x = i ∧ w' y = i then 1 else 0) = if z x = w' y then 1 else 0 := by
          by_cases h : z x = w' y
          · rw [if_pos h, Finset.sum_eq_single (z x)]
            · simp [h]
            · intro i _ hi; simp [hi.symm]
            · intro habs; exact absurd (Finset.mem_univ _) habs
          · rw [if_neg h]; apply Finset.sum_eq_zero; intro i _
            rw [if_neg]; rintro ⟨rfl, h'⟩; exact h h'.symm
        have hs2 : ∑ i : C, (if z y = i ∧ w' x = i then 1 else 0) = if z y = w' x then 1 else 0 := by
          by_cases h : z y = w' x
          · rw [if_pos h, Finset.sum_eq_single (z y)]
            · simp [h]
            · intro i _ hi; simp [hi.symm]
            · intro habs; exact absurd (Finset.mem_univ _) habs
          · rw [if_neg h]; apply Finset.sum_eq_zero; intro i _
            rw [if_neg]; rintro ⟨rfl, h'⟩; exact h h'.symm
        rw [hs1, hs2]
      rw [huv_eval] at huv_eq2
      have hzx_wy : z x = w' y := by by_contra h; rw [if_neg h] at huv_eq2; split_ifs at huv_eq2 <;> omega
      have hzy_wx : z y = w' x := by by_contra h; rw [if_neg h] at huv_eq2; split_ifs at huv_eq2 <;> omega
      have hzxy : z x ≠ z y := by rw [hzx_wy]; exact hwy_ne
      have hva_eval : ∑ i : C, v i * a i = a (z y) + a (z x) := by
        simp_rw [hv_eq, ← hzy_wx, ← hzx_wy, Nat.add_mul, Finset.sum_add_distrib]
        have hs1 : ∑ i : C, (if z y = i then 1 else 0) * a i = a (z y) := by
          rw [Finset.sum_eq_single (z y)]
          · simp
          · intro i _ hi; simp [hi.symm]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        have hs2 : ∑ i : C, (if z x = i then 1 else 0) * a i = a (z x) := by
          rw [Finset.sum_eq_single (z x)]
          · simp
          · intro i _ hi; simp [hi.symm]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        rw [hs1, hs2]
      rw [hva_eval] at hva_eq
      have hazx_ge : m ≤ a (z x) := ha' (z x)
      have hazy_ge : m ≤ a (z y) := ha' (z y)
      have hazx : a (z x) = m := by omega
      have hazy : a (z y) = m := by omega
      refine ⟨hd2, hbw_eq ▸ hbw_val, x, y, hzxy, hazx, hazy, g, fun u => ?_⟩
      have hw_u : w u = g (w' u) := by dsimp [w']; rw [Equiv.apply_symm_apply]
      rw [hw_u]; congr 1
      by_cases hux : u = x
      · subst hux; rw [if_pos rfl, ← hzy_wx]
      · rw [if_neg hux]
        by_cases huy : u = y
        · subst huy; rw [if_pos rfl, ← hzx_wy]
        · rw [if_neg huy]
          have hnotM : u ∉ M := by rw [hM_eq]; simp [hux, huy]
          by_contra hne
          exact hnotM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)

open Classical in
private lemma main_thm_wrap (n q m : Nat) (hq : 2 ≤ q) (hm : 3 ≤ m)
    (z : Fin n → Fin q)
    (a0 : Fin q → Nat) (ha0 : ∀ i, a0 i = ((Finset.univ : Finset (Fin n)).filter (fun v => z v = i)).card)
    (ha : ∀ i, m ≤ a0 i)
    (bad0 : (Fin n → Fin q) → Nat)
    (hbad0 : ∀ w, bad0 w = (((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => e.1 < e.2 ∧ z e.1 ≠ z e.2)).filter (fun e => w e.1 = w e.2)).card)
    (d0 : (Fin n → Fin q) → Nat)
    (hd0 : ∀ w, d0 w = n - (Finset.univ : Finset (Equiv.Perm (Fin q))).sup
      (fun g => ((Finset.univ : Finset (Fin n)).filter (fun v => w v = g (z v))).card)) :
    (∀ w, m * d0 w ≤ bad0 w + (d0 w)^2 / 2) ∧
    ((∃ i j, i ≠ j ∧ a0 i = m ∧ a0 j = m) →
      ∀ t ≤ m, ∃ w, d0 w = t ∧ bad0 w + t^2 / 2 = m*t) ∧
    ∀ w, bad0 w ≤ 2*m-2 → d0 w ≤ 1 ∨
      (d0 w = 2 ∧ bad0 w = 2*m-2 ∧ ∃ x y : Fin n, z x ≠ z y ∧ a0 (z x) = m ∧ a0 (z y) = m ∧
        ∃ g : Equiv.Perm (Fin q), ∀ v, w v = g (if v=x then z y else if v=y then z x else z v)) := by
  have ha0' : a0 = fun i => ((Finset.univ : Finset (Fin n)).filter (fun v => z v = i)).card := funext ha0
  have hbad0' : bad0 = fun w => (((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => e.1 < e.2 ∧ z e.1 ≠ z e.2)).filter (fun e => w e.1 = w e.2)).card := funext hbad0
  have hd0' : d0 = fun w => n - (Finset.univ : Finset (Equiv.Perm (Fin q))).sup
      (fun g => ((Finset.univ : Finset (Fin n)).filter (fun v => w v = g (z v))).card) := funext hd0
  subst ha0'; subst hbad0'; subst hd0'
  exact main_thm n q m hq hm z ha

end PEqualNP.Outside.L_meta_69727_aux

theorem PEqualNP.Outside.L_meta_69727 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q m : Nat), 2 ≤ q → 3 ≤ m →
  let C := Fin q
  let V := Fin n
  let W := V → C
  let sites := (Finset.univ : Finset V)
  let colors := (Finset.univ : Finset C)
  let perms := (Finset.univ : Finset (Equiv.Perm C))
  ∀ z : W,
    let a := fun i : C => (sites.filter (fun v => z v = i)).card
    let edges := (Finset.univ : Finset (V × V)).filter (fun e => e.1 < e.2 ∧ z e.1 ≠ z e.2)
    (∀ i, m ≤ a i) →
    let bad := fun w : W => (edges.filter (fun e => w e.1 = w e.2)).card
    let d := fun w : W => n - perms.sup (fun g => (sites.filter (fun v => w v = g (z v))).card)
    (∀ w, m * d w ≤ bad w + (d w)^2 / 2) ∧
    ((∃ i j, i ≠ j ∧ a i = m ∧ a j = m) →
      ∀ t ≤ m, ∃ w, d w = t ∧ bad w + t^2 / 2 = m*t) ∧
    ∀ w, bad w ≤ 2*m-2 → d w ≤ 1 ∨
      (d w = 2 ∧ bad w = 2*m-2 ∧ ∃ x y : V, z x ≠ z y ∧ a (z x) = m ∧ a (z y) = m ∧
        ∃ g : Equiv.Perm C, ∀ v, w v = g (if v=x then z y else if v=y then z x else z v))) := by
  intro n q m hq hm C V W sites colors perms z a edges ha bad d
  obtain ⟨h1, h2, h3⟩ := PEqualNP.Outside.L_meta_69727_aux.main_thm_wrap n q m hq hm z a
    (fun i => PEqualNP.Outside.L_meta_69727_aux.card_filter_univ_eq _ _ _ _ _)
    ha bad
    (fun w => PEqualNP.Outside.L_meta_69727_aux.card_filter_filter_univ_eq _ _ _ _ _ _ _ _)
    d
    (fun w => congrArg (n - ·) (PEqualNP.Outside.L_meta_69727_aux.sup_univ_eq _ _ _ _
      (fun g => PEqualNP.Outside.L_meta_69727_aux.card_filter_univ_eq _ _ _ _ _)))
  refine ⟨h1, h2, fun w hbad => ?_⟩
  rcases h3 w hbad with hle | ⟨hd2, hbw, x, y, hxy, hax, hay, g, hgw⟩
  · exact Or.inl hle
  · refine Or.inr ⟨hd2, hbw, x, y, hxy, hax, hay, g, fun v => ?_⟩
    rw [hgw v]; congr 1
    by_cases hvx : v = x
    · simp [hvx]
    · by_cases hvy : v = y <;> simp [hvx, hvy]
