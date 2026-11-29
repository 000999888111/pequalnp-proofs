import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

namespace PEqualNP.Outside.L_meta_69725_aux

private lemma mod_eq_add_contra {m a X : Nat} (hm : 2 ≤ m) (hX1 : 1 ≤ X) (hX2 : X < m)
    (heq : (a + X) % m = a % m) : False := by
  have h1 : (a % m + X) % m = a % m := by rw [Nat.mod_add_mod]; exact heq
  have hr : a % m < m := Nat.mod_lt a (by omega)
  by_cases hlt : a % m + X < m
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · have h2 : (a % m + X) % m = a % m + X - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2] at h1; omega

private lemma perm_eq_one_of_le {q : Nat} (π : Equiv.Perm (Fin q))
    (hle : ∀ i : Fin q, (π i).val ≤ i.val) : ∀ i : Fin q, π i = i := by
  have hsum : ∑ i : Fin q, (π i).val = ∑ i : Fin q, i.val :=
    Equiv.sum_comp π (fun i : Fin q => i.val)
  intro i0
  by_contra hne
  have hlt : (π i0).val < i0.val := lt_of_le_of_ne (hle i0) (fun h => hne (Fin.ext h))
  have hslt : ∑ i : Fin q, (π i).val < ∑ i : Fin q, i.val :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨i0, Finset.mem_univ i0, hlt⟩
  omega

private lemma step_perm_eq {q : Nat} (g1 g2 : Equiv.Perm (Fin q))
    (hforw : ∀ i j : Fin q, i < j → g1 i ≠ g2 j) : g1 = g2 := by
  let π : Equiv.Perm (Fin q) := g1.trans g2.symm
  have hle : ∀ i : Fin q, (π i).val ≤ i.val := by
    intro i
    by_contra hgt
    have hlt : i < π i := Fin.lt_def.mpr (by omega)
    have hneq := hforw i (π i) hlt
    apply hneq
    dsimp [π]
    exact (Equiv.apply_symm_apply g2 (g1 i)).symm
  apply Equiv.ext; intro i
  have hfix := perm_eq_one_of_le π hle i
  have h2 := congrArg g2 hfix
  dsimp [π] at h2
  rwa [Equiv.apply_symm_apply] at h2

open Classical in
private lemma main_thm (q m l : Nat) (hq : 2 ≤ q) (hl : 0 < l) (hm : 2 * (l - 1) * (q - 1) + 2 ≤ m) :
    let C := Fin q
    let V := C × Fin m
    let E := fun s : Fin l => (Finset.univ : Finset (V × V)).filter (fun e =>
      let u := e.1
      let v := e.2
      let a := u.2.val + 2 * s.val * (v.1.val - u.1.val)
      u.1 < v.1 ∧ (v.2.val = a % m ∨ v.2.val = (a + 1) % m))
    (∀ s t : Fin l, s ≠ t → Disjoint (E s) (E t)) ∧
    ∀ s : Fin l,
      (∀ i j : C, i < j →
        ((E s).filter (fun e => e.1.1 = i ∧ e.2.1 = j)).card = 2 * m) ∧
      ∀ y : V → C, (¬ ∃ g : Equiv.Perm C, ∀ u : V, y u = g u.1) →
        2 ≤ ((E s).filter (fun e => y e.1 = y e.2)).card := by
  intro C V E
  have hm2 : 2 ≤ m := by omega
  have hdisj : ∀ s t : Fin l, s ≠ t → Disjoint (E s) (E t) := by
    have hlt_disj : ∀ s t : Fin l, s.val < t.val → Disjoint (E s) (E t) := by
      intro s t hst
      rw [Finset.disjoint_left]
      intro e hes het
      rcases Finset.mem_filter.mp hes with ⟨_, huv, hs_mod⟩
      rcases Finset.mem_filter.mp het with ⟨_, _, ht_mod⟩
      let d := e.2.1.val - e.1.1.val
      have hd1 : 1 ≤ d := by have := Fin.lt_def.mp huv; dsimp [d]; omega
      have hd2 : d ≤ q - 1 := by have := e.2.1.isLt; dsimp [d]; omega
      have hts1 : 1 ≤ t.val - s.val := by omega
      have hts2 : t.val - s.val ≤ l - 1 := by have := t.isLt; omega
      let Δ := 2 * (t.val - s.val) * d
      have hΔ1 : 2 ≤ Δ := by
        have h1 : 1 ≤ (t.val - s.val) * d := Nat.mul_pos hts1 hd1
        dsimp [Δ]; rw [Nat.mul_assoc]; omega
      have hΔ2 : Δ ≤ 2 * (l - 1) * (q - 1) := by
        dsimp [Δ]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hts2) hd2
      have hdiff : e.1.2.val + 2 * t.val * d = e.1.2.val + 2 * s.val * d + Δ := by
        dsimp [Δ]
        have h1 : t.val = s.val + (t.val - s.val) := by omega
        calc e.1.2.val + 2 * t.val * d
            = e.1.2.val + 2 * (s.val + (t.val - s.val)) * d := by rw [← h1]
          _ = e.1.2.val + 2 * s.val * d + 2 * (t.val - s.val) * d := by
              rw [Nat.mul_add, Nat.add_mul, Nat.add_assoc]
      rcases hs_mod with h1 | h1 <;> rcases ht_mod with h2 | h2
      · have heq : (e.1.2.val + 2 * s.val * d + Δ) % m = (e.1.2.val + 2 * s.val * d) % m := by
          rw [← hdiff, ← h2, h1]
        exact mod_eq_add_contra hm2 (by omega) (by omega) heq
      · have heq : (e.1.2.val + 2 * s.val * d + (Δ + 1)) % m = (e.1.2.val + 2 * s.val * d) % m := by
          rw [← Nat.add_assoc, ← hdiff, ← h2, h1]
        exact mod_eq_add_contra hm2 (by omega) (by omega) heq
      · have heq : (e.1.2.val + 2 * s.val * d + 1 + (Δ - 1)) % m = (e.1.2.val + 2 * s.val * d + 1) % m := by
          have hrew : e.1.2.val + 2 * s.val * d + 1 + (Δ - 1) = e.1.2.val + 2 * t.val * d := by omega
          rw [hrew, ← h2, h1]
        exact mod_eq_add_contra hm2 (by omega) (by omega) heq
      · have heq : (e.1.2.val + 2 * s.val * d + 1 + Δ) % m = (e.1.2.val + 2 * s.val * d + 1) % m := by
          have hrew : e.1.2.val + 2 * s.val * d + 1 + Δ = e.1.2.val + 2 * t.val * d + 1 := by omega
          rw [hrew, ← h2, h1]
        exact mod_eq_add_contra hm2 (by omega) (by omega) heq
    intro s t hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hlt_disj s t hlt
    · exact (hlt_disj t s hgt).symm
  refine ⟨hdisj, fun s => ⟨?_, ?_⟩⟩
  · intro i j hij
    have hcard_dom : (Finset.univ : Finset (Fin m × Bool)).card = 2 * m := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
    rw [← hcard_dom]
    symm
    let off := 2 * s.val * (j.val - i.val)
    refine Finset.card_bij (fun (rb : Fin m × Bool) _ =>
      ((i, rb.1), (j, ⟨(rb.1.val + off + if rb.2 then 1 else 0) % m, Nat.mod_lt _ (by omega)⟩))) ?_ ?_ ?_
    · intro ⟨r, b⟩ _
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      refine ⟨hij, ?_⟩
      cases b
      · left; simp [off]
      · right; simp [off]
    · intro ⟨r1, b1⟩ _ ⟨r2, b2⟩ _ heq
      have hr : r1 = r2 := congrArg (fun p : V × V => p.1.2) heq
      subst hr
      have hv : (r1.val + off + if b1 then 1 else 0) % m = (r1.val + off + if b2 then 1 else 0) % m :=
        congrArg (fun p : V × V => p.2.2.val) heq
      cases b1 <;> cases b2
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hv
        exact False.elim (mod_eq_add_contra (X := 1) hm2 (by omega) (by omega) hv.symm)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hv
        exact False.elim (mod_eq_add_contra (X := 1) hm2 (by omega) (by omega) hv)
      · rfl
    · intro ⟨⟨i', r⟩, ⟨j', r'⟩⟩ he
      rcases Finset.mem_filter.mp he with ⟨heE, hi', hj'⟩
      rcases Finset.mem_filter.mp heE with ⟨_, _, hmod⟩
      dsimp only at hi' hj' hmod
      subst hi'; subst hj'
      rcases hmod with h0 | h1
      · refine ⟨(r, false), Finset.mem_univ _, ?_⟩
        refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
        simpa [off] using h0.symm
      · refine ⟨(r, true), Finset.mem_univ _, ?_⟩
        refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
        simpa [off] using h1.symm
  · intro y hno
    let sh : V → V := fun u => (u.1, ⟨(u.2.val + 2 * s.val * u.1.val) % m, Nat.mod_lt _ (by omega)⟩)
    let shInv : V → V := fun u =>
      (u.1, ⟨(u.2.val + (m - (2 * s.val * u.1.val) % m)) % m, Nat.mod_lt _ (by omega)⟩)
    have hsh_left : ∀ u : V, shInv (sh u) = u := by
      intro ⟨i, r⟩
      refine Prod.ext rfl (Fin.ext ?_)
      dsimp [sh, shInv]
      rw [Nat.mod_add_mod]
      have hmod_lt : (2 * s.val * i.val) % m < m := Nat.mod_lt _ (by omega)
      have hsum : r.val + 2 * s.val * i.val + (m - (2 * s.val * i.val) % m) =
          r.val + (2 * s.val * i.val / m + 1) * m := by
        have hd := Nat.div_add_mod (2 * s.val * i.val) m
        have hmul : (2 * s.val * i.val / m + 1) * m = m * (2 * s.val * i.val / m) + m := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hsh_right : ∀ u : V, sh (shInv u) = u := by
      intro ⟨i, r⟩
      refine Prod.ext rfl (Fin.ext ?_)
      dsimp [sh, shInv]
      rw [Nat.mod_add_mod]
      have hmod_lt : (2 * s.val * i.val) % m < m := Nat.mod_lt _ (by omega)
      have hsum : r.val + (m - (2 * s.val * i.val) % m) + 2 * s.val * i.val =
          r.val + (2 * s.val * i.val / m + 1) * m := by
        have hd := Nat.div_add_mod (2 * s.val * i.val) m
        have hmul : (2 * s.val * i.val / m + 1) * m = m * (2 * s.val * i.val / m) + m := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    let E0 : Finset (V × V) := (Finset.univ : Finset (V × V)).filter (fun e =>
      e.1.1 < e.2.1 ∧ (e.2.2.val = e.1.2.val ∨ e.2.2.val = (e.1.2.val + 1) % m))
    have hsh_edge : ∀ u v : V, (u, v) ∈ E0 ↔ (sh u, sh v) ∈ E s := by
      intro ⟨i, r1⟩ ⟨j, r2⟩
      simp only [E0, E, sh, Finset.mem_filter, Finset.mem_univ, true_and]
      have hrew_all : i < j →
          ((r1.val + 2 * s.val * i.val) % m + 2 * s.val * (j.val - i.val)) % m = (r1.val + 2 * s.val * j.val) % m ∧
          ((r1.val + 2 * s.val * i.val) % m + 2 * s.val * (j.val - i.val) + 1) % m = (r1.val + 1 + 2 * s.val * j.val) % m := by
        intro hij
        have hji : 2 * s.val * i.val + 2 * s.val * (j.val - i.val) = 2 * s.val * j.val := by
          have := Fin.lt_def.mp hij
          rw [← Nat.mul_add]; congr 1; omega
        constructor
        · rw [Nat.mod_add_mod, Nat.add_assoc, hji]
        · rw [Nat.add_assoc _ _ 1, Nat.mod_add_mod]
          congr 1; omega
      constructor
      · rintro ⟨hij, hmod⟩
        obtain ⟨ha0, ha1⟩ := hrew_all hij
        refine ⟨hij, ?_⟩
        rw [ha0, ha1]
        rcases hmod with h0 | h1
        · left; rw [h0]
        · right; rw [h1, Nat.mod_add_mod]
      · rintro ⟨hij, hmod⟩
        obtain ⟨ha0, ha1⟩ := hrew_all hij
        refine ⟨hij, ?_⟩
        rw [ha0, ha1] at hmod
        have hcancel : ∀ a b : Nat, (a + 2 * s.val * j.val) % m = (b + 2 * s.val * j.val) % m → a % m = b % m := by
          intro a b heq
          have hadd : (a + 2 * s.val * j.val + (m - (2 * s.val * j.val) % m)) % m =
              (b + 2 * s.val * j.val + (m - (2 * s.val * j.val) % m)) % m := by
            rw [Nat.add_mod, heq, ← Nat.add_mod]
          have hmod_lt : (2 * s.val * j.val) % m < m := Nat.mod_lt _ (by omega)
          have hmul : (2 * s.val * j.val / m + 1) * m = m * (2 * s.val * j.val / m) + m := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
          have hd := Nat.div_add_mod (2 * s.val * j.val) m
          have ha : a + 2 * s.val * j.val + (m - (2 * s.val * j.val) % m) =
              a + (2 * s.val * j.val / m + 1) * m := by omega
          have hb : b + 2 * s.val * j.val + (m - (2 * s.val * j.val) % m) =
              b + (2 * s.val * j.val / m + 1) * m := by omega
          rw [ha, hb, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hadd
          exact hadd
        rcases hmod with h0 | h1
        · left
          have hc := hcancel r2.val r1.val h0
          rwa [Nat.mod_eq_of_lt r2.isLt, Nat.mod_eq_of_lt r1.isLt] at hc
        · right
          have hc := hcancel r2.val (r1.val + 1) h1
          rwa [Nat.mod_eq_of_lt r2.isLt] at hc
    let y' : V → C := fun u => y (sh u)
    have hno' : ¬ ∃ g : Equiv.Perm C, ∀ u : V, y' u = g u.1 := by
      rintro ⟨g, hg⟩
      apply hno; refine ⟨g, fun u => ?_⟩
      have h := hg (shInv u)
      dsimp [y'] at h
      rw [hsh_right u] at h
      exact h
    have hcard_eq : ((E s).filter (fun e => y e.1 = y e.2)).card =
        (E0.filter (fun e => y' e.1 = y' e.2)).card := by
      symm
      refine Finset.card_bij (fun e _ => (sh e.1, sh e.2)) ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨he0, hy⟩
        exact Finset.mem_filter.mpr ⟨(hsh_edge e.1 e.2).mp he0, hy⟩
      · intro e1 _ e2 _ heq
        have h1 : e1.1 = e2.1 := by
          have := congrArg (fun p : V × V => shInv p.1) heq
          rwa [hsh_left, hsh_left] at this
        have h2 : e1.2 = e2.2 := by
          have := congrArg (fun p : V × V => shInv p.2) heq
          rwa [hsh_left, hsh_left] at this
        exact Prod.ext h1 h2
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heS, hy⟩
        refine ⟨(shInv e.1, shInv e.2), ?_, Prod.ext (hsh_right e.1) (hsh_right e.2)⟩
        refine Finset.mem_filter.mpr ⟨(hsh_edge (shInv e.1) (shInv e.2)).mpr ?_, ?_⟩
        · rwa [hsh_right, hsh_right]
        · dsimp [y']; rwa [hsh_right, hsh_right]
    rw [hcard_eq]
    by_contra hlt2
    have hle1 : (E0.filter (fun e => y' e.1 = y' e.2)).card ≤ 1 := by omega
    have huniq := Finset.card_le_one.mp hle1
    let nxt : Fin m → Fin m := fun r => ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hnxt_ne : ∀ r : Fin m, nxt r ≠ r := by
      intro r heq
      have h := congrArg Fin.val heq
      dsimp [nxt] at h
      exact mod_eq_add_contra (X := 1) hm2 (by omega) (by omega) (by rw [Nat.mod_eq_of_lt r.isLt]; exact h)
    have hlayer_perm : ∀ r : Fin m, (∀ i j : C, i < j → y' (i, r) ≠ y' (j, r)) →
        ∃ g : Equiv.Perm C, ∀ i : C, y' (i, r) = g i := by
      intro r hprop
      have hinj : Function.Injective (fun i : C => y' (i, r)) := by
        intro i1 i2 heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hprop i1 i2 hlt heq
        · exact hprop i2 i1 hgt heq.symm
      exact ⟨Equiv.ofBijective (fun i => y' (i, r)) (Finite.injective_iff_bijective.mp hinj), fun _ => rfl⟩
    by_cases hall_ok : ∀ (r : Fin m) (i j : C), i < j → y' (i, r) ≠ y' (j, r)
    · let g : Fin m → Equiv.Perm C := fun r => Classical.choose (hlayer_perm r (hall_ok r))
      have hg : ∀ (r : Fin m) (i : C), y' (i, r) = g r i := fun r => Classical.choose_spec (hlayer_perm r (hall_ok r))
      have hbad_r_uniq : ∀ r1 r2 : Fin m, g r1 ≠ g (nxt r1) → g r2 ≠ g (nxt r2) → r1 = r2 := by
        intro r1 r2 h1 h2
        have hex : ∀ r : Fin m, g r ≠ g (nxt r) → ∃ i j : C, i < j ∧ y' (i, r) = y' (j, nxt r) := by
          intro r hne
          by_contra hno_e
          push_neg at hno_e
          apply hne
          exact step_perm_eq (g r) (g (nxt r)) (fun i j hij => by rw [← hg r i, ← hg (nxt r) j]; exact hno_e i j hij)
        obtain ⟨i1, j1, hij1, hy1⟩ := hex r1 h1
        obtain ⟨i2, j2, hij2, hy2⟩ := hex r2 h2
        have hm1 : ((i1, r1), (j1, nxt r1)) ∈ E0.filter (fun e => y' e.1 = y' e.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij1, Or.inr rfl⟩, hy1⟩
        have hm2' : ((i2, r2), (j2, nxt r2)) ∈ E0.filter (fun e => y' e.1 = y' e.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij2, Or.inr rfl⟩, hy2⟩
        exact congrArg (fun p : V × V => p.1.2) (huniq _ hm1 _ hm2')
      let r_bad : Fin m :=
        if hex : ∃ r : Fin m, g r ≠ g (nxt r) then Classical.choose hex else ⟨0, by omega⟩
      have hgood : ∀ r : Fin m, r ≠ r_bad → g r = g (nxt r) := by
        intro r hne
        by_contra hgr
        have hex : ∃ r' : Fin m, g r' ≠ g (nxt r') := ⟨r, hgr⟩
        have hrb : g r_bad ≠ g (nxt r_bad) := by
          dsimp [r_bad]; rw [dif_pos hex]; exact Classical.choose_spec hex
        exact hne (hbad_r_uniq r r_bad hgr hrb)
      have hwalk : ∀ t : Nat, t < m →
          g ⟨(r_bad.val + 1 + t) % m, Nat.mod_lt _ (by omega)⟩ =
            g ⟨(r_bad.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t ih =>
          intro ht
          have hprev := ih (by omega)
          let rcur : Fin m := ⟨(r_bad.val + 1 + t) % m, Nat.mod_lt _ (by omega)⟩
          have hrcur_ne : rcur ≠ r_bad := by
            intro heq
            have h := congrArg Fin.val heq
            dsimp [rcur] at h
            have h1 : (r_bad.val + (1 + t)) % m = r_bad.val % m := by
              rw [Nat.mod_eq_of_lt r_bad.isLt]; simpa [Nat.add_assoc] using h
            exact mod_eq_add_contra hm2 (by omega) (by omega) h1
          have hstep : nxt rcur = ⟨(r_bad.val + 1 + (t + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp [nxt, rcur]
            rw [Nat.mod_add_mod, Nat.add_assoc]
          rw [← hstep, ← hgood rcur hrcur_ne]
          exact hprev
      apply hno'
      refine ⟨g ⟨(r_bad.val + 1) % m, Nat.mod_lt _ (by omega)⟩, fun ⟨i, r⟩ => ?_⟩
      rw [hg r i]
      congr 1
      let t := (r.val + m - (r_bad.val + 1) % m) % m
      have ht_lt : t < m := Nat.mod_lt _ (by omega)
      have hreach : (⟨(r_bad.val + 1 + t) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = r := by
        apply Fin.ext; dsimp [t]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hlt1 : (r_bad.val + 1) % m < m := Nat.mod_lt _ (by omega)
        have hsum : (r_bad.val + 1) % m + (r.val + m - (r_bad.val + 1) % m) = r.val + m := by omega
        rw [← Nat.mod_add_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      rw [← hreach]
      exact hwalk t ht_lt
    · push_neg at hall_ok
      obtain ⟨r0, i0, j0, hij0, hy0⟩ := hall_ok
      have he0 : ((i0, r0), (j0, r0)) ∈ E0.filter (fun e => y' e.1 = y' e.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij0, Or.inl rfl⟩, hy0⟩
      have hno_other_horiz : ∀ (r : Fin m), r ≠ r0 → ∀ i j : C, i < j → y' (i, r) ≠ y' (j, r) := by
        intro r hr i j hij hyeq
        have he : ((i, r), (j, r)) ∈ E0.filter (fun e => y' e.1 = y' e.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, Or.inl rfl⟩, hyeq⟩
        exact hr (congrArg (fun p : V × V => p.1.2) (huniq _ he _ he0))
      have hno_forw : ∀ (r : Fin m) (i j : C), i < j → y' (i, r) ≠ y' (j, nxt r) := by
        intro r i j hij hyeq
        have he : ((i, r), (j, nxt r)) ∈ E0.filter (fun e => y' e.1 = y' e.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, Or.inr rfl⟩, hyeq⟩
        have hEq := huniq _ he _ he0
        have h1 : r = r0 := congrArg (fun p : V × V => p.1.2) hEq
        have h2 : nxt r = r0 := congrArg (fun p : V × V => p.2.2) hEq
        exact hnxt_ne r (h2.trans h1.symm)
      let g : ∀ r : Fin m, r ≠ r0 → Equiv.Perm C :=
        fun r hr => Classical.choose (hlayer_perm r (hno_other_horiz r hr))
      have hg : ∀ (r : Fin m) (hr : r ≠ r0) (i : C), y' (i, r) = g r hr i :=
        fun r hr => Classical.choose_spec (hlayer_perm r (hno_other_horiz r hr))
      let r_start : Fin m := nxt r0
      have hr_start_ne : r_start ≠ r0 := hnxt_ne r0
      let g0 : Equiv.Perm C := g r_start hr_start_ne
      have hwalk : ∀ (t : Nat) (ht : t < m - 1),
          ∃ hr : (⟨(r0.val + 1 + t) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠ r0,
            g ⟨(r0.val + 1 + t) % m, Nat.mod_lt _ (by omega)⟩ hr = g0 := by
        intro t
        induction t with
        | zero =>
          intro _
          exact ⟨hr_start_ne, rfl⟩
        | succ t ih =>
          intro ht
          obtain ⟨hr_prev, hg_prev⟩ := ih (by omega)
          let rcur : Fin m := ⟨(r0.val + 1 + t) % m, Nat.mod_lt _ (by omega)⟩
          let rnxt : Fin m := ⟨(r0.val + 1 + (t + 1)) % m, Nat.mod_lt _ (by omega)⟩
          have hrnxt_ne : rnxt ≠ r0 := by
            intro heq
            have h := congrArg Fin.val heq
            dsimp [rnxt] at h
            have h1 : (r0.val + (t + 2)) % m = r0.val % m := by
              rw [Nat.mod_eq_of_lt r0.isLt]
              have heq2 : r0.val + (t + 2) = r0.val + 1 + (t + 1) := by omega
              rw [heq2]; exact h
            exact mod_eq_add_contra hm2 (by omega) (by omega) h1
          have hstep : nxt rcur = rnxt := by
            apply Fin.ext; dsimp [nxt, rcur, rnxt]
            rw [Nat.mod_add_mod, Nat.add_assoc]
          have heqg : g rcur hr_prev = g rnxt hrnxt_ne := by
            apply step_perm_eq
            intro i j hij
            rw [← hg rcur hr_prev i, ← hg rnxt hrnxt_ne j, ← hstep]
            exact hno_forw rcur i j hij
          exact ⟨hrnxt_ne, heqg.symm.trans hg_prev⟩
      let r_prev : Fin m := ⟨(r0.val + 1 + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩
      obtain ⟨hr_prev_ne, hg_prev⟩ := hwalk (m - 2) (by omega)
      have hnxt_prev : nxt r_prev = r0 := by
        apply Fin.ext; dsimp [nxt, r_prev]
        rw [Nat.mod_add_mod]
        have hsum : r0.val + 1 + (m - 2) + 1 = r0.val + m := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt r0.isLt]
      have hy0_eq : ∀ k : C, y' (k, r0) = g0 k := by
        intro k
        let c := g0.symm (y' (k, r0))
        have hc : g0 c = y' (k, r0) := Equiv.apply_symm_apply g0 (y' (k, r0))
        have hck : c = k := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := hno_forw r_prev c k hlt
            rw [hnxt_prev, hg r_prev hr_prev_ne c, hg_prev, hc] at h1
            exact h1 rfl
          · have h1 := hno_forw r0 k c hgt
            have h2 : y' (c, nxt r0) = g0 c := hg r_start hr_start_ne c
            rw [h2, hc] at h1
            exact h1 rfl
        rw [← hc, hck]
      have hcontra := hy0
      rw [hy0_eq i0, hy0_eq j0] at hcontra
      exact (ne_of_lt hij0) (g0.injective hcontra)

open Classical in
private lemma main_thm_wrap (q m l : Nat) (hq : 2 ≤ q) (hl : 0 < l) (hm : 2 * (l - 1) * (q - 1) + 2 ≤ m)
    (E0 : Fin l → Finset ((Fin q × Fin m) × (Fin q × Fin m)))
    (hE0 : ∀ s : Fin l, E0 s = (Finset.univ : Finset ((Fin q × Fin m) × (Fin q × Fin m))).filter (fun e =>
      let u := e.1
      let v := e.2
      let a := u.2.val + 2 * s.val * (v.1.val - u.1.val)
      u.1 < v.1 ∧ (v.2.val = a % m ∨ v.2.val = (a + 1) % m)))
    (d1 : ∀ (s : Fin l) (i j : Fin q), DecidablePred (fun e : (Fin q × Fin m) × (Fin q × Fin m) => e.1.1 = i ∧ e.2.1 = j))
    (d2 : ∀ (y : Fin q × Fin m → Fin q), DecidablePred (fun e : (Fin q × Fin m) × (Fin q × Fin m) => y e.1 = y e.2)) :
    (∀ s t : Fin l, s ≠ t → Disjoint (E0 s) (E0 t)) ∧
    ∀ s : Fin l,
      (∀ i j : Fin q, i < j →
        (@Finset.filter _ (fun e => e.1.1 = i ∧ e.2.1 = j) (d1 s i j) (E0 s)).card = 2 * m) ∧
      ∀ y : Fin q × Fin m → Fin q, (¬ ∃ g : Equiv.Perm (Fin q), ∀ u : Fin q × Fin m, y u = g u.1) →
        2 ≤ (@Finset.filter _ (fun e => y e.1 = y e.2) (d2 y) (E0 s)).card := by
  have hE0' : E0 = fun s : Fin l => (Finset.univ : Finset ((Fin q × Fin m) × (Fin q × Fin m))).filter (fun e =>
      let u := e.1
      let v := e.2
      let a := u.2.val + 2 * s.val * (v.1.val - u.1.val)
      u.1 < v.1 ∧ (v.2.val = a % m ∨ v.2.val = (a + 1) % m)) := funext hE0
  subst hE0'
  obtain ⟨h1, h2⟩ := main_thm q m l hq hl hm
  refine ⟨h1, fun s => ⟨fun i j hij => ?_, fun y hno => ?_⟩⟩
  · rw [Subsingleton.elim (d1 s i j) (Classical.decPred _)]
    convert (h2 s).1 i j hij
  · rw [Subsingleton.elim (d2 y) (Classical.decPred _)]
    convert (h2 s).2 y hno

end PEqualNP.Outside.L_meta_69725_aux

theorem PEqualNP.Outside.L_meta_69725 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q m l : Nat), 2 ≤ q → 0 < l → 2*(l-1)*(q-1)+2 ≤ m →
  let C := Fin q
  let V := C × Fin m
  let E := fun s : Fin l => (Finset.univ : Finset (V × V)).filter (fun e =>
    let u := e.1
    let v := e.2
    let a := u.2.val + 2*s.val*(v.1.val-u.1.val)
    u.1 < v.1 ∧ (v.2.val = a % m ∨ v.2.val = (a+1) % m))
  (∀ s t : Fin l, s ≠ t → Disjoint (E s) (E t)) ∧
  ∀ s : Fin l,
    (∀ i j : C, i < j →
      ((E s).filter (fun e => e.1.1 = i ∧ e.2.1 = j)).card = 2*m) ∧
    ∀ y : V → C, (¬ ∃ g : Equiv.Perm C, ∀ u : V, y u = g u.1) →
      2 ≤ ((E s).filter (fun e => y e.1 = y e.2)).card) := by
  intro q m l hq hl hm C V E
  exact PEqualNP.Outside.L_meta_69725_aux.main_thm_wrap q m l hq hl hm E
    (fun s => by ext e; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and])
    (fun _ _ _ => _) (fun _ => _)
