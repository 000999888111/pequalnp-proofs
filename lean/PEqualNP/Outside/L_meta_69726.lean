import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_meta_69726_aux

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
private lemma packing_core (q m l : Nat) (hq : 2 ≤ q) (hl : 0 < l) (hm : 2 * (l - 1) * (q - 1) + 2 ≤ m) :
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
private lemma score_eq_iff_words_eq {n q : Nat} (hq : 2 ≤ q) (B : ℚ) (hB : 1 < B)
    (H G : SimpleGraph (Fin n)) :
    let words := fun (G' : SimpleGraph (Fin n)) =>
      (Finset.univ : Finset (Fin n → Fin q)).filter (fun w => ∀ u v, G'.Adj u v → w u ≠ w v)
    let score := fun (G' : SimpleGraph (Fin n)) (x : Fin n → Fin q) =>
      (words G').sum (fun w => B ^ ((Finset.univ : Finset (Fin n)).filter (fun v => x v = w v)).card)
    (∀ x : Fin n → Fin q, score H x = score G x) ↔ words H = words G := by
  intro words score
  constructor
  · intro hsc
    have hB1 : B - 1 ≠ 0 := by linarith
    have hBq : B - 1 + (q : ℚ) ≠ 0 := by
      have hqR : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      linarith
    let β : ℚ := -1 / ((B - 1) * (B - 1 + (q : ℚ)))
    let α : ℚ := β + 1 / (B - 1)
    let K : Fin q → Fin q → ℚ := fun a b => if a = b then α else β
    have horth1 : ∀ c1 c2 : Fin q,
        ∑ a : Fin q, K a c1 * (if a = c2 then B else 1) = if c1 = c2 then 1 else 0 := by
      intro c1 c2
      have hdecomp : ∀ a : Fin q,
          K a c1 * (if a = c2 then B else 1) = K a c1 * (B - 1) * (if a = c2 then 1 else 0) + K a c1 := by
        intro a; by_cases h : a = c2 <;> simp [h] <;> ring
      simp_rw [hdecomp, Finset.sum_add_distrib]
      have hs1 : ∑ a : Fin q, K a c1 * (B - 1) * (if a = c2 then 1 else 0) = K c2 c1 * (B - 1) := by
        rw [Finset.sum_eq_single c2]
        · simp
        · intro a _ ha; simp [ha]
        · intro habs; exact absurd (Finset.mem_univ c2) habs
      have hs2 : ∑ a : Fin q, K a c1 = 1 / (B - 1) + (q : ℚ) * β := by
        have hsplit : ∀ a : Fin q, K a c1 = β + (if a = c1 then 1 / (B - 1) else 0) := by
          intro a; dsimp [K, α]; by_cases h : a = c1 <;> simp [h]
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hconst : ∑ _a : Fin q, β = (q : ℚ) * β := by simp
        have hsing : ∑ a : Fin q, (if a = c1 then 1 / (B - 1) else 0) = 1 / (B - 1) := by
          rw [Finset.sum_eq_single c1]
          · simp
          · intro a _ ha; simp [ha]
          · intro habs; exact absurd (Finset.mem_univ c1) habs
        rw [hconst, hsing]; ring
      rw [hs1, hs2]
      by_cases h12 : c1 = c2
      · subst h12; simp only [K, ↓reduceIte, α, β]
        field_simp; ring
      · have h21 : c2 ≠ c1 := Ne.symm h12
        simp only [K, h12, h21, ↓reduceIte, β]
        field_simp; ring
    have horthN : ∀ w0 w : Fin n → Fin q,
        ∑ x : Fin n → Fin q,
          (∏ v : Fin n, K (x v) (w0 v)) * B ^ ((Finset.univ : Finset (Fin n)).filter (fun v => x v = w v)).card =
          if w0 = w then 1 else 0 := by
      intro w0 w
      have hpow : ∀ x : Fin n → Fin q,
          B ^ ((Finset.univ : Finset (Fin n)).filter (fun v => x v = w v)).card =
          ∏ v : Fin n, (if x v = w v then B else 1) := by
        intro x
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      simp_rw [hpow, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (v : Fin n) (a : Fin q) => K a (w0 v) * (if a = w v then B else 1))]
      simp_rw [horth1]
      by_cases hww : w0 = w
      · subst hww; simp
      · rw [if_neg hww]
        have hex : ∃ v : Fin n, w0 v ≠ w v := by
          by_contra hall; push_neg at hall; exact hww (funext hall)
        obtain ⟨v0, hv0⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ v0) (if_neg hv0)
    have hind : ∀ (G' : SimpleGraph (Fin n)) (w0 : Fin n → Fin q),
        ∑ x : Fin n → Fin q, (∏ v : Fin n, K (x v) (w0 v)) * score G' x =
        if w0 ∈ words G' then 1 else 0 := by
      intro G' w0
      dsimp [score]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [horthN]
      by_cases hmem : w0 ∈ words G'
      · rw [if_pos hmem, Finset.sum_eq_single w0]
        · simp
        · intro w _ hw; rw [if_neg hw.symm]
        · intro habs; exact absurd hmem habs
      · rw [if_neg hmem]
        apply Finset.sum_eq_zero; intro w hw
        rw [if_neg (fun (heq : w0 = w) => hmem (heq ▸ hw))]
    ext w0
    have heq : (if w0 ∈ words H then (1 : ℚ) else 0) = if w0 ∈ words G then 1 else 0 := by
      rw [← hind H w0, ← hind G w0]
      apply Finset.sum_congr rfl; intro x _; rw [hsc x]
    by_cases h1 : w0 ∈ words H <;> by_cases h2 : w0 ∈ words G <;> simp_all
  · intro heq x
    dsimp [score]; rw [heq]

open Classical in
private lemma card_lt_pairs (q : Nat) :
    ((Finset.univ : Finset (Fin q)).sum (fun i => ((Finset.univ : Finset (Fin q)).filter (fun j => i < j)).card)) =
    Nat.choose q 2 := by
  have h1 : (Finset.univ : Finset (Fin q)).sum (fun i => ((Finset.univ : Finset (Fin q)).filter (fun j => i < j)).card) =
      ((Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2)).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (s := (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2))
      (t := (Finset.univ : Finset (Fin q))) (fun _ _ => Finset.mem_univ _)
    rw [hpart]
    apply Finset.sum_congr rfl; intro i _
    refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
    · intro j1 _ j2 _ heq; exact congrArg Prod.snd heq
    · intro ⟨i', j⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hp1, hi'⟩
      dsimp at hi'; subst hi'
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp1).2⟩, rfl⟩
  rw [h1]
  have h2 : 2 * ((Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2)).card = q * (q - 1) := by
    have hlt_gt : ((Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2)).card =
        ((Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.2 < p.1)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p1 _ p2 _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro p hp; exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
    have hne : ((Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 ≠ p.2)).card =
        ((Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2)).card +
        ((Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.2 < p.1)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ne_iff_lt_or_gt
      · rw [Finset.disjoint_left]; intro p h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hdiag : ((Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 = p.2)).card = q := by
      trans (Finset.univ : Finset (Fin q)).card
      · symm
        refine Finset.card_bij (fun (i : Fin q) _ => (i, i)) ?_ ?_ ?_
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · intro i1 _ i2 _ heq; exact congrArg Prod.fst heq
        · intro ⟨i, j⟩ hp; have hij : i = j := (Finset.mem_filter.mp hp).2; subst hij; exact ⟨i, Finset.mem_univ _, rfl⟩
      · rw [Finset.card_univ, Fintype.card_fin]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q × Fin q))) (p := fun p => p.1 = p.2)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at htot
    have hne_eq : ((Finset.univ : Finset (Fin q × Fin q)).filter (fun p => ¬ p.1 = p.2)).card =
        ((Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 ≠ p.2)).card := rfl
    rw [hne_eq, hne, ← hlt_gt] at htot
    cases q with
    | zero => simp
    | succ q' =>
      simp only [Nat.add_sub_cancel]
      have hmul : (q' + 1) * q' = (q' + 1) * (q' + 1) - (q' + 1) := by
        rw [Nat.mul_succ, Nat.add_sub_cancel]
      omega
  rw [Nat.choose_two_right]
  omega

open Classical in
private lemma main_thm (n q : Nat) (hq : 2 ≤ q) (hleq : q ≤ n)
    (z : Fin n → Fin q) (hz : Function.Surjective z) (B : ℚ) (hB : 1 < B) (k : Nat) (hk : 0 < k) :
    let C := Fin q
    let V := Fin n
    let W := V → C
    let colors := (Finset.univ : Finset C)
    let sites := (Finset.univ : Finset V)
    let edges := fun G : SimpleGraph V => (Finset.univ : Finset (V × V)).filter
      (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
    let words := fun G : SimpleGraph V => (Finset.univ : Finset W).filter
      (fun w => ∀ u v, G.Adj u v → w u ≠ w v)
    let a := fun i : C => (sites.filter (fun v => z v = i)).card
    let P := colors.sum (fun i => (colors.filter (fun j => i < j)).sum (fun j => max (a i) (a j)))
    let score := fun (G : SimpleGraph V) (x : W) =>
      (words G).sum (fun w => B^((sites.filter (fun v => x v = w v)).card))
    let target := SimpleGraph.comap z (⊤ : SimpleGraph C)
    let stable := fun G : SimpleGraph V =>
      ∀ H : SimpleGraph V, H ≤ G → ((edges G) \ (edges H)).card < k →
        ∀ x : W, score H x = score target x
    ((∃ G, stable G) ↔ ∀ i, k ≤ a i) ∧
    (∀ G, stable G → k*P ≤ (edges G).card) ∧
    ∀ (l m : Nat), k = 2*l → 2*(l-1)*(q-1)+2 ≤ m → (∀ i, m ≤ a i) →
      ∃ G, stable G ∧ (edges G).card =
        k*(Nat.choose q 2 * m + (q-1)*(n-q*m)) ∧
        ((∃ c : C, ∀ i, i ≠ c → a i = m) → (edges G).card = k*P) := by
  intro C V W colors sites edges words a P score target stable
  have hwords_target : ∀ w : W, w ∈ words target ↔ ∃ g : Equiv.Perm C, ∀ v : V, w v = g (z v) := by
    intro w
    simp only [words, Finset.mem_filter, Finset.mem_univ, true_and, target, SimpleGraph.comap_adj, SimpleGraph.top_adj]
    constructor
    · intro hprop
      let rep : C → V := fun c => Classical.choose (hz c)
      have hrep : ∀ c, z (rep c) = c := fun c => Classical.choose_spec (hz c)
      let f : C → C := fun c => w (rep c)
      have hinj : Function.Injective f := by
        intro c1 c2 heq; by_contra hne
        exact hprop (rep c1) (rep c2) (by rw [hrep c1, hrep c2]; exact hne) heq
      let g : Equiv.Perm C := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
      refine ⟨g, fun v => ?_⟩
      let c0 := g.symm (w v)
      have hc0 : g c0 = w v := Equiv.apply_symm_apply g (w v)
      have hce : c0 = z v := by
        by_contra hne
        exact hprop (rep c0) v (by rw [hrep c0]; exact hne) hc0
      rw [← hce, hc0]
    · rintro ⟨g, hg⟩ u v huv
      rw [hg u, hg v]; exact g.injective.ne huv
  have hstable_iff : ∀ G : SimpleGraph V,
      stable G ↔ (G ≤ target ∧ ∀ w : W, (¬ ∃ g : Equiv.Perm C, ∀ v : V, w v = g (z v)) →
        k ≤ ((edges G).filter (fun e => w e.1 = w e.2)).card) := by
    intro G
    constructor
    · intro hst
      have hG_words : words G = words target :=
        (score_eq_iff_words_eq hq B hB G target).mp (hst G le_rfl (by simp [hk]))
      have hle_t : G ≤ target := by
        intro u v huv
        have hz_mem : z ∈ words G := by
          rw [hG_words, hwords_target]; exact ⟨1, fun _ => rfl⟩
        exact (Finset.mem_filter.mp hz_mem).2 u v huv
      refine ⟨hle_t, fun w hno => ?_⟩
      by_contra hlt
      let H : SimpleGraph V :=
        { Adj := fun u v => G.Adj u v ∧ w u ≠ w v
          symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
          loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
      have hHG : H ≤ G := fun _ _ h => h.1
      have hdiff : edges G \ edges H = (edges G).filter (fun e => w e.1 = w e.2) := by
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_filter, edges, Finset.mem_univ, true_and, H]
        by_cases h1 : e.1 < e.2 ∧ G.Adj e.1 e.2 <;> by_cases h2 : w e.1 = w e.2 <;> simp [h1, h2]
      have hH_words : words H = words target :=
        (score_eq_iff_words_eq hq B hB H target).mp (hst H hHG (by rw [hdiff]; omega))
      have hw_mem : w ∈ words H := by simp only [words, Finset.mem_filter, Finset.mem_univ, true_and]; exact fun _ _ h => h.2
      rw [hH_words, hwords_target] at hw_mem
      exact hno hw_mem
    · rintro ⟨hle_t, hbad⟩ H hHG hdiff x
      apply (score_eq_iff_words_eq hq B hB H target).mpr
      ext w
      constructor
      · intro hwH
        rw [hwords_target]
        by_contra hno
        have hsub : (edges G).filter (fun e => w e.1 = w e.2) ⊆ edges G \ edges H := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heG, hwe⟩
          refine Finset.mem_sdiff.mpr ⟨heG, fun heH => ?_⟩
          have hadjH : H.Adj e.1 e.2 := (Finset.mem_filter.mp heH).2.2
          exact (Finset.mem_filter.mp hwH).2 e.1 e.2 hadjH hwe
        have hle1 := hbad w hno
        have hle2 := Finset.card_le_card hsub
        omega
      · intro hwT
        simp only [words, Finset.mem_filter, Finset.mem_univ, true_and] at hwT ⊢
        exact fun u v huv => hwT u v (hle_t (hHG huv))
  have hnbhd : ∀ G : SimpleGraph V, stable G → ∀ (u : V) (j : C), j ≠ z u →
      k ≤ (sites.filter (fun v => z v = j ∧ G.Adj u v)).card := by
    intro G hst u j hju
    obtain ⟨hle_t, hbad⟩ := (hstable_iff G).mp hst
    let w : W := fun v => if v = u then j else z v
    have hno : ¬ ∃ g : Equiv.Perm C, ∀ v : V, w v = g (z v) := by
      rintro ⟨g, hg⟩
      obtain ⟨v0, hv0⟩ := hz j
      have hv0_ne : v0 ≠ u := fun h => hju (hv0.symm.trans (congrArg z h))
      have h1 : g (z u) = j := by have := hg u; simp [w] at this; exact this.symm
      have h2 : g (z v0) = j := by have := hg v0; dsimp [w] at this; rw [if_neg hv0_ne] at this; exact this.symm.trans hv0
      exact hju (hv0.symm.trans (g.injective (h2.trans h1.symm)))
    have hlb := hbad w hno
    let φ : V × V → V := fun e => if e.1 = u then e.2 else e.1
    have hcard_le : ((edges G).filter (fun e => w e.1 = w e.2)).card ≤
        (sites.filter (fun v => z v = j ∧ G.Adj u v)).card := by
      apply Finset.card_le_card_of_injOn φ
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heG, hwe⟩
        rcases Finset.mem_filter.mp heG with ⟨_, hlt, hadj⟩
        have hzne : z e.1 ≠ z e.2 := hle_t hadj
        by_cases h1 : e.1 = u
        · have h2 : e.2 ≠ u := fun h => ne_of_lt hlt (h1.trans h.symm)
          have hwe' : j = z e.2 := by dsimp [w] at hwe; rw [if_pos h1, if_neg h2] at hwe; exact hwe
          simp only [Finset.mem_coe, sites, Finset.mem_filter, Finset.mem_univ, true_and, φ, h1, ↓reduceIte]
          exact ⟨hwe'.symm, h1 ▸ hadj⟩
        · by_cases h2 : e.2 = u
          · have hwe' : z e.1 = j := by dsimp [w] at hwe; rw [if_neg h1, if_pos h2] at hwe; exact hwe
            simp only [Finset.mem_coe, sites, Finset.mem_filter, Finset.mem_univ, true_and, φ, h1, ↓reduceIte]
            exact ⟨hwe', h2 ▸ hadj.symm⟩
          · dsimp [w] at hwe; rw [if_neg h1, if_neg h2] at hwe; exact False.elim (hzne hwe)
      · intro e1 he1 e2 he2 heq
        have hu1 : e1.1 = u ∨ e1.2 = u := by
          rcases Finset.mem_filter.mp he1 with ⟨heG, hwe⟩
          have hzne : z e1.1 ≠ z e1.2 := hle_t (Finset.mem_filter.mp heG).2.2
          by_contra hnot; push_neg at hnot
          dsimp [w] at hwe; rw [if_neg hnot.1, if_neg hnot.2] at hwe; exact hzne hwe
        have hu2 : e2.1 = u ∨ e2.2 = u := by
          rcases Finset.mem_filter.mp he2 with ⟨heG, hwe⟩
          have hzne : z e2.1 ≠ z e2.2 := hle_t (Finset.mem_filter.mp heG).2.2
          by_contra hnot; push_neg at hnot
          dsimp [w] at hwe; rw [if_neg hnot.1, if_neg hnot.2] at hwe; exact hzne hwe
        have hlt1 : e1.1 < e1.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he1).1).2.1
        have hlt2 : e2.1 < e2.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).2.1
        dsimp [φ] at heq
        split_ifs at heq with h1 h2 h2
        · exact Prod.ext (h1.trans h2.symm) heq
        · have h2b : e2.2 = u := hu2.resolve_left h2
          rw [h1, heq] at hlt1; rw [h2b] at hlt2; exact False.elim (lt_asymm hlt1 hlt2)
        · have h1b : e1.2 = u := hu1.resolve_left h1
          rw [heq, h1b] at hlt1; rw [h2] at hlt2; exact False.elim (lt_asymm hlt1 hlt2)
        · have h1b : e1.2 = u := hu1.resolve_left h1
          have h2b : e2.2 = u := hu2.resolve_left h2
          exact Prod.ext heq (h1b.trans h2b.symm)
    exact hlb.trans hcard_le
  have hpart1 : (∃ G, stable G) ↔ ∀ i, k ≤ a i := by
    constructor
    · rintro ⟨G, hst⟩ i
      have hex_j : ∃ j : C, j ≠ i := by
        by_cases h0 : (⟨0, by omega⟩ : C) = i
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
        · exact ⟨⟨0, by omega⟩, h0⟩
      obtain ⟨j, hji⟩ := hex_j
      obtain ⟨u, hu⟩ := hz j
      have hlb := hnbhd G hst u i (by rw [hu]; exact hji.symm)
      have hsub : sites.filter (fun v => z v = i ∧ G.Adj u v) ⊆ sites.filter (fun v => z v = i) :=
        fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
      exact hlb.trans (Finset.card_le_card hsub)
    · intro hka
      refine ⟨target, (hstable_iff target).mpr ⟨le_rfl, fun w hno => ?_⟩⟩
      let M : C → C → Nat := fun i c => (sites.filter (fun v => z v = i ∧ w v = c)).card
      have hex_max : ∀ c : C, ∃ i : C, ∀ i' : C, M i' c ≤ M i c := fun c => by
        obtain ⟨i, _, hmax⟩ := Finset.exists_max_image colors (fun i => M i c) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        exact ⟨i, fun i' => hmax i' (Finset.mem_univ _)⟩
      let ic : C → C := fun c => Classical.choose (hex_max c)
      have hic : ∀ c i', M i' c ≤ M (ic c) c := fun c => Classical.choose_spec (hex_max c)
      have hpartner : ∀ (i0 : C), (∀ v : V, z v = i0 → ∃ p : V, z p ≠ i0 ∧ w p = w v) →
          a i0 ≤ ((edges target).filter (fun e => w e.1 = w e.2)).card := by
        intro i0 hp
        let φ : V → V × V := fun v =>
          if hv : z v = i0 then
            let p := Classical.choose (hp v hv)
            if v < p then (v, p) else (p, v)
          else (v, v)
        apply Finset.card_le_card_of_injOn φ
        · intro v hv
          have hzv : z v = i0 := (Finset.mem_filter.mp hv).2
          let p := Classical.choose (hp v hzv)
          have hspec : z p ≠ i0 ∧ w p = w v := Classical.choose_spec (hp v hzv)
          have hvp : v ≠ p := fun h => hspec.1 (h ▸ hzv)
          by_cases hlt : v < p
          · have hφ : φ v = (v, p) := by dsimp [φ, p]; rw [dif_pos hzv, if_pos hlt]
            rw [hφ]
            simp only [Finset.mem_coe, Finset.mem_filter, edges, Finset.mem_univ, true_and,
              target, SimpleGraph.comap_adj, SimpleGraph.top_adj]
            exact ⟨⟨hlt, hzv.symm ▸ hspec.1.symm⟩, hspec.2.symm⟩
          · have hφ : φ v = (p, v) := by dsimp [φ, p]; rw [dif_pos hzv, if_neg hlt]
            rw [hφ]
            simp only [Finset.mem_coe, Finset.mem_filter, edges, Finset.mem_univ, true_and,
              target, SimpleGraph.comap_adj, SimpleGraph.top_adj]
            exact ⟨⟨lt_of_le_of_ne (le_of_not_gt hlt) hvp.symm, hzv.symm ▸ hspec.1⟩, hspec.2⟩
        · intro v1 hv1 v2 hv2 heq
          have hz1 : z v1 = i0 := (Finset.mem_filter.mp hv1).2
          have hz2 : z v2 = i0 := (Finset.mem_filter.mp hv2).2
          let p1 := Classical.choose (hp v1 hz1)
          let p2 := Classical.choose (hp v2 hz2)
          have hp1 : z p1 ≠ i0 := (Classical.choose_spec (hp v1 hz1)).1
          have hp2 : z p2 ≠ i0 := (Classical.choose_spec (hp v2 hz2)).1
          dsimp [φ] at heq
          rw [dif_pos hz1, dif_pos hz2] at heq
          split_ifs at heq with h1 h2 h2
          · exact congrArg Prod.fst heq
          · have hf : v1 = p2 := congrArg Prod.fst heq
            exact False.elim (hp2 (hf ▸ hz1))
          · have hf : p1 = v2 := congrArg Prod.fst heq
            exact False.elim (hp1 (hf ▸ hz2))
          · exact congrArg Prod.snd heq
      by_cases hsurj : Function.Surjective ic
      · have hbij : Function.Bijective ic := (Finite.injective_iff_surjective.mpr hsurj) |> fun hinj => ⟨hinj, hsurj⟩
        let g : Equiv.Perm C := (Equiv.ofBijective ic hbij).symm
        have hgic : ∀ c : C, g (ic c) = c := fun c => Equiv.symm_apply_apply (Equiv.ofBijective ic hbij) c
        have hex_u0 : ∃ u0 : V, w u0 ≠ g (z u0) := by
          by_contra hall; push_neg at hall; exact hno ⟨g, hall⟩
        obtain ⟨u0, hu0⟩ := hex_u0
        let c0 := w u0
        let i0 := ic c0
        have hu0_ne : z u0 ≠ i0 := fun h => hu0 (by rw [h]; exact (hgic c0).symm)
        have hlb : a i0 ≤ ((edges target).filter (fun e => w e.1 = w e.2)).card := by
          apply hpartner i0
          intro v hv
          by_cases hwc : w v = c0
          · exact ⟨u0, hu0_ne, hwc.symm⟩
          · have hpos : 0 < M (ic (w v)) (w v) := by
              have h1 : 0 < M i0 (w v) := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, rfl⟩⟩
              exact lt_of_lt_of_le h1 (hic (w v) i0)
            obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
            rcases Finset.mem_filter.mp hp with ⟨_, hzp, hwp⟩
            have hne : ic (w v) ≠ i0 := fun h => hwc (hbij.1 h)
            exact ⟨p, hzp.symm ▸ hne, hwp⟩
        exact (hka i0).trans hlb
      · unfold Function.Surjective at hsurj
        push_neg at hsurj
        obtain ⟨i0, hi0⟩ := hsurj
        have hlb : a i0 ≤ ((edges target).filter (fun e => w e.1 = w e.2)).card := by
          apply hpartner i0
          intro v hv
          have hpos : 0 < M (ic (w v)) (w v) := by
            have h1 : 0 < M i0 (w v) := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, rfl⟩⟩
            exact lt_of_lt_of_le h1 (hic (w v) i0)
          obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
          rcases Finset.mem_filter.mp hp with ⟨_, hzp, hwp⟩
          exact ⟨p, hzp.symm ▸ hi0 (w v), hwp⟩
        exact (hka i0).trans hlb
  have hpart2 : ∀ G : SimpleGraph V, stable G → k * P ≤ (edges G).card := by
    intro G hst
    obtain ⟨hle_t, _⟩ := (hstable_iff G).mp hst
    let Eij : C → C → Finset (V × V) := fun i j =>
      (edges G).filter (fun e => (z e.1 = i ∧ z e.2 = j) ∨ (z e.1 = j ∧ z e.2 = i))
    have hE_part : (edges G).card =
        colors.sum (fun i => (colors.filter (fun j => i < j)).sum (fun j => (Eij i j).card)) := by
      let Pairs := (Finset.univ : Finset (C × C)).filter (fun p => p.1 < p.2)
      let key : V × V → C × C := fun e => if z e.1 < z e.2 then (z e.1, z e.2) else (z e.2, z e.1)
      have hmaps : ∀ e ∈ edges G, key e ∈ Pairs := by
        intro e he
        have hzne : z e.1 ≠ z e.2 := hle_t (Finset.mem_filter.mp he).2.2
        simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and, key]
        split_ifs with hlt
        · exact hlt
        · exact lt_of_le_of_ne (le_of_not_gt hlt) hzne.symm
      have hfib := Finset.card_eq_sum_card_fiberwise (f := key) (s := edges G) (t := Pairs) hmaps
      rw [hfib]
      have hsum_pairs : ∀ F : C × C → Nat,
          Pairs.sum F = colors.sum (fun i => (colors.filter (fun j => i < j)).sum (fun j => F (i, j))) := by
        intro F
        rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (s := Pairs) (t := colors) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro i _
        symm
        refine Finset.sum_nbij (fun j => (i, j)) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
        · intro j1 _ j2 _ heq; exact congrArg Prod.snd heq
        · intro ⟨i', j⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨hp1, hi'⟩
          dsimp at hi'; subst hi'
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp1).2⟩, rfl⟩
        · intro _ _; rfl
      rw [hsum_pairs]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j hj
      have hij : i < j := (Finset.mem_filter.mp hj).2
      congr 1; ext e
      simp only [Eij, Finset.mem_filter, key]
      constructor
      · rintro ⟨heG, hkey⟩
        refine ⟨heG, ?_⟩
        split_ifs at hkey with hlt
        · exact Or.inl ⟨congrArg Prod.fst hkey, congrArg Prod.snd hkey⟩
        · exact Or.inr ⟨congrArg Prod.snd hkey, congrArg Prod.fst hkey⟩
      · rintro ⟨heG, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · refine ⟨heG, ?_⟩; rw [if_pos (h1.symm ▸ h2.symm ▸ hij), h1, h2]
        · refine ⟨heG, ?_⟩; rw [if_neg (not_lt.mpr (le_of_lt (h1.symm ▸ h2.symm ▸ hij))), h1, h2]
    have hEij_ge : ∀ i j : C, i < j → k * max (a i) (a j) ≤ (Eij i j).card := by
      intro i j hij
      have hdir : ∀ i1 j1 : C, i1 ≠ j1 →
          k * a i1 ≤ ((edges G).filter (fun e => (z e.1 = i1 ∧ z e.2 = j1) ∨ (z e.1 = j1 ∧ z e.2 = i1))).card := by
        intro i1 j1 hij1
        let Pset := (Finset.univ : Finset (V × V)).filter (fun p => z p.1 = i1 ∧ z p.2 = j1 ∧ G.Adj p.1 p.2)
        have hPcard : k * a i1 ≤ Pset.card := by
          have hpart := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Pset)
            (t := sites.filter (fun u => z u = i1))
            (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩)
          rw [hpart]
          calc k * a i1 = (sites.filter (fun u => z u = i1)).sum (fun _ => k) := by
                simp [a, Finset.sum_const, Nat.mul_comm]
            _ ≤ _ := by
                apply Finset.sum_le_sum; intro u hu
                have hzu : z u = i1 := (Finset.mem_filter.mp hu).2
                have hlb := hnbhd G hst u j1 (by rw [hzu]; exact hij1.symm)
                have hbij : (sites.filter (fun v => z v = j1 ∧ G.Adj u v)).card =
                    (Pset.filter (fun p => p.1 = u)).card := by
                  refine Finset.card_bij (fun v _ => (u, v)) ?_ ?_ ?_
                  · intro v hv
                    rcases Finset.mem_filter.mp hv with ⟨_, hzv, hadj⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, hzv, hadj⟩, rfl⟩
                  · intro v1 _ v2 _ heq; exact congrArg Prod.snd heq
                  · intro ⟨u', v⟩ hp
                    rcases Finset.mem_filter.mp hp with ⟨hpP, hu'⟩
                    dsimp at hu'; subst hu'
                    rcases Finset.mem_filter.mp hpP with ⟨_, _, hzv, hadj⟩
                    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv, hadj⟩, rfl⟩
                rw [← hbij]; exact hlb
        let φ : V × V → V × V := fun p => if p.1 < p.2 then p else (p.2, p.1)
        have hle : Pset.card ≤ ((edges G).filter (fun e => (z e.1 = i1 ∧ z e.2 = j1) ∨ (z e.1 = j1 ∧ z e.2 = i1))).card := by
          apply Finset.card_le_card_of_injOn φ
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨_, hz1, hz2, hadj⟩
            have hne : p.1 ≠ p.2 := fun h => hij1 (hz1.symm.trans (h ▸ hz2))
            simp only [Finset.mem_coe, Finset.mem_filter, edges, Finset.mem_univ, true_and, φ]
            split_ifs with hlt
            · exact ⟨⟨hlt, hadj⟩, Or.inl ⟨hz1, hz2⟩⟩
            · exact ⟨⟨lt_of_le_of_ne (le_of_not_gt hlt) hne.symm, hadj.symm⟩, Or.inr ⟨hz2, hz1⟩⟩
          · intro p1 hp1 p2 hp2 heq
            rcases Finset.mem_filter.mp hp1 with ⟨_, hz1a, hz1b, _⟩
            rcases Finset.mem_filter.mp hp2 with ⟨_, hz2a, hz2b, _⟩
            dsimp [φ] at heq
            split_ifs at heq with h1 h2 h2
            · exact heq
            · exact False.elim (hij1 (hz1a.symm.trans ((congrArg z (congrArg Prod.fst heq)).trans hz2b)))
            · exact False.elim (hij1 (hz2a.symm.trans ((congrArg z (congrArg Prod.fst heq).symm).trans hz1b)))
            · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
        exact hPcard.trans hle
      have h1 := hdir i j (ne_of_lt hij)
      have h2 := hdir j i (ne_of_gt hij)
      have hsymm : ((edges G).filter (fun e => (z e.1 = j ∧ z e.2 = i) ∨ (z e.1 = i ∧ z e.2 = j))).card = (Eij i j).card := by
        congr 1; ext e; simp only [Eij, Finset.mem_filter]; tauto
      rw [hsymm] at h2
      rcases le_total (a i) (a j) with hle | hle
      · rw [max_eq_right hle]; exact h2
      · rw [max_eq_left hle]; exact h1
    rw [hE_part]; dsimp [P]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    exact hEij_ge i j (Finset.mem_filter.mp hj).2
  refine ⟨hpart1, hpart2, ?_⟩
  intro l m hk2l hm_lb hma
  have hl_pos : 0 < l := by omega
  have hkm : k ≤ m := by
    have hq1 : 1 ≤ q - 1 := by omega
    have hmul : l - 1 ≤ (l - 1) * (q - 1) := Nat.le_mul_of_pos_right (l - 1) hq1
    rw [Nat.mul_assoc] at hm_lb
    omega
  have hex_core : ∀ i : C, ∃ S : Finset V, S ⊆ sites.filter (fun v => z v = i) ∧ S.card = m :=
    fun i => Finset.exists_subset_card_eq (hma i)
  let CoreI : C → Finset V := fun i => Classical.choose (hex_core i)
  have hCoreI_sub : ∀ i : C, CoreI i ⊆ sites.filter (fun v => z v = i) :=
    fun i => (Classical.choose_spec (hex_core i)).1
  have hCoreI_card : ∀ i : C, (CoreI i).card = m :=
    fun i => (Classical.choose_spec (hex_core i)).2
  have hex_eqv : ∀ i : C, Nonempty (Fin m ≃ ↥(CoreI i)) := fun i =>
    Fintype.card_eq.mp (by rw [Fintype.card_fin, Fintype.card_coe, hCoreI_card i])
  let eqvI : ∀ i : C, Fin m ≃ ↥(CoreI i) := fun i => Classical.choice (hex_eqv i)
  let emb : C × Fin m → V := fun p => (eqvI p.1 p.2).1
  have hemb_z : ∀ p : C × Fin m, z (emb p) = p.1 := fun p =>
    (Finset.mem_filter.mp (hCoreI_sub p.1 (eqvI p.1 p.2).2)).2
  have hemb_inj : Function.Injective emb := by
    intro ⟨i1, r1⟩ ⟨i2, r2⟩ heq
    have hi : i1 = i2 := (hemb_z (i1, r1)).symm.trans ((congrArg z heq).trans (hemb_z (i2, r2)))
    subst hi
    exact Prod.ext rfl ((eqvI i1).injective (Subtype.ext heq))
  let Core : Finset V := Finset.univ.image emb
  have hCore_card : Core.card = q * m := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let Extra : Finset V := sites \ Core
  have hExtra_card : Extra.card = n - q * m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hCore_card]
  obtain ⟨hE_disj, hE_props⟩ := packing_core q m l hq hl_pos hm_lb
  let E : Fin l → Finset ((C × Fin m) × (C × Fin m)) := fun s =>
    (Finset.univ : Finset ((C × Fin m) × (C × Fin m))).filter (fun e =>
      let u := e.1; let v := e.2; let a0 := u.2.val + 2 * s.val * (v.1.val - u.1.val)
      u.1 < v.1 ∧ (v.2.val = a0 % m ∨ v.2.val = (a0 + 1) % m))
  let Eall : Finset ((C × Fin m) × (C × Fin m)) := (Finset.univ : Finset (Fin l)).biUnion E
  let adjCore : V → V → Prop := fun u v =>
    ∃ p1 p2 : C × Fin m, (p1, p2) ∈ Eall ∧ ((emb p1 = u ∧ emb p2 = v) ∨ (emb p1 = v ∧ emb p2 = u))
  let adjExt : V → V → Prop := fun u v =>
    (u ∈ Extra ∧ ∃ j : C, j ≠ z u ∧ ∃ r : Fin k, v = emb (j, ⟨r.val, lt_of_lt_of_le r.isLt hkm⟩)) ∨
    (v ∈ Extra ∧ ∃ j : C, j ≠ z v ∧ ∃ r : Fin k, u = emb (j, ⟨r.val, lt_of_lt_of_le r.isLt hkm⟩))
  let G : SimpleGraph V :=
    { Adj := fun u v => adjCore u v ∨ adjExt u v
      symm := ⟨fun u v h => by
        rcases h with ⟨p1, p2, hp, h1 | h2⟩ | (h1 | h2)
        · exact Or.inl ⟨p1, p2, hp, Or.inr h1⟩
        · exact Or.inl ⟨p1, p2, hp, Or.inl h2⟩
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨p1, p2, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | (⟨huE, j, hju, r, hr⟩ | ⟨huE, j, hju, r, hr⟩)
        · rcases Finset.mem_biUnion.mp hp with ⟨s, _, hs⟩
          have hlt : p1.1 < p2.1 := (Finset.mem_filter.mp hs).2.1
          have heq : p1 = p2 := hemb_inj (h1.trans h2.symm)
          exact ne_of_lt hlt (congrArg Prod.fst heq)
        · rcases Finset.mem_biUnion.mp hp with ⟨s, _, hs⟩
          have hlt : p1.1 < p2.1 := (Finset.mem_filter.mp hs).2.1
          have heq : p1 = p2 := hemb_inj (h1.trans h2.symm)
          exact ne_of_lt hlt (congrArg Prod.fst heq)
        · exact (Finset.mem_sdiff.mp huE).2 (hr ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · exact (Finset.mem_sdiff.mp huE).2 (hr ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)⟩ }
  have hG_le : G ≤ target := by
    intro u v huv
    simp only [target, SimpleGraph.comap_adj, SimpleGraph.top_adj]
    rcases huv with ⟨p1, p2, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | (⟨_, j, hju, r, rfl⟩ | ⟨_, j, hju, r, rfl⟩)
    · rcases Finset.mem_biUnion.mp hp with ⟨s, _, hs⟩
      rw [hemb_z, hemb_z]; exact ne_of_lt (Finset.mem_filter.mp hs).2.1
    · rcases Finset.mem_biUnion.mp hp with ⟨s, _, hs⟩
      rw [hemb_z, hemb_z]; exact ne_of_gt (Finset.mem_filter.mp hs).2.1
    · rw [hemb_z]; exact hju.symm
    · rw [hemb_z]; exact hju
  have hstable_G : stable G := by
    rw [hstable_iff G]
    refine ⟨hG_le, fun w hno => ?_⟩
    let y : C × Fin m → C := fun p => w (emb p)
    by_cases hcore_perm : ∃ g : Equiv.Perm C, ∀ p : C × Fin m, y p = g p.1
    · obtain ⟨g, hg⟩ := hcore_perm
      have hex_u0 : ∃ u0 : V, w u0 ≠ g (z u0) := by
        by_contra hall; push_neg at hall; exact hno ⟨g, hall⟩
      obtain ⟨u0, hu0⟩ := hex_u0
      have hu0_ext : u0 ∈ Extra := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨p, _, rfl⟩
        apply hu0; rw [hemb_z p]; exact hg p
      let j0 : C := g.symm (w u0)
      have hj0_ne : j0 ≠ z u0 := fun h => hu0 (by rw [← h, Equiv.apply_symm_apply])
      let φ : Fin k → V × V := fun r =>
        let v := emb (j0, ⟨r.val, lt_of_lt_of_le r.isLt hkm⟩)
        if u0 < v then (u0, v) else (v, u0)
      have hcard_le : k ≤ ((edges G).filter (fun e => w e.1 = w e.2)).card := by
        rw [← Fintype.card_fin k, ← Finset.card_univ]
        apply Finset.card_le_card_of_injOn φ
        · intro r _
          let v := emb (j0, ⟨r.val, lt_of_lt_of_le r.isLt hkm⟩)
          have hne : u0 ≠ v := fun h => (Finset.mem_sdiff.mp hu0_ext).2 (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          have hadj : G.Adj u0 v := Or.inr (Or.inl ⟨hu0_ext, j0, hj0_ne, r, rfl⟩)
          have hwe : w u0 = w v := by
            have hv : w v = g j0 := hg (j0, ⟨r.val, lt_of_lt_of_le r.isLt hkm⟩)
            rw [hv]; exact (Equiv.apply_symm_apply g (w u0)).symm
          by_cases hlt : u0 < v
          · have hφ : φ r = (u0, v) := by dsimp [φ, v]; rw [if_pos hlt]
            rw [hφ]; simp only [Finset.mem_coe, edges, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨hlt, hadj⟩, hwe⟩
          · have hφ : φ r = (v, u0) := by dsimp [φ, v]; rw [if_neg hlt]
            rw [hφ]; simp only [Finset.mem_coe, edges, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨lt_of_le_of_ne (le_of_not_gt hlt) hne.symm, hadj.symm⟩, hwe.symm⟩
        · intro r1 _ r2 _ heq
          let v1 := emb (j0, ⟨r1.val, lt_of_lt_of_le r1.isLt hkm⟩)
          let v2 := emb (j0, ⟨r2.val, lt_of_lt_of_le r2.isLt hkm⟩)
          have hu0_nc : u0 ∉ Core := (Finset.mem_sdiff.mp hu0_ext).2
          have hv1_c : v1 ∈ Core := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          have hv2_c : v2 ∈ Core := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          have hv_eq : v1 = v2 := by
            dsimp [φ] at heq
            split_ifs at heq with h1 h2 h2
            · exact congrArg Prod.snd heq
            · have hf : u0 = v2 := congrArg Prod.fst heq
              exact False.elim (hu0_nc (hf ▸ hv2_c))
            · have hf : v1 = u0 := congrArg Prod.fst heq
              exact False.elim (hu0_nc (hf ▸ hv1_c))
            · exact congrArg Prod.fst heq
          have hp := hemb_inj hv_eq
          exact Fin.ext (congrArg (fun p : C × Fin m => p.2.val) hp)
      exact hcard_le
    · have hEall_bad : k ≤ (Eall.filter (fun e => y e.1 = y e.2)).card := by
        have hpart : Eall.filter (fun e => y e.1 = y e.2) =
            (Finset.univ : Finset (Fin l)).biUnion (fun s => (E s).filter (fun e => y e.1 = y e.2)) := by
          ext e; simp only [Eall, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]; tauto
        rw [hpart, Finset.card_biUnion]
        · calc k = ∑ _s : Fin l, 2 := by simp [hk2l, Finset.sum_const, Nat.mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun s _ => (hE_props s).2 y hcore_perm
        · intro s1 _ s2 _ hne
          exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hE_disj s1 s2 hne)
      let φ : (C × Fin m) × (C × Fin m) → V × V := fun e =>
        if emb e.1 < emb e.2 then (emb e.1, emb e.2) else (emb e.2, emb e.1)
      have hcard_le : (Eall.filter (fun e => y e.1 = y e.2)).card ≤
          ((edges G).filter (fun e => w e.1 = w e.2)).card := by
        apply Finset.card_le_card_of_injOn φ
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heA, hy⟩
          rcases Finset.mem_biUnion.mp heA with ⟨s, _, hs⟩
          have hlt_c : e.1.1 < e.2.1 := (Finset.mem_filter.mp hs).2.1
          have hne : emb e.1 ≠ emb e.2 := fun h => ne_of_lt hlt_c (congrArg Prod.fst (hemb_inj h))
          have hadj : G.Adj (emb e.1) (emb e.2) := Or.inl ⟨e.1, e.2, heA, Or.inl ⟨rfl, rfl⟩⟩
          simp only [Finset.mem_coe, Finset.mem_filter, edges, Finset.mem_univ, true_and, φ]
          split_ifs with hlt
          · exact ⟨⟨hlt, hadj⟩, hy⟩
          · exact ⟨⟨lt_of_le_of_ne (le_of_not_gt hlt) hne.symm, hadj.symm⟩, hy.symm⟩
        · intro e1 he1 e2 he2 heq
          rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp he1).1 with ⟨s1, _, hs1⟩
          rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp he2).1 with ⟨s2, _, hs2⟩
          have hlt1 : e1.1.1 < e1.2.1 := (Finset.mem_filter.mp hs1).2.1
          have hlt2 : e2.1.1 < e2.2.1 := (Finset.mem_filter.mp hs2).2.1
          dsimp [φ] at heq
          split_ifs at heq with h1 h2 h2
          · exact Prod.ext (hemb_inj (congrArg Prod.fst heq)) (hemb_inj (congrArg Prod.snd heq))
          · have ha := hemb_inj (congrArg Prod.fst heq)
            have hb := hemb_inj (congrArg Prod.snd heq)
            exact False.elim (lt_asymm hlt1 (ha ▸ hb ▸ hlt2))
          · have ha := hemb_inj (congrArg Prod.fst heq)
            have hb := hemb_inj (congrArg Prod.snd heq)
            exact False.elim (lt_asymm hlt1 (ha.symm ▸ hb.symm ▸ hlt2))
          · exact Prod.ext (hemb_inj (congrArg Prod.snd heq)) (hemb_inj (congrArg Prod.fst heq))
      exact hEall_bad.trans hcard_le
  have hEdges_split : (edges G).card =
      ((edges G).filter (fun e => e.1 ∈ Core ∧ e.2 ∈ Core)).card +
      ((edges G).filter (fun e => ¬ (e.1 ∈ Core ∧ e.2 ∈ Core))).card :=
    (Finset.card_filter_add_card_filter_not (s := edges G) (p := fun e => e.1 ∈ Core ∧ e.2 ∈ Core)).symm
  have hCore_edges : ((edges G).filter (fun e => e.1 ∈ Core ∧ e.2 ∈ Core)).card = k * (Nat.choose q 2 * m) := by
    have hEall_card : Eall.card = k * (Nat.choose q 2 * m) := by
      rw [Finset.card_biUnion (fun s1 _ s2 _ hne => hE_disj s1 s2 hne)]
      have heach : ∀ s : Fin l, (E s).card = 2 * m * Nat.choose q 2 := by
        intro s
        let Pairs := (Finset.univ : Finset (C × C)).filter (fun p => p.1 < p.2)
        have hpart := Finset.card_eq_sum_card_fiberwise (f := fun e : (C × Fin m) × (C × Fin m) => (e.1.1, e.2.1))
          (s := E s) (t := Pairs) (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩)
        rw [hpart]
        have hterm : ∀ p ∈ Pairs, ((E s).filter (fun e => (e.1.1, e.2.1) = p)).card = 2 * m := by
          intro ⟨i, j⟩ hp
          have hij : i < j := (Finset.mem_filter.mp hp).2
          have hfeq : (E s).filter (fun e => (e.1.1, e.2.1) = (i, j)) =
              (E s).filter (fun e => e.1.1 = i ∧ e.2.1 = j) := by
            ext e; simp only [Finset.mem_filter, Prod.mk.injEq]
          rw [hfeq]; exact (hE_props s).1 i j hij
        rw [Finset.sum_congr rfl hterm, Finset.sum_const]
        have hPcard : Pairs.card = Nat.choose q 2 := by
          rw [← card_lt_pairs q]
          have hpart2 := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Pairs) (t := colors)
            (fun _ _ => Finset.mem_univ _)
          rw [hpart2]; apply Finset.sum_congr rfl; intro i _
          symm
          refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
          · intro j1 _ j2 _ heq; exact congrArg Prod.snd heq
          · intro ⟨i', j⟩ hp
            rcases Finset.mem_filter.mp hp with ⟨hp1, hi'⟩; dsimp at hi'; subst hi'
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp1).2⟩, rfl⟩
        simp [hPcard, Nat.mul_comm]
      rw [Finset.sum_congr rfl (fun s _ => heach s), Finset.sum_const]
      simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, hk2l]
      ring
    rw [← hEall_card]
    symm
    let φ : (C × Fin m) × (C × Fin m) → V × V := fun e =>
      if emb e.1 < emb e.2 then (emb e.1, emb e.2) else (emb e.2, emb e.1)
    refine Finset.card_bij (fun e _ => φ e) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_biUnion.mp he with ⟨s, _, hs⟩
      have hlt_c : e.1.1 < e.2.1 := (Finset.mem_filter.mp hs).2.1
      have hne : emb e.1 ≠ emb e.2 := fun h => ne_of_lt hlt_c (congrArg Prod.fst (hemb_inj h))
      have hadj : G.Adj (emb e.1) (emb e.2) := Or.inl ⟨e.1, e.2, he, Or.inl ⟨rfl, rfl⟩⟩
      have h1c : emb e.1 ∈ Core := Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, rfl⟩
      have h2c : emb e.2 ∈ Core := Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, rfl⟩
      simp only [Finset.mem_filter, edges, Finset.mem_univ, true_and, φ]
      split_ifs with hlt
      · exact ⟨⟨hlt, hadj⟩, h1c, h2c⟩
      · exact ⟨⟨lt_of_le_of_ne (le_of_not_gt hlt) hne.symm, hadj.symm⟩, h2c, h1c⟩
    · intro e1 he1 e2 he2 heq
      rcases Finset.mem_biUnion.mp he1 with ⟨s1, _, hs1⟩
      rcases Finset.mem_biUnion.mp he2 with ⟨s2, _, hs2⟩
      have hlt1 : e1.1.1 < e1.2.1 := (Finset.mem_filter.mp hs1).2.1
      have hlt2 : e2.1.1 < e2.2.1 := (Finset.mem_filter.mp hs2).2.1
      dsimp [φ] at heq
      split_ifs at heq with h1 h2 h2
      · exact Prod.ext (hemb_inj (congrArg Prod.fst heq)) (hemb_inj (congrArg Prod.snd heq))
      · have ha := hemb_inj (congrArg Prod.fst heq); have hb := hemb_inj (congrArg Prod.snd heq)
        exact False.elim (lt_asymm hlt1 (ha ▸ hb ▸ hlt2))
      · have ha := hemb_inj (congrArg Prod.fst heq); have hb := hemb_inj (congrArg Prod.snd heq)
        exact False.elim (lt_asymm hlt1 (ha.symm ▸ hb.symm ▸ hlt2))
      · exact Prod.ext (hemb_inj (congrArg Prod.snd heq)) (hemb_inj (congrArg Prod.fst heq))
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, hc1, hc2⟩
      simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at heG
      rcases heG with ⟨hlt, hadj⟩
      rcases hadj with ⟨p1, p2, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | (⟨huE, _⟩ | ⟨hvE, _⟩)
      · refine ⟨(p1, p2), hp, ?_⟩
        dsimp [φ]; rw [h1, h2, if_pos hlt]
      · refine ⟨(p1, p2), hp, ?_⟩
        dsimp [φ]; rw [h1, h2, if_neg (not_lt.mpr (le_of_lt hlt))]
      · exact False.elim ((Finset.mem_sdiff.mp huE).2 hc1)
      · exact False.elim ((Finset.mem_sdiff.mp hvE).2 hc2)
  have hExt_edges : ((edges G).filter (fun e => ¬ (e.1 ∈ Core ∧ e.2 ∈ Core))).card =
      k * ((q - 1) * (n - q * m)) := by
    let Dom : Finset ((V × C) × Fin k) :=
      ((Extra ×ˢ colors).filter (fun uj => uj.2 ≠ z uj.1)) ×ˢ (Finset.univ : Finset (Fin k))
    have hDom_card : Dom.card = k * ((q - 1) * (n - q * m)) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have h1 : ((Extra ×ˢ colors).filter (fun uj => uj.2 ≠ z uj.1)).card = (q - 1) * Extra.card := by
        have hpart := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
          (s := (Extra ×ˢ colors).filter (fun uj => uj.2 ≠ z uj.1)) (t := Extra)
          (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        rw [hpart]
        have heach : ∀ u ∈ Extra, (((Extra ×ˢ colors).filter (fun uj => uj.2 ≠ z uj.1)).filter (fun p => p.1 = u)).card = q - 1 := by
          intro u hu
          have hbij : (((Extra ×ˢ colors).filter (fun uj => uj.2 ≠ z uj.1)).filter (fun p => p.1 = u)).card =
              (colors.erase (z u)).card := by
            refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
            · intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hp1, hu'⟩
              rcases Finset.mem_filter.mp hp1 with ⟨_, hne⟩
              rw [hu'] at hne
              exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
            · intro p1 h1 p2 h2 heq
              exact Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq
            · intro j hj
              rcases Finset.mem_erase.mp hj with ⟨hne, _⟩
              exact ⟨(u, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩, hne⟩, rfl⟩, rfl⟩
          rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_congr rfl heach, Finset.sum_const]
        simp [Nat.mul_comm]
      rw [h1, hExtra_card]; ring
    rw [← hDom_card]
    symm
    let φ : (V × C) × Fin k → V × V := fun p =>
      let v := emb (p.1.2, ⟨p.2.val, lt_of_lt_of_le p.2.isLt hkm⟩)
      if p.1.1 < v then (p.1.1, v) else (v, p.1.1)
    refine Finset.card_bij (fun p _ => φ p) ?_ ?_ ?_
    · intro ⟨⟨u, j⟩, r⟩ hp
      rcases Finset.mem_product.mp hp with ⟨huj, _⟩
      rcases Finset.mem_filter.mp huj with ⟨huE_j, hju⟩
      have huE : u ∈ Extra := (Finset.mem_product.mp huE_j).1
      let v := emb (j, ⟨r.val, lt_of_lt_of_le r.isLt hkm⟩)
      have hne : u ≠ v := fun h => (Finset.mem_sdiff.mp huE).2 (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      have hadj : G.Adj u v := Or.inr (Or.inl ⟨huE, j, hju, r, rfl⟩)
      have hu_nc : u ∉ Core := (Finset.mem_sdiff.mp huE).2
      by_cases hlt : u < v
      · have hφ : φ ((u, j), r) = (u, v) := by dsimp [φ, v]; rw [if_pos hlt]
        rw [hφ]; simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hlt, hadj⟩, fun h => hu_nc h.1⟩
      · have hφ : φ ((u, j), r) = (v, u) := by dsimp [φ, v]; rw [if_neg hlt]
        rw [hφ]; simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨lt_of_le_of_ne (le_of_not_gt hlt) hne.symm, hadj.symm⟩, fun h => hu_nc h.2⟩
    · intro ⟨⟨u1, j1⟩, r1⟩ hp1 ⟨⟨u2, j2⟩, r2⟩ hp2 heq
      have hu1_nc : u1 ∉ Core := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).1).1).2
      have hu2_nc : u2 ∉ Core := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1).1).2
      let v1 := emb (j1, ⟨r1.val, lt_of_lt_of_le r1.isLt hkm⟩)
      let v2 := emb (j2, ⟨r2.val, lt_of_lt_of_le r2.isLt hkm⟩)
      have hv1_c : v1 ∈ Core := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      have hv2_c : v2 ∈ Core := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      have huv : u1 = u2 ∧ v1 = v2 := by
        dsimp [φ] at heq
        split_ifs at heq with h1 h2 h2
        · exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
        · have hf : u1 = v2 := congrArg Prod.fst heq
          exact False.elim (hu1_nc (hf ▸ hv2_c))
        · have hf : v1 = u2 := congrArg Prod.fst heq
          exact False.elim (hu2_nc (hf ▸ hv1_c))
        · exact ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
      have hp_eq := hemb_inj huv.2
      have hj : j1 = j2 := congrArg Prod.fst hp_eq
      have hr : r1 = r2 := Fin.ext (congrArg (fun p : C × Fin m => p.2.val) hp_eq)
      exact Prod.ext (Prod.ext huv.1 hj) hr
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, hnotC⟩
      simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at heG
      rcases heG with ⟨hlt, hadj⟩
      rcases hadj with ⟨p1, p2, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | (⟨huE, j, hju, r, hr⟩ | ⟨hvE, j, hjv, r, hr⟩)
      · exact False.elim (hnotC ⟨h1 ▸ Finset.mem_image.mpr ⟨p1, Finset.mem_univ _, rfl⟩, h2 ▸ Finset.mem_image.mpr ⟨p2, Finset.mem_univ _, rfl⟩⟩)
      · exact False.elim (hnotC ⟨h2 ▸ Finset.mem_image.mpr ⟨p2, Finset.mem_univ _, rfl⟩, h1 ▸ Finset.mem_image.mpr ⟨p1, Finset.mem_univ _, rfl⟩⟩)
      · refine ⟨((e.1, j), r), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huE, Finset.mem_univ _⟩, hju⟩, Finset.mem_univ _⟩, ?_⟩
        dsimp [φ]; rw [← hr, if_pos hlt]
      · refine ⟨((e.2, j), r), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvE, Finset.mem_univ _⟩, hjv⟩, Finset.mem_univ _⟩, ?_⟩
        dsimp [φ]; rw [← hr, if_neg (not_lt.mpr (le_of_lt hlt))]
  have hEdges_total : (edges G).card = k * (Nat.choose q 2 * m + (q - 1) * (n - q * m)) := by
    rw [hEdges_split, hCore_edges, hExt_edges, ← Nat.mul_add]
  refine ⟨G, hstable_G, hEdges_total, ?_⟩
  rintro ⟨c0, hc0⟩
  rw [hEdges_total]
  congr 1
  have hsum_a : colors.sum a = n := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := z) (s := sites) (t := colors) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    exact hpart.symm
  have hac0 : a c0 = m + (n - q * m) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)] at hsum_a
    have hrest : (colors.erase c0).sum a = (q - 1) * m := by
      have heach : ∀ i ∈ colors.erase c0, a i = m := fun i hi => hc0 i (Finset.mem_erase.mp hi).1
      rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      simp
    rw [hrest] at hsum_a
    have hqm : (q - 1) * m + m = q * m := by
      have h1 : q = (q - 1) + 1 := by omega
      conv_rhs => rw [h1, Nat.add_mul, Nat.one_mul]
    have hma_c0 : m ≤ a c0 := hma c0
    dsimp only [a] at hsum_a hma_c0 ⊢
    omega
  have hP_eval : P = Nat.choose q 2 * m + (q - 1) * (n - q * m) := by
    have hterm : ∀ i j : C, i < j →
        max (a i) (a j) = m + (if i = c0 ∨ j = c0 then n - q * m else 0) := by
      intro i j hij
      by_cases hi : i = c0
      · subst hi
        have hj : j ≠ i := ne_of_gt hij
        rw [hc0 j hj, hac0, if_pos (Or.inl rfl), max_eq_left (by omega)]
      · by_cases hj : j = c0
        · subst hj
          rw [hc0 i hi, hac0, if_pos (Or.inr rfl), max_eq_right (by omega)]
        · rw [hc0 i hi, hc0 j hj, if_neg (by tauto), max_self, Nat.add_zero]
    dsimp [P]
    have hrew : colors.sum (fun i => (colors.filter (fun j => i < j)).sum (fun j => max (a i) (a j))) =
        colors.sum (fun i => (colors.filter (fun j => i < j)).sum (fun _ => m)) +
        colors.sum (fun i => (colors.filter (fun j => i < j)).sum (fun j => if i = c0 ∨ j = c0 then n - q * m else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j hj
      exact hterm i j (Finset.mem_filter.mp hj).2
    rw [hrew]
    have h1 : colors.sum (fun i => (colors.filter (fun j => i < j)).sum (fun _ => m)) = Nat.choose q 2 * m := by
      dsimp only [colors]
      simp_rw [Finset.sum_const, smul_eq_mul]
      rw [← Finset.sum_mul, card_lt_pairs q]
    have h2 : colors.sum (fun i => (colors.filter (fun j => i < j)).sum (fun j => if i = c0 ∨ j = c0 then n - q * m else 0)) =
        (q - 1) * (n - q * m) := by
      have hcnt : colors.sum (fun i => (colors.filter (fun j => i < j)).sum (fun j => if i = c0 ∨ j = c0 then 1 else 0)) = q - 1 := by
        have hsplit : ∀ i : C, (colors.filter (fun j => i < j)).sum (fun j => if i = c0 ∨ j = c0 then 1 else 0) =
            if i = c0 then (colors.filter (fun j => c0 < j)).card else if i < c0 then 1 else 0 := by
          intro i
          by_cases hi : i = c0
          · subst hi; simp
          · rw [if_neg hi]
            by_cases hlt : i < c0
            · rw [if_pos hlt, Finset.sum_eq_single c0]
              · simp [hi]
              · intro j _ hj; simp [hi, hj]
              · intro habs; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) habs
            · rw [if_neg hlt]; apply Finset.sum_eq_zero; intro j hj
              have hij : i < j := (Finset.mem_filter.mp hj).2
              have hjne : j ≠ c0 := fun h => hlt (h ▸ hij)
              simp [hi, hjne]
        simp_rw [hsplit]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0), if_pos rfl]
        have hrest : (colors.erase c0).sum (fun i => if i = c0 then (colors.filter (fun j => c0 < j)).card else if i < c0 then 1 else 0) =
            (colors.filter (fun i => i < c0)).card := by
          have h1 : ∀ i ∈ colors.erase c0, (if i = c0 then (colors.filter (fun j => c0 < j)).card else if i < c0 then 1 else 0) =
              if i < c0 then 1 else 0 := fun i hi => if_neg (Finset.mem_erase.mp hi).1
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_erase, colors, Finset.mem_univ, and_true, true_and]
          exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
        rw [hrest]
        have hdisj : Disjoint (colors.filter (fun j => c0 < j)) (colors.filter (fun i => i < c0)) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        rw [← Finset.card_union_of_disjoint hdisj]
        have hun : colors.filter (fun j => c0 < j) ∪ colors.filter (fun i => i < c0) = colors.erase c0 := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, colors, Finset.mem_univ, true_and, and_true]
          exact ⟨fun h => by rcases h with h | h; exact ne_of_gt h; exact ne_of_lt h,
                 fun h => (ne_iff_lt_or_gt.mp h).symm⟩
        rw [hun, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hfactor : colors.sum (fun i => (colors.filter (fun j => i < j)).sum (fun j => if i = c0 ∨ j = c0 then n - q * m else 0)) =
          (colors.sum (fun i => (colors.filter (fun j => i < j)).sum (fun j => if i = c0 ∨ j = c0 then 1 else 0))) * (n - q * m) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _
        split_ifs <;> simp
      rw [hfactor, hcnt]
    rw [h1, h2]
  exact hP_eval.symm

open Classical in
private lemma main_thm_wrap (n q : Nat) (hq : 2 ≤ q) (hleq : q ≤ n)
    (z : Fin n → Fin q) (hz : Function.Surjective z) (B : ℚ) (hB : 1 < B) (k : Nat) (hk : 0 < k)
    (edges0 : SimpleGraph (Fin n) → Finset (Fin n × Fin n))
    (hedges0 : ∀ G, edges0 G = (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2))
    (a0 : Fin q → Nat)
    (ha0 : ∀ i, a0 i = ((Finset.univ : Finset (Fin n)).filter (fun v => z v = i)).card)
    (P0 : Nat)
    (hP0 : P0 = (Finset.univ : Finset (Fin q)).sum (fun i => ((Finset.univ : Finset (Fin q)).filter (fun j => i < j)).sum (fun j => max (a0 i) (a0 j))))
    (score0 : SimpleGraph (Fin n) → (Fin n → Fin q) → ℚ)
    (hscore0 : ∀ G x, score0 G x = ((Finset.univ : Finset (Fin n → Fin q)).filter (fun w => ∀ u v, G.Adj u v → w u ≠ w v)).sum
      (fun w => B ^ ((Finset.univ : Finset (Fin n)).filter (fun v => x v = w v)).card))
    (target0 : SimpleGraph (Fin n)) (htarget0 : target0 = SimpleGraph.comap z (⊤ : SimpleGraph (Fin q)))
    (stable0 : SimpleGraph (Fin n) → Prop)
    (hstable0 : ∀ G, stable0 G ↔ ∀ H : SimpleGraph (Fin n), H ≤ G → ((edges0 G) \ (edges0 H)).card < k →
        ∀ x : Fin n → Fin q, score0 H x = score0 target0 x) :
    ((∃ G, stable0 G) ↔ ∀ i, k ≤ a0 i) ∧
    (∀ G, stable0 G → k * P0 ≤ (edges0 G).card) ∧
    ∀ (l m : Nat), k = 2 * l → 2 * (l - 1) * (q - 1) + 2 ≤ m → (∀ i, m ≤ a0 i) →
      ∃ G, stable0 G ∧ (edges0 G).card =
        k * (Nat.choose q 2 * m + (q - 1) * (n - q * m)) ∧
        ((∃ c : Fin q, ∀ i, i ≠ c → a0 i = m) → (edges0 G).card = k * P0) := by
  have hst : stable0 = fun G => ∀ H : SimpleGraph (Fin n), H ≤ G → ((edges0 G) \ (edges0 H)).card < k →
      ∀ x : Fin n → Fin q, score0 H x = score0 target0 x := funext fun G => propext (hstable0 G)
  have he : edges0 = fun G => (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2) := funext hedges0
  have ha : a0 = fun i => ((Finset.univ : Finset (Fin n)).filter (fun v => z v = i)).card := funext ha0
  have hsc : score0 = fun G x => ((Finset.univ : Finset (Fin n → Fin q)).filter (fun w => ∀ u v, G.Adj u v → w u ≠ w v)).sum
      (fun w => B ^ ((Finset.univ : Finset (Fin n)).filter (fun v => x v = w v)).card) := funext fun G => funext fun x => hscore0 G x
  subst hst; subst he; subst ha; subst hP0; subst hsc; subst htarget0
  exact main_thm n q hq hleq z hz B hB k hk

end PEqualNP.Outside.L_meta_69726_aux

theorem PEqualNP.Outside.L_meta_69726 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q : Nat), 2 ≤ q → q ≤ n →
  let C := Fin q
  let V := Fin n
  let W := V → C
  let colors := (Finset.univ : Finset C)
  let sites := (Finset.univ : Finset V)
  let edges := fun G : SimpleGraph V => (Finset.univ : Finset (V × V)).filter
    (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
  let words := fun G : SimpleGraph V => (Finset.univ : Finset W).filter
    (fun w => ∀ u v, G.Adj u v → w u ≠ w v)
  ∀ (z : W), Function.Surjective z → ∀ (B : ℚ), 1 < B →
    let a := fun i : C => (sites.filter (fun v => z v = i)).card
    let P := colors.sum (fun i => (colors.filter (fun j => i < j)).sum (fun j => max (a i) (a j)))
    let score := fun (G : SimpleGraph V) (x : W) =>
      (words G).sum (fun w => B^((sites.filter (fun v => x v = w v)).card))
    let target := SimpleGraph.comap z (⊤ : SimpleGraph C)
    ∀ k : Nat, 0 < k →
      let stable := fun G : SimpleGraph V =>
        ∀ H : SimpleGraph V, H ≤ G → ((edges G) \ (edges H)).card < k →
          ∀ x : W, score H x = score target x
      ((∃ G, stable G) ↔ ∀ i, k ≤ a i) ∧
      (∀ G, stable G → k*P ≤ (edges G).card) ∧
      ∀ (l m : Nat), k = 2*l → 2*(l-1)*(q-1)+2 ≤ m → (∀ i, m ≤ a i) →
        ∃ G, stable G ∧ (edges G).card =
          k*(Nat.choose q 2 * m + (q-1)*(n-q*m)) ∧
          ((∃ c : C, ∀ i, i ≠ c → a i = m) → (edges G).card = k*P)) := by
  intro n q hq hleq C V W colors sites edges words z hz B hB a P score target k hk stable
  exact PEqualNP.Outside.L_meta_69726_aux.main_thm_wrap n q hq hleq z hz B hB k hk
    edges (fun G => by ext e; simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and])
    a (fun i => congrArg Finset.card (by ext v; simp [sites]))
    P (Finset.sum_congr (by ext i; simp [colors]) fun i _ =>
      Finset.sum_congr (by ext j; simp [colors]) fun j _ => rfl)
    score (fun G x => Finset.sum_congr (by ext w; simp only [words, Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl)
      fun w _ => congrArg (B ^ ·) (congrArg Finset.card (by ext v; simp [sites])))
    target rfl
    stable (fun G => by dsimp only [stable, V, W, C]; constructor <;> intro h H hle hlt x <;> exact h H hle (by convert hlt) x)
