import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_meta_61188_aux

open scoped Classical

private def medNat (a b d : Nat) : Nat :=
  max (min a b) (min (max a b) d)

private def smS {c : Nat} (a b d : Fin c → Nat) (j : Fin c) : Nat :=
  medNat (a j) (b j) (d j)

private def wmW {k : Nat} (a b d : Fin k → Bool) (i : Fin k) : Bool :=
  (a i && b i) || (a i && d i) || (b i && d i)

private def goodF {c k : Nat} (F : (Fin c → Nat) → (Fin k → Bool) → Prop) : Prop :=
  (∀ s x y, F s x → F s y → x = y) ∧
  ∀ a b d x y z, F a x → F b y → F d z → F (smS a b d) (wmW x y z)

private lemma medNat_step (u d lo hi : Nat) (h : lo ≤ hi) :
    medNat u (max lo (min hi d)) d = max (min u lo) (min (max u hi) d) := by
  dsimp only [medNat]
  omega

private lemma clamp_in_box (v lo0 hi0 lo1 hi1 : Nat)
    (h0 : lo0 ≤ hi0) (h1 : lo1 ≤ v) (h2 : v ≤ hi1) (h3 : lo0 ≤ hi1) (h4 : lo1 ≤ hi0) :
    lo1 ≤ max lo0 (min hi0 v) ∧ max lo0 (min hi0 v) ≤ hi1 := by
  omega

private lemma clamp_eq_self (x lo hi : Nat) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    max lo (min hi x) = x := by
  omega

private lemma lt_medNat_bool (t a b d : Nat) :
    decide (t < medNat a b d) =
      ((decide (t < a) && decide (t < b)) ||
       (decide (t < a) && decide (t < d)) ||
       (decide (t < b) && decide (t < d))) := by
  dsimp only [medNat]
  by_cases ha : t < a <;> by_cases hb : t < b <;> by_cases hd : t < d <;>
    simp [ha, hb, hd]

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun hx => (em (p x)).elim (fun hp => Or.inl ⟨hx, hp⟩) (fun hnp => Or.inr ⟨hx, hnp⟩)⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma proj_mem_of_convex {c : Nat} (P Dom : (Fin c → Nat) → Prop)
    (hP_sub : ∀ s, P s → Dom s)
    (hconv : ∀ a b d, P a → P b → Dom d → P (smS a b d))
    (U : Finset (Fin c → Nat)) (hU : U.Nonempty) (hUP : ∀ u ∈ U, P u)
    (d : Fin c → Nat) (hd : Dom d) :
    P (fun j => max (U.inf' hU (fun u => u j)) (min (U.sup' hU (fun u => u j)) (d j))) := by
  induction hU using Finset.Nonempty.cons_induction with
  | singleton u =>
    have hu : P u := hUP u (Finset.mem_singleton_self u)
    have heq : (fun j => max (({u} : Finset (Fin c → Nat)).inf' (Finset.singleton_nonempty u) (fun w => w j))
        (min (({u} : Finset (Fin c → Nat)).sup' (Finset.singleton_nonempty u) (fun w => w j)) (d j))) = u := by
      funext j
      simp only [Finset.inf'_singleton, Finset.sup'_singleton]
      exact clamp_eq_self (u j) (u j) (u j) (le_refl _) (le_refl _) |> fun _ => by omega
    rw [heq]
    exact hu
  | cons u U' huU' hU' ih =>
    have hu : P u := hUP u (Finset.mem_cons_self u U')
    have hU'P : ∀ w ∈ U', P w := fun w hw => hUP w (Finset.mem_cons_of_mem hw)
    have hp' : P (fun j => max (U'.inf' hU' (fun w => w j)) (min (U'.sup' hU' (fun w => w j)) (d j))) :=
      ih hU'P
    have hmed := hconv u _ d hu hp' hd
    have heq : smS u (fun j => max (U'.inf' hU' (fun w => w j)) (min (U'.sup' hU' (fun w => w j)) (d j))) d =
        (fun j => max ((U'.cons u huU').inf' (Finset.cons_nonempty huU') (fun w => w j))
          (min ((U'.cons u huU').sup' (Finset.cons_nonempty huU') (fun w => w j)) (d j))) := by
      funext j
      dsimp only [smS]
      have hle : U'.inf' hU' (fun w => w j) ≤ U'.sup' hU' (fun w => w j) := by
        rcases hU' with ⟨w0, hw0⟩
        exact le_trans (Finset.inf'_le (fun w => w j) hw0) (Finset.le_sup' (fun w => w j) hw0)
      rw [medNat_step _ _ _ _ hle, Finset.inf'_cons, Finset.sup'_cons]
    rw [← heq]
    exact hmed

private lemma sep_coord {c k : Nat} (F : (Fin c → Nat) → (Fin k → Bool) → Prop)
    (hF : goodF F) (i : Fin k) :
    ∃ (ax : Option (Fin c)) (ct : Nat) (bs : Bool),
      ∀ s x, F s x →
        (ax = none → x i = bs) ∧
        (∀ j, ax = some j → x i = (if s j < ct then bs else !bs)) := by
  let P0 : (Fin c → Nat) → Prop := fun s => ∃ x, F s x ∧ x i = false
  let P1 : (Fin c → Nat) → Prop := fun s => ∃ x, F s x ∧ x i = true
  let Dom : (Fin c → Nat) → Prop := fun s => ∃ x, F s x
  by_cases h0 : ¬ ∃ s, P0 s
  · refine ⟨none, 0, true, fun s x hFsx => ⟨fun _ => ?_, fun j hj => by cases hj⟩⟩
    cases hx : x i
    · exfalso; exact h0 ⟨s, x, hFsx, hx⟩
    · rfl
  · push Not at h0
    by_cases h1 : ¬ ∃ s, P1 s
    · refine ⟨none, 0, false, fun s x hFsx => ⟨fun _ => ?_, fun j hj => by cases hj⟩⟩
      cases hx : x i
      · rfl
      · exfalso; exact h1 ⟨s, x, hFsx, hx⟩
    · push Not at h1
      have hdisj : ∀ s, ¬ (P0 s ∧ P1 s) := by
        rintro s ⟨⟨x, hFx, hx⟩, ⟨y, hFy, hy⟩⟩
        have hxy : x = y := hF.1 s x y hFx hFy
        rw [hxy, hy] at hx
        cases hx
      have hconv0 : ∀ a b d, P0 a → P0 b → Dom d → P0 (smS a b d) := by
        rintro a b d ⟨x, hFx, hx⟩ ⟨y, hFy, hy⟩ ⟨z, hFz⟩
        refine ⟨wmW x y z, hF.2 a b d x y z hFx hFy hFz, ?_⟩
        simp [wmW, hx, hy]
      have hconv1 : ∀ a b d, P1 a → P1 b → Dom d → P1 (smS a b d) := by
        rintro a b d ⟨x, hFx, hx⟩ ⟨y, hFy, hy⟩ ⟨z, hFz⟩
        refine ⟨wmW x y z, hF.2 a b d x y z hFx hFy hFz, ?_⟩
        simp [wmW, hx, hy]
      have hsep : ∃ j : Fin c,
          (∀ a, P0 a → ∀ b, P1 b → a j < b j) ∨ (∀ a, P0 a → ∀ b, P1 b → b j < a j) := by
        by_contra hno
        push Not at hno
        rcases h0 with ⟨u0, hu0⟩
        rcases h1 with ⟨v0, hv0⟩
        have hge : ∀ j : Fin c, ∃ a b, P0 a ∧ P1 b ∧ b j ≤ a j := fun j => by
          rcases (hno j).1 with ⟨a, ha, b, hb, hle⟩
          exact ⟨a, b, ha, hb, hle⟩
        have hle : ∀ j : Fin c, ∃ a b, P0 a ∧ P1 b ∧ a j ≤ b j := fun j => by
          rcases (hno j).2 with ⟨a, ha, b, hb, hle⟩
          exact ⟨a, b, ha, hb, hle⟩
        let a1 : Fin c → (Fin c → Nat) := fun j => Classical.choose (hge j)
        let b1 : Fin c → (Fin c → Nat) := fun j => Classical.choose (Classical.choose_spec (hge j))
        have hab1 : ∀ j, P0 (a1 j) ∧ P1 (b1 j) ∧ b1 j j ≤ a1 j j :=
          fun j => Classical.choose_spec (Classical.choose_spec (hge j))
        let a2 : Fin c → (Fin c → Nat) := fun j => Classical.choose (hle j)
        let b2 : Fin c → (Fin c → Nat) := fun j => Classical.choose (Classical.choose_spec (hle j))
        have hab2 : ∀ j, P0 (a2 j) ∧ P1 (b2 j) ∧ a2 j j ≤ b2 j j :=
          fun j => Classical.choose_spec (Classical.choose_spec (hle j))
        let U : Finset (Fin c → Nat) :=
          insert u0 (Finset.univ.image a1 ∪ Finset.univ.image a2)
        let V : Finset (Fin c → Nat) :=
          insert v0 (Finset.univ.image b1 ∪ Finset.univ.image b2)
        have hUne : U.Nonempty := Finset.insert_nonempty _ _
        have hVne : V.Nonempty := Finset.insert_nonempty _ _
        have hUP : ∀ u ∈ U, P0 u := by
          intro u hu
          simp only [U, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu
          rcases hu with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
          · exact hu0
          · exact (hab1 j).1
          · exact (hab2 j).1
        have hVP : ∀ v ∈ V, P1 v := by
          intro v hv
          simp only [V, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
          rcases hv with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
          · exact hv0
          · exact (hab1 j).2.1
          · exact (hab2 j).2.1
        let p0 : Fin c → Nat := fun j =>
          max (U.inf' hUne (fun u => u j)) (min (U.sup' hUne (fun u => u j)) (v0 j))
        have hp0_P0 : P0 p0 :=
          proj_mem_of_convex P0 Dom (fun _ ⟨x, hFx, _⟩ => ⟨x, hFx⟩) hconv0 U hUne hUP v0
            (let ⟨x, hFx, _⟩ := hv0; ⟨x, hFx⟩)
        have hp0_in_V : ∀ j : Fin c,
            V.inf' hVne (fun v => v j) ≤ p0 j ∧ p0 j ≤ V.sup' hVne (fun v => v j) := by
          intro j
          have ha1U : a1 j ∈ U := by
            simp only [U, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            exact Or.inr (Or.inl ⟨j, rfl⟩)
          have ha2U : a2 j ∈ U := by
            simp only [U, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            exact Or.inr (Or.inr ⟨j, rfl⟩)
          have hb1V : b1 j ∈ V := by
            simp only [V, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            exact Or.inr (Or.inl ⟨j, rfl⟩)
          have hb2V : b2 j ∈ V := by
            simp only [V, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            exact Or.inr (Or.inr ⟨j, rfl⟩)
          have hv0V : v0 ∈ V := Finset.mem_insert_self _ _
          have hu0U : u0 ∈ U := Finset.mem_insert_self _ _
          have hUle : U.inf' hUne (fun u => u j) ≤ U.sup' hUne (fun u => u j) :=
            le_trans (Finset.inf'_le (fun u => u j) hu0U) (Finset.le_sup' (fun u => u j) hu0U)
          have hv0_lo : V.inf' hVne (fun v => v j) ≤ v0 j := Finset.inf'_le (fun v => v j) hv0V
          have hv0_hi : v0 j ≤ V.sup' hVne (fun v => v j) := Finset.le_sup' (fun v => v j) hv0V
          have hlo0_hi1 : U.inf' hUne (fun u => u j) ≤ V.sup' hVne (fun v => v j) :=
            le_trans (Finset.inf'_le (fun u => u j) ha2U)
              (le_trans (hab2 j).2.2 (Finset.le_sup' (fun v => v j) hb2V))
          have hlo1_hi0 : V.inf' hVne (fun v => v j) ≤ U.sup' hUne (fun u => u j) :=
            le_trans (Finset.inf'_le (fun v => v j) hb1V)
              (le_trans (hab1 j).2.2 (Finset.le_sup' (fun u => u j) ha1U))
          exact clamp_in_box (v0 j) _ _ _ _ hUle hv0_lo hv0_hi hlo0_hi1 hlo1_hi0
        have hp0_proj : (fun j => max (V.inf' hVne (fun v => v j))
            (min (V.sup' hVne (fun v => v j)) (p0 j))) = p0 := by
          funext j
          exact clamp_eq_self (p0 j) _ _ (hp0_in_V j).1 (hp0_in_V j).2
        have hp0_P1 : P1 p0 := by
          rw [← hp0_proj]
          exact proj_mem_of_convex P1 Dom (fun _ ⟨x, hFx, _⟩ => ⟨x, hFx⟩) hconv1 V hVne hVP p0
            (let ⟨x, hFx, _⟩ := hp0_P0; ⟨x, hFx⟩)
        exact hdisj p0 ⟨hp0_P0, hp0_P1⟩
      rcases hsep with ⟨j0, h01 | h10⟩
      · have hex1 : ∃ m : Nat, ∃ b, P1 b ∧ b j0 = m := by
          rcases h1 with ⟨b, hb⟩; exact ⟨b j0, b, hb, rfl⟩
        let ct : Nat := Nat.find hex1
        have hct_spec : ∃ b, P1 b ∧ b j0 = ct := Nat.find_spec hex1
        have hct_min : ∀ b, P1 b → ct ≤ b j0 := fun b hb => Nat.find_min' hex1 ⟨b, hb, rfl⟩
        refine ⟨some j0, ct, false, fun s x hFsx => ⟨(fun h => by cases h), (fun j hj => ?_)⟩⟩
        rcases Option.some.inj hj with rfl
        cases hx : x i
        · have hs0 : P0 s := ⟨x, hFsx, hx⟩
          rcases hct_spec with ⟨bstar, hbstar, hbst_eq⟩
          have hlt : s j0 < ct := by rw [← hbst_eq]; exact h01 s hs0 bstar hbstar
          simp [hlt]
        · have hs1 : P1 s := ⟨x, hFsx, hx⟩
          have hnotlt : ¬ s j0 < ct := not_lt_of_ge (hct_min s hs1)
          simp [hnotlt]
      · have hex0 : ∃ m : Nat, ∃ a, P0 a ∧ a j0 = m := by
          rcases h0 with ⟨a, ha⟩; exact ⟨a j0, a, ha, rfl⟩
        let ct : Nat := Nat.find hex0
        have hct_spec : ∃ a, P0 a ∧ a j0 = ct := Nat.find_spec hex0
        have hct_min : ∀ a, P0 a → ct ≤ a j0 := fun a ha => Nat.find_min' hex0 ⟨a, ha, rfl⟩
        refine ⟨some j0, ct, true, fun s x hFsx => ⟨(fun h => by cases h), (fun j hj => ?_)⟩⟩
        rcases Option.some.inj hj with rfl
        cases hx : x i
        · have hs0 : P0 s := ⟨x, hFsx, hx⟩
          have hnotlt : ¬ s j0 < ct := not_lt_of_ge (hct_min s hs0)
          simp [hnotlt]
        · have hs1 : P1 s := ⟨x, hFsx, hx⟩
          rcases hct_spec with ⟨astar, hastar, hast_eq⟩
          have hlt : s j0 < ct := by rw [← hast_eq]; exact h10 astar hastar s hs1
          simp [hlt]

private lemma card_lt_mod_fin {c r : Nat} (hr : r < c) :
    (Finset.univ.filter (fun j : Fin c => j.val < r)).card = r := by
  let emb : Fin r → Fin c := fun x => ⟨x.val, lt_trans x.isLt hr⟩
  have hinj : Function.Injective emb := fun x y h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have himg : Finset.univ.image emb = Finset.univ.filter (fun j : Fin c => j.val < r) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, emb]
    constructor
    · rintro ⟨x, rfl⟩; exact x.isLt
    · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma prod_le_balanced {c k : Nat} (m : Fin c → Nat) (hsum : ∑ j : Fin c, m j ≤ k) :
    ∏ j : Fin c, (m j + 1) ≤ ∏ j : Fin c, (1 + k / c + (if j.val < k % c then 1 else 0)) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hcpos : 0 < c := Nat.pos_of_ne_zero hc
    let j0 : Fin c := ⟨0, hcpos⟩
    let rem : Nat := k - ∑ j : Fin c, m j
    let m0 : Fin c → Nat := fun j => if j = j0 then m j + rem else m j
    have hm_le : ∀ j, m j ≤ m0 j := fun j => by
      dsimp only [m0]
      split_ifs <;> omega
    have hprod_le0 : ∏ j : Fin c, (m j + 1) ≤ ∏ j : Fin c, (m0 j + 1) :=
      Finset.prod_le_prod' (fun j _ => Nat.add_le_add_right (hm_le j) 1)
    have hsum0 : ∑ j : Fin c, m0 j = k := by
      have h1 : ∑ j : Fin c, m0 j = m0 j0 + ∑ j ∈ Finset.univ.erase j0, m0 j :=
        (Finset.add_sum_erase Finset.univ m0 (Finset.mem_univ j0)).symm
      have h2 : ∑ j : Fin c, m j = m j0 + ∑ j ∈ Finset.univ.erase j0, m j :=
        (Finset.add_sum_erase Finset.univ m (Finset.mem_univ j0)).symm
      have her : ∑ j ∈ Finset.univ.erase j0, m0 j = ∑ j ∈ Finset.univ.erase j0, m j :=
        Finset.sum_congr rfl (fun j hj => by
          have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
          simp [m0, hne])
      have hm0j0 : m0 j0 = m j0 + rem := by simp [m0]
      omega
    have hm0_le_k : ∀ j : Fin c, m0 j ≤ k := fun j => by
      have hle : m0 j ≤ ∑ j' : Fin c, m0 j' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    let f0 : Fin c → Fin (k + 1) := fun j => ⟨m0 j, Nat.lt_succ_of_le (hm0_le_k j)⟩
    let Sk : Finset (Fin c → Fin (k + 1)) :=
      Finset.univ.filter (fun f => ∑ j : Fin c, (f j).val = k)
    have hf0_mem : f0 ∈ Sk := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hsum0⟩
    have hSk_ne : Sk.Nonempty := ⟨f0, hf0_mem⟩
    rcases Finset.exists_max_image Sk (fun f => ∏ j : Fin c, ((f j).val + 1)) hSk_ne with
      ⟨fstar, hfstar_mem, hfstar_max⟩
    have hfstar_sum : ∑ j : Fin c, (fstar j).val = k := (Finset.mem_filter.mp hfstar_mem).2
    have hbal : ∀ a b : Fin c, (fstar a).val ≤ (fstar b).val + 1 := by
      intro a b
      by_contra hgt
      have hab_gt : (fstar b).val + 2 ≤ (fstar a).val := by omega
      have hab_ne : a ≠ b := by intro h; rw [h] at hab_gt; omega
      have hfa_le : (fstar a).val ≤ k := by omega
      have hfb_lt : (fstar b).val + 1 < k + 1 := by omega
      have hfa_lt : (fstar a).val - 1 < k + 1 := by omega
      let f' : Fin c → Fin (k + 1) := fun j =>
        if j = a then ⟨(fstar a).val - 1, hfa_lt⟩
        else if j = b then ⟨(fstar b).val + 1, hfb_lt⟩
        else fstar j
      have hb_mem : b ∈ (Finset.univ : Finset (Fin c)).erase a :=
        Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b⟩
      have hsum_f' : ∑ j : Fin c, (f' j).val = k := by
        have hs1 : ∑ j : Fin c, (f' j).val =
            (f' a).val + ((f' b).val + ∑ j ∈ (Finset.univ.erase a).erase b, (f' j).val) := by
          rw [← Finset.add_sum_erase Finset.univ (fun j => (f' j).val) (Finset.mem_univ a),
              ← Finset.add_sum_erase (Finset.univ.erase a) (fun j => (f' j).val) hb_mem]
        have hs2 : ∑ j : Fin c, (fstar j).val =
            (fstar a).val + ((fstar b).val + ∑ j ∈ (Finset.univ.erase a).erase b, (fstar j).val) := by
          rw [← Finset.add_sum_erase Finset.univ (fun j => (fstar j).val) (Finset.mem_univ a),
              ← Finset.add_sum_erase (Finset.univ.erase a) (fun j => (fstar j).val) hb_mem]
        have hrest : ∑ j ∈ (Finset.univ.erase a).erase b, (f' j).val =
            ∑ j ∈ (Finset.univ.erase a).erase b, (fstar j).val :=
          Finset.sum_congr rfl (fun j hj => by
            have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
            have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [f', hja, hjb])
        have hfa' : (f' a).val = (fstar a).val - 1 := by simp [f']
        have hfb' : (f' b).val = (fstar b).val + 1 := by simp [f', hab_ne.symm]
        omega
      have hf'_mem : f' ∈ Sk := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_f'⟩
      have hle_max := hfstar_max f' hf'_mem
      have hp1 : ∏ j : Fin c, ((f' j).val + 1) =
          ((f' a).val + 1) * (((f' b).val + 1) * ∏ j ∈ (Finset.univ.erase a).erase b, ((f' j).val + 1)) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j => (f' j).val + 1) (Finset.mem_univ a),
            ← Finset.mul_prod_erase (Finset.univ.erase a) (fun j => (f' j).val + 1) hb_mem]
      have hp2 : ∏ j : Fin c, ((fstar j).val + 1) =
          ((fstar a).val + 1) * (((fstar b).val + 1) * ∏ j ∈ (Finset.univ.erase a).erase b, ((fstar j).val + 1)) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j => (fstar j).val + 1) (Finset.mem_univ a),
            ← Finset.mul_prod_erase (Finset.univ.erase a) (fun j => (fstar j).val + 1) hb_mem]
      have hprest : ∏ j ∈ (Finset.univ.erase a).erase b, ((f' j).val + 1) =
          ∏ j ∈ (Finset.univ.erase a).erase b, ((fstar j).val + 1) :=
        Finset.prod_congr rfl (fun j hj => by
          have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
          have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [f', hja, hjb])
      have hpos : 0 < ∏ j ∈ (Finset.univ.erase a).erase b, ((fstar j).val + 1) :=
        Finset.prod_pos (fun _ _ => Nat.succ_pos _)
      have hfa' : (f' a).val = (fstar a).val - 1 := by simp [f']
      have hfb' : (f' b).val = (fstar b).val + 1 := by simp [f', hab_ne.symm]
      have hpair_lt : ((fstar a).val + 1) * ((fstar b).val + 1) < ((f' a).val + 1) * ((f' b).val + 1) := by
        rw [hfa', hfb']
        have h1 : (fstar a).val - 1 + 1 = (fstar a).val := by omega
        rw [h1]
        nlinarith
      rw [hp1, hp2, hprest] at hle_max
      nlinarith
    have huniv_ne : (Finset.univ : Finset (Fin c)).Nonempty := ⟨j0, Finset.mem_univ j0⟩
    let low : Nat := (Finset.univ : Finset (Fin c)).inf' huniv_ne (fun j => (fstar j).val)
    rcases Finset.exists_mem_eq_inf' huniv_ne (fun j => (fstar j).val) with ⟨jmin, _, hjmin⟩
    have hlow_le : ∀ j : Fin c, low ≤ (fstar j).val := fun j => Finset.inf'_le _ (Finset.mem_univ j)
    have hle_low1 : ∀ j : Fin c, (fstar j).val ≤ low + 1 := fun j => by
      have := hbal j jmin; omega
    let hiSet : Finset (Fin c) := Finset.univ.filter (fun j => (fstar j).val = low + 1)
    have hjmin_not : jmin ∉ hiSet := by
      simp only [hiSet, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hhi_lt : hiSet.card < c := by
      have hsub : hiSet ⊆ Finset.univ.erase jmin := fun j hj =>
        Finset.mem_erase.mpr ⟨fun h => hjmin_not (h ▸ hj), Finset.mem_univ j⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ jmin), Finset.card_univ, Fintype.card_fin] at hle
      omega
    have hsum_decomp : ∑ j : Fin c, (fstar j).val = c * low + hiSet.card := by
      have hpt : ∀ j : Fin c, (fstar j).val = low + (if j ∈ hiSet then 1 else 0) := fun j => by
        have h1 := hlow_le j
        have h2 := hle_low1 j
        by_cases hj : j ∈ hiSet
        · have heq : (fstar j).val = low + 1 := (Finset.mem_filter.mp hj).2
          simp [hj, heq]
        · have hne : (fstar j).val ≠ low + 1 := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          simp [hj]; omega
      calc ∑ j : Fin c, (fstar j).val
          = ∑ j : Fin c, (low + (if j ∈ hiSet then 1 else 0)) := Finset.sum_congr rfl (fun j _ => hpt j)
        _ = (∑ _j : Fin c, low) + ∑ j : Fin c, (if j ∈ hiSet then 1 else 0) := Finset.sum_add_distrib
        _ = c * low + hiSet.card := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hck : c * low + hiSet.card = k := hsum_decomp.symm.trans hfstar_sum
    have hdiv_mod : c * (k / c) + k % c = k := Nat.div_add_mod k c
    have hmod_lt : k % c < c := Nat.mod_lt k hcpos
    have hlow_eq : low = k / c := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle1 : low + 1 ≤ k / c := hlt
        have hmul := Nat.mul_le_mul_left c hle1
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      · have hle2 : k / c + 1 ≤ low := hgt
        have hmul := Nat.mul_le_mul_left c hle2
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
    have hhi_eq : hiSet.card = k % c := by
      rw [hlow_eq] at hck
      omega
    have hprod_fstar : ∏ j : Fin c, ((fstar j).val + 1) =
        (low + 2) ^ hiSet.card * (low + 1) ^ (c - hiSet.card) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin c => (fstar j).val = low + 1)]
      have hp_hi : ∏ j ∈ hiSet, ((fstar j).val + 1) = (low + 2) ^ hiSet.card := by
        calc ∏ j ∈ hiSet, ((fstar j).val + 1)
            = ∏ _j ∈ hiSet, (low + 2) := Finset.prod_congr rfl (fun j hj => by
                have := (Finset.mem_filter.mp hj).2; omega)
          _ = (low + 2) ^ hiSet.card := Finset.prod_const _
      let loSet : Finset (Fin c) := Finset.univ.filter (fun j => ¬ (fstar j).val = low + 1)
      have hlo_card : loSet.card = c - hiSet.card := by
        have hadd := card_filter_add_not (Finset.univ : Finset (Fin c)) (fun j => (fstar j).val = low + 1)
        rw [Finset.card_univ, Fintype.card_fin] at hadd
        dsimp only [loSet, hiSet] at hadd ⊢
        omega
      have hp_lo : ∏ j ∈ loSet, ((fstar j).val + 1) = (low + 1) ^ (c - hiSet.card) := by
        calc ∏ j ∈ loSet, ((fstar j).val + 1)
            = ∏ _j ∈ loSet, (low + 1) := Finset.prod_congr rfl (fun j hj => by
                have h1 := hlow_le j; have h2 := hle_low1 j
                have hne : (fstar j).val ≠ low + 1 := (Finset.mem_filter.mp hj).2
                omega)
          _ = (low + 1) ^ loSet.card := Finset.prod_const _
          _ = (low + 1) ^ (c - hiSet.card) := by rw [hlo_card]
      exact congrArg₂ (· * ·) hp_hi hp_lo
    have hprod_rhs : ∏ j : Fin c, (1 + k / c + (if j.val < k % c then 1 else 0)) =
        (k / c + 2) ^ (k % c) * (k / c + 1) ^ (c - k % c) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin c => j.val < k % c)]
      have hr_card : (Finset.univ.filter (fun j : Fin c => j.val < k % c)).card = k % c :=
        card_lt_mod_fin hmod_lt
      have hnr_card : (Finset.univ.filter (fun j : Fin c => ¬ j.val < k % c)).card = c - k % c := by
        have hadd := card_filter_add_not (Finset.univ : Finset (Fin c)) (fun j => j.val < k % c)
        rw [Finset.card_univ, Fintype.card_fin, hr_card] at hadd
        omega
      have hp1 : ∏ j ∈ Finset.univ.filter (fun j : Fin c => j.val < k % c),
          (1 + k / c + (if j.val < k % c then 1 else 0)) = (k / c + 2) ^ (k % c) := by
        calc _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin c => j.val < k % c), (k / c + 2) :=
              Finset.prod_congr rfl (fun j hj => by
                have hlt : j.val < k % c := (Finset.mem_filter.mp hj).2
                simp [hlt]; omega)
          _ = (k / c + 2) ^ (k % c) := by rw [Finset.prod_const, hr_card]
      have hp2 : ∏ j ∈ Finset.univ.filter (fun j : Fin c => ¬ j.val < k % c),
          (1 + k / c + (if j.val < k % c then 1 else 0)) = (k / c + 1) ^ (c - k % c) := by
        calc _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin c => ¬ j.val < k % c), (k / c + 1) :=
              Finset.prod_congr rfl (fun j hj => by
                have hlt : ¬ j.val < k % c := (Finset.mem_filter.mp hj).2
                simp [hlt]; omega)
          _ = (k / c + 1) ^ (c - k % c) := by rw [Finset.prod_const, hnr_card]
      exact congrArg₂ (· * ·) hp1 hp2
    have hf0_le : ∏ j : Fin c, (m0 j + 1) ≤ ∏ j : Fin c, ((fstar j).val + 1) :=
      hfstar_max f0 hf0_mem
    calc ∏ j : Fin c, (m j + 1)
        ≤ ∏ j : Fin c, (m0 j + 1) := hprod_le0
      _ ≤ ∏ j : Fin c, ((fstar j).val + 1) := hf0_le
      _ = (low + 2) ^ hiSet.card * (low + 1) ^ (c - hiSet.card) := hprod_fstar
      _ = (k / c + 2) ^ (k % c) * (k / c + 1) ^ (c - k % c) := by rw [hlow_eq, hhi_eq]
      _ = ∏ j : Fin c, (1 + k / c + (if j.val < k % c then 1 else 0)) := hprod_rhs.symm

private lemma main_aux (c k : Nat) :
    let C := Fin c
    let I := Fin k
    let S := C → Nat
    let W := I → Bool
    let size := fun (F : S → W → Prop) => (Finset.univ.filter (fun x => ∃ s, F s x)).card
    let bound := ∏ j : C, (1 + k / c + (if j.val < k % c then 1 else 0))
    (∀ F, goodF F →
      (∃ (axis : I → Option C) (cut : I → Nat) (base : I → Bool),
        ∀ s x, F s x → ∀ i,
          (axis i = none → x i = base i) ∧
          (∀ j, axis i = some j → x i = (if s j < cut i then base i else !(base i)))) ∧
      size F ≤ bound) ∧
    ∃ F, goodF F ∧ size F = bound := by
  intro C I S W size bound
  constructor
  · intro F hF
    have hcoord : ∀ i : I, ∃ (ax : Option C) (ct : Nat) (bs : Bool),
        ∀ s x, F s x →
          (ax = none → x i = bs) ∧
          (∀ j, ax = some j → x i = (if s j < ct then bs else !bs)) :=
      fun i => sep_coord F hF i
    let axis : I → Option C := fun i => Classical.choose (hcoord i)
    let cut : I → Nat := fun i => Classical.choose (Classical.choose_spec (hcoord i))
    let base : I → Bool := fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (hcoord i)))
    have hrep : ∀ s x, F s x → ∀ i,
        (axis i = none → x i = base i) ∧
        (∀ j, axis i = some j → x i = (if s j < cut i then base i else !(base i))) := by
      intro s x hFsx i
      exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcoord i))) s x hFsx
    refine ⟨⟨axis, cut, base, hrep⟩, ?_⟩
    let bucket : C → Finset I := fun j => Finset.univ.filter (fun i : I => axis i = some j)
    let m : C → Nat := fun j => (bucket j).card
    have hm_sum : ∑ j : C, m j ≤ k := by
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset C) bucket := by
        intro j1 _ j2 _ hne
        exact Finset.disjoint_left.mpr fun i hi1 hi2 => by
          have h1 : axis i = some j1 := (Finset.mem_filter.mp hi1).2
          have h2 : axis i = some j2 := (Finset.mem_filter.mp hi2).2
          rw [h1] at h2
          exact hne (Option.some.inj h2)
      have hbi : (Finset.univ.biUnion bucket).card = ∑ j : C, m j :=
        Finset.card_biUnion hdisj
      rw [← hbi]
      have hle := Finset.card_le_card (Finset.subset_univ (Finset.univ.biUnion bucket))
      simpa [I] using hle
    let imgSet : Finset W := Finset.univ.filter (fun x => ∃ s, F s x)
    let enc : imgSet → ((j : C) → Fin (m j + 1)) := fun x j =>
      let s := Classical.choose (Finset.mem_filter.mp x.property).2
      ⟨((bucket j).filter (fun i => s j < cut i)).card,
        Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))⟩
    have henc_inj : Function.Injective enc := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
      have hsx : F (Classical.choose (Finset.mem_filter.mp hx).2) x :=
        Classical.choose_spec (Finset.mem_filter.mp hx).2
      have hsy : F (Classical.choose (Finset.mem_filter.mp hy).2) y :=
        Classical.choose_spec (Finset.mem_filter.mp hy).2
      let sx := Classical.choose (Finset.mem_filter.mp hx).2
      let sy := Classical.choose (Finset.mem_filter.mp hy).2
      have hcard_eq : ∀ j : C,
          ((bucket j).filter (fun i => sx j < cut i)).card =
          ((bucket j).filter (fun i => sy j < cut i)).card := by
        intro j
        exact congrArg Fin.val (congrFun heq j)
      have hset_eq : ∀ j : C,
          (bucket j).filter (fun i => sx j < cut i) = (bucket j).filter (fun i => sy j < cut i) := by
        intro j
        rcases le_total (sx j) (sy j) with hle | hle
        · have hsub : (bucket j).filter (fun i => sy j < cut i) ⊆ (bucket j).filter (fun i => sx j < cut i) := by
            intro i hi
            rw [Finset.mem_filter] at hi ⊢
            exact ⟨hi.1, lt_of_le_of_lt hle hi.2⟩
          exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq (hcard_eq j))).symm
        · have hsub : (bucket j).filter (fun i => sx j < cut i) ⊆ (bucket j).filter (fun i => sy j < cut i) := by
            intro i hi
            rw [Finset.mem_filter] at hi ⊢
            exact ⟨hi.1, lt_of_le_of_lt hle hi.2⟩
          exact Finset.eq_of_subset_of_card_le hsub (le_of_eq (hcard_eq j).symm)
      apply Subtype.ext
      funext i
      dsimp only
      cases hax : axis i with
      | none =>
        rw [(hrep sx x hsx i).1 hax, (hrep sy y hsy i).1 hax]
      | some j =>
        rw [(hrep sx x hsx i).2 j hax, (hrep sy y hsy i).2 j hax]
        have hib : i ∈ bucket j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hax⟩
        have hiff : sx j < cut i ↔ sy j < cut i := by
          have hmem := Finset.ext_iff.mp (hset_eq j) i
          simp only [Finset.mem_filter, hib, true_and] at hmem
          exact hmem
        simp [hiff]
    have hcard_le : imgSet.card ≤ ∏ j : C, (m j + 1) := by
      have h1 : Fintype.card imgSet ≤ Fintype.card ((j : C) → Fin (m j + 1)) :=
        Fintype.card_le_of_injective enc henc_inj
      rw [Fintype.card_coe, Fintype.card_pi] at h1
      simpa [Fintype.card_fin] using h1
    exact le_trans hcard_le (prod_le_balanced m hm_sum)
  · by_cases hc : c = 0
    · subst hc
      let F : S → W → Prop := fun _ x => x = fun _ => false
      refine ⟨F, ⟨fun _ x y hx hy => hx.trans hy.symm, fun _ _ _ x y z hx hy hz => ?_⟩, ?_⟩
      · subst hx; subst hy; subst hz
        funext i; rfl
      · dsimp only [size, bound]
        have hrhs : (∏ j : C, (1 + k / 0 + if j.val < k % 0 then 1 else 0)) = 1 := by
          simp [C]
        rw [hrhs]
        exact Finset.card_eq_one.mpr ⟨fun _ => false, by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, F]
          exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨Fin.elim0, hx⟩⟩⟩
    · have hcpos : 0 < c := Nat.pos_of_ne_zero hc
      let b : C → Nat := fun j => k / c + (if j.val < k % c then 1 else 0)
      let F : S → W → Prop := fun s x =>
        ∀ i : I, x i = decide (i.val / c < s ⟨i.val % c, Nat.mod_lt i.val hcpos⟩)
      have hgood : goodF F := by
        refine ⟨fun s x y hx hy => funext (fun i => (hx i).trans (hy i).symm), ?_⟩
        intro a b' d x y z ha hb hd i
        dsimp only [wmW, smS]
        rw [ha i, hb i, hd i]
        exact (lt_medNat_bool _ _ _ _).symm
      refine ⟨F, hgood, ?_⟩
      let encW : ((j : C) → Fin (b j + 1)) → W := fun v i =>
        decide (i.val / c < (v ⟨i.val % c, Nat.mod_lt i.val hcpos⟩).val)
      have hquot_lt : ∀ i : I, i.val / c < b ⟨i.val % c, Nat.mod_lt i.val hcpos⟩ := by
        intro i
        dsimp only [b]
        have hdm1 := Nat.div_add_mod i.val c
        have hdm2 := Nat.div_add_mod k c
        have hmod2 := Nat.mod_lt k hcpos
        have hilt := i.isLt
        split_ifs with hlt
        · by_contra hge
          have hle : k / c + 1 ≤ i.val / c := Nat.le_of_not_lt hge
          have hmul := Nat.mul_le_mul_left c hle
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
        · by_contra hge
          have hle : k / c ≤ i.val / c := by omega
          have hmul := Nat.mul_le_mul_left c hle
          omega
      have hback_lt : ∀ (j : C) (t : Nat), t < b j → t * c + j.val < k := by
        intro j t ht
        dsimp only [b] at ht
        have hdm2 := Nat.div_add_mod k c
        have hjlt := j.isLt
        split_ifs at ht with hlt
        · have ht' : t ≤ k / c := by omega
          have hmul := Nat.mul_le_mul_left c ht'
          rw [Nat.mul_comm t c]
          omega
        · have ht' : t + 1 ≤ k / c := by omega
          have hmul := Nat.mul_le_mul_left c ht'
          rw [Nat.mul_add, Nat.mul_one] at hmul
          rw [Nat.mul_comm t c]
          omega
      have henc_inj : Function.Injective encW := by
        intro v1 v2 heq
        funext j
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have ht_lt : (v1 j).val < b j := by have := (v2 j).isLt; omega
          let i : I := ⟨(v1 j).val * c + j.val, hback_lt j (v1 j).val ht_lt⟩
          have hmod : i.val % c = j.val := by
            dsimp only [i]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
          have hdiv : i.val / c = (v1 j).val := by
            dsimp only [i]
            rw [Nat.mul_comm, Nat.mul_add_div hcpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
          have hj_eq : (⟨i.val % c, Nat.mod_lt i.val hcpos⟩ : C) = j := Fin.ext hmod
          have hci := congrFun heq i
          dsimp only [encW] at hci
          rw [hj_eq, hdiv] at hci
          have h1 : decide ((v1 j).val < (v1 j).val) = false := by simp
          have h2 : decide ((v1 j).val < (v2 j).val) = true := by simp [hlt]
          rw [h1, h2] at hci
          cases hci
        · have ht_lt : (v2 j).val < b j := by have := (v1 j).isLt; omega
          let i : I := ⟨(v2 j).val * c + j.val, hback_lt j (v2 j).val ht_lt⟩
          have hmod : i.val % c = j.val := by
            dsimp only [i]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
          have hdiv : i.val / c = (v2 j).val := by
            dsimp only [i]
            rw [Nat.mul_comm, Nat.mul_add_div hcpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
          have hj_eq : (⟨i.val % c, Nat.mod_lt i.val hcpos⟩ : C) = j := Fin.ext hmod
          have hci := congrFun heq i
          dsimp only [encW] at hci
          rw [hj_eq, hdiv] at hci
          have h1 : decide ((v2 j).val < (v1 j).val) = true := by simp [hgt]
          have h2 : decide ((v2 j).val < (v2 j).val) = false := by simp
          rw [h1, h2] at hci
          cases hci
      have himg_eq : Finset.univ.filter (fun x : W => ∃ s : S, F s x) = Finset.univ.image encW := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨s, hs⟩
          let v : (j : C) → Fin (b j + 1) := fun j =>
            ⟨min (s j) (b j), Nat.lt_succ_of_le (min_le_right _ _)⟩
          refine ⟨v, funext (fun i => ?_)⟩
          rw [hs i]
          dsimp only [encW, v]
          have hqi := hquot_lt i
          by_cases hlt : i.val / c < s ⟨i.val % c, Nat.mod_lt i.val hcpos⟩
          · have hmin : i.val / c < min (s ⟨i.val % c, Nat.mod_lt i.val hcpos⟩)
                (b ⟨i.val % c, Nat.mod_lt i.val hcpos⟩) := lt_min hlt hqi
            simp [hlt, hmin]
          · have hmin : ¬ i.val / c < min (s ⟨i.val % c, Nat.mod_lt i.val hcpos⟩)
                (b ⟨i.val % c, Nat.mod_lt i.val hcpos⟩) := fun hm => hlt (lt_of_lt_of_le hm (min_le_left _ _))
            simp [hlt, hmin]
        · rintro ⟨v, rfl⟩
          exact ⟨fun j => (v j).val, fun _ => rfl⟩
      dsimp only [size, bound]
      rw [himg_eq, Finset.card_image_of_injective _ henc_inj, Finset.card_univ, Fintype.card_pi]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [Fintype.card_fin]
      dsimp only [b]
      omega

end PEqualNP.Outside.L_meta_61188_aux

theorem PEqualNP.Outside.L_meta_61188 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ c k : Nat, let C := Fin c
  let I := Fin k
  let S := C → Nat
  let W := I → Bool
  let med := fun a b d : Nat => max (min a b) (min (max a b) d)
  let sm := fun (a b d : S) j => med (a j) (b j) (d j)
  let wm := fun (a b d : W) i => (a i && b i) || (a i && d i) || (b i && d i)
  let good := fun (F : S → W → Prop) =>
    (∀ s x y, F s x → F s y → x = y) ∧
    ∀ a b d x y z, F a x → F b y → F d z → F (sm a b d) (wm x y z)
  let size := fun (F : S → W → Prop) => (Finset.univ.filter (fun x => ∃ s, F s x)).card
  let bound := ∏ j : C, (1 + k / c + (if j.val < k % c then 1 else 0))
  (∀ F, good F →
    (∃ (axis : I → Option C) (cut : I → Nat) (base : I → Bool),
      ∀ s x, F s x → ∀ i,
        (axis i = none → x i = base i) ∧
        (∀ j, axis i = some j → x i = (if s j < cut i then base i else !(base i)))) ∧
    size F ≤ bound) ∧
  ∃ F, good F ∧ size F = bound := by
  intro c k
  have hmain := PEqualNP.Outside.L_meta_61188_aux.main_aux c k
  dsimp only at hmain ⊢
  have hbound_eq :
      (∏ j : Fin c, (1 + k / c + @ite Nat (j.val < k % c) (Classical.propDecidable _) 1 0)) =
      (∏ j : Fin c, (1 + k / c + @ite Nat (j.val < k % c) (Nat.decLt _ _) 1 0)) := by
    refine Finset.prod_congr rfl (fun j _ => ?_)
    congr 1
    by_cases h : j.val < k % c <;> simp [h]
  refine ⟨fun F hF => ?_, ?_⟩
  · have h1 := hmain.1 F hF
    rcases h1.1 with ⟨axis, cut, base, hrep⟩
    refine ⟨⟨axis, cut, base, fun s x hFsx i => ⟨(hrep s x hFsx i).1, fun j hj => ?_⟩⟩, ?_⟩
    · have h := (hrep s x hFsx i).2 j hj
      by_cases hlt : s j < cut i
      · simp only [hlt, ↓reduceIte] at h ⊢; exact h
      · simp only [hlt, ↓reduceIte] at h ⊢; exact h
    · rw [hbound_eq]
      convert h1.2 using 1
      congr 1; ext x; simp
  · rcases hmain.2 with ⟨F, hF, hsz⟩
    refine ⟨F, hF, ?_⟩
    rw [hbound_eq]
    convert hsz using 1
    congr 1; ext x; simp
