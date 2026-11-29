import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.L_meta_61227

abbrev T (n : Nat) := Option (Fin n × Bool)
abbrev V (n : Nat) := T n × Fin 3

def midD {n : Nat} (i : Fin n) : T n := some (i, false)
def tipD {n : Nat} (i : Fin n) : T n := some (i, true)

def downD {n : Nat} (s u : T n) : Prop :=
  ∃ i, (s = none ∧ u = midD i) ∨ (s = midD i ∧ u = tipD i)

def edgeD {n : Nat} (x y : V n) : Prop :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.2 = y.2 ∧ (downD x.1 y.1 ∨ downD y.1 x.1))

def shift3 (a s : Fin 3) : Fin 3 :=
  ⟨(a.val + s.val) % 3, Nat.mod_lt _ (by omega)⟩

lemma shift3_zero (a : Fin 3) : shift3 a 0 = a := by
  fin_cases a <;> decide

lemma shift3_zero_left (s : Fin 3) : shift3 0 s = s := by
  fin_cases s <;> decide

lemma shift3_ne_of_ne (a b s : Fin 3) (h : a ≠ b) : shift3 a s ≠ shift3 b s := by
  revert h; fin_cases a <;> fin_cases b <;> fin_cases s <;> decide

lemma shift3_ne_of_shift_ne (a s1 s2 : Fin 3) (h : s1 ≠ s2) : shift3 a s1 ≠ shift3 a s2 := by
  revert h; fin_cases a <;> fin_cases s1 <;> fin_cases s2 <;> decide

lemma derang3_class (f g : Fin 3 → Fin 3)
    (hfinj : ∀ a b, a ≠ b → f a ≠ f b)
    (hginj : ∀ a b, a ≠ b → g a ≠ g b)
    (hf : ∀ a, f a ≠ g a) :
    g 0 ≠ f 0 ∧ ∀ a, g a = shift3 (f a) ⟨(g 0 + 3 - f 0) % 3, Nat.mod_lt _ (by omega)⟩ := by
  have h01 := hfinj 0 1 (by decide)
  have h02 := hfinj 0 2 (by decide)
  have h12 := hfinj 1 2 (by decide)
  have g01 := hginj 0 1 (by decide)
  have g02 := hginj 0 2 (by decide)
  have g12 := hginj 1 2 (by decide)
  have hne0 := hf 0
  have hne1 := hf 1
  have hne2 := hf 2
  have hall : ∀ (f0 f1 f2 g0 g1 g2 : Fin 3),
      f0 ≠ f1 → f0 ≠ f2 → f1 ≠ f2 →
      g0 ≠ g1 → g0 ≠ g2 → g1 ≠ g2 →
      f0 ≠ g0 → f1 ≠ g1 → f2 ≠ g2 →
      g0 ≠ f0 ∧
      g0 = shift3 f0 ⟨(g0.val + 3 - f0.val) % 3, Nat.mod_lt _ (by omega)⟩ ∧
      g1 = shift3 f1 ⟨(g0.val + 3 - f0.val) % 3, Nat.mod_lt _ (by omega)⟩ ∧
      g2 = shift3 f2 ⟨(g0.val + 3 - f0.val) % 3, Nat.mod_lt _ (by omega)⟩ := by
    intro f0 f1 f2 g0 g1 g2
    fin_cases f0 <;> fin_cases f1 <;> fin_cases f2 <;>
      fin_cases g0 <;> fin_cases g1 <;> fin_cases g2 <;> decide
  obtain ⟨h1, h2, h3, h4⟩ := hall (f 0) (f 1) (f 2) (g 0) (g 1) (g 2) h01 h02 h12 g01 g02 g12 hne0 hne1 hne2
  refine ⟨h1, fun a => ?_⟩
  fin_cases a
  · exact h2
  · exact h3
  · exact h4

lemma arm_shifts {n : Nat} (c : V n → Fin 3)
    (hnone : ∀ a, c (none, a) = a)
    (hedge : ∀ x y, edgeD x y → c x ≠ c y) (i : Fin n) :
    c (midD i, 0) ≠ 0 ∧
    c (tipD i, 0) ≠ c (midD i, 0) ∧
    (∀ a, c (midD i, a) = shift3 a (c (midD i, 0))) ∧
    (∀ a, c (tipD i, a) = shift3 a (c (tipD i, 0))) := by
  have hmid_inj : ∀ a b, a ≠ b → c (midD i, a) ≠ c (midD i, b) :=
    fun a b hab => hedge (midD i, a) (midD i, b) (Or.inl ⟨rfl, hab⟩)
  have htip_inj : ∀ a b, a ≠ b → c (tipD i, a) ≠ c (tipD i, b) :=
    fun a b hab => hedge (tipD i, a) (tipD i, b) (Or.inl ⟨rfl, hab⟩)
  have h01 : ∀ a, (fun b => b) a ≠ c (midD i, a) := fun a => by
    have h := hedge (none, a) (midD i, a) (Or.inr ⟨rfl, Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩)
    rwa [hnone a] at h
  have h12 : ∀ a, c (midD i, a) ≠ c (tipD i, a) := fun a =>
    hedge (midD i, a) (tipD i, a) (Or.inr ⟨rfl, Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩)
  obtain ⟨hm0, hmid_eq⟩ := derang3_class (fun a => a) (fun a => c (midD i, a)) (fun _ _ h => h) hmid_inj h01
  obtain ⟨ht0, htip_eq⟩ := derang3_class (fun a => c (midD i, a)) (fun a => c (tipD i, a)) hmid_inj htip_inj h12
  have hmid_simp : ∀ a, c (midD i, a) = shift3 a (c (midD i, 0)) := by
    intro a
    rw [hmid_eq a]
    have hval : (⟨((c (midD i, 0)).val + 3 - (0 : Fin 3).val) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = c (midD i, 0) := by
      generalize c (midD i, 0) = x; fin_cases x <;> decide
    rw [hval]
  have htip_simp : ∀ a, c (tipD i, a) = shift3 a (c (tipD i, 0)) := by
    intro a
    rw [htip_eq a, hmid_simp a]
    generalize c (midD i, 0) = m
    generalize c (tipD i, 0) = t
    fin_cases a <;> fin_cases m <;> fin_cases t <;> decide
  exact ⟨hm0, ht0, hmid_simp, htip_simp⟩

def armMidShift (z_i : Fin 3) (b : Bool) : Fin 3 :=
  if z_i = 0 then (if b then 2 else 1)
  else if z_i = 1 then 2
  else 1

lemma armMidShift_props (z_i : Fin 3) (b : Bool) :
    armMidShift z_i b ≠ 0 ∧ armMidShift z_i b ≠ z_i := by
  fin_cases z_i <;> cases b <;> decide

def mkColor {n : Nat} (z : Fin n → Fin 3) (b : {i : Fin n // z i = 0} → Bool) : V n → Fin 3
  | (none, a) => a
  | (some (i, false), a) =>
      shift3 a (if h : z i = 0 then (if b ⟨i, h⟩ then 2 else 1) else if z i = 1 then 2 else 1)
  | (some (i, true), a) => shift3 a (z i)

lemma mkColor_valid {n : Nat} (z : Fin n → Fin 3) (b : {i : Fin n // z i = 0} → Bool) :
    (∀ a, mkColor z b (none, a) = a) ∧
    (∀ x y, edgeD x y → mkColor z b x ≠ mkColor z b y) ∧
    (∀ i, mkColor z b (tipD i, 0) = z i) := by
  refine ⟨fun _ => rfl, ?_, fun i => shift3_zero_left (z i)⟩
  have hmid_ne : ∀ i : Fin n,
      let s := if h : z i = 0 then (if b ⟨i, h⟩ then 2 else 1) else if z i = 1 then 2 else 1
      s ≠ 0 ∧ s ≠ z i := by
    intro i
    by_cases h : z i = 0
    · dsimp only; rw [dif_pos h, h]; cases b ⟨i, h⟩ <;> decide
    · dsimp only; rw [dif_neg h]
      revert h; generalize z i = zi; fin_cases zi <;> decide
  have hdown_ne : ∀ s u a, downD s u → mkColor z b (s, a) ≠ mkColor z b (u, a) := by
    rintro s u a ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · dsimp [mkColor, midD]
      have hneq := shift3_ne_of_shift_ne a 0 _ (hmid_ne i).1.symm
      rwa [shift3_zero a] at hneq
    · dsimp [mkColor, midD, tipD]
      exact shift3_ne_of_shift_ne a _ (z i) (hmid_ne i).2
  intro x y hxy
  rcases hxy with ⟨h1, h2⟩ | ⟨h2, hdown | hdown⟩
  · rcases x with ⟨sx, ax⟩; rcases y with ⟨sy, ay⟩
    dsimp at h1 h2; subst h1
    cases sx with
    | none => exact h2
    | some p =>
      rcases p with ⟨i, fl⟩
      cases fl
      · exact shift3_ne_of_ne ax ay _ h2
      · exact shift3_ne_of_ne ax ay _ h2
  · rcases x with ⟨sx, ax⟩; rcases y with ⟨sy, ay⟩
    dsimp at h2; subst h2
    exact hdown_ne sx sy ax hdown
  · rcases x with ⟨sx, ax⟩; rcases y with ⟨sy, ay⟩
    dsimp at h2; subst h2
    exact (hdown_ne sy sx ax hdown).symm

noncomputable def fiberD {n : Nat} (G : SimpleGraph (V n)) (z : Fin n → Fin 3) : Finset (V n → Fin 3) := by
  classical
  exact (Finset.univ : Finset (V n → Fin 3)).filter (fun c =>
    (∀ a, c (none, a) = a) ∧ (∀ x y, G.Adj x y → c x ≠ c y) ∧ (∀ i, c (tipD i, 0) = z i))

lemma fiber_card_of_eq_edge {n : Nat} (G : SimpleGraph (V n))
    (hG : ∀ x y, G.Adj x y ↔ edgeD x y) (z : Fin n → Fin 3) :
    (fiberD G z).card = 2 ^ ((Finset.univ : Finset (Fin n)).filter (fun i => z i = 0)).card := by
  classical
  have hcard_fn : (Finset.univ : Finset ({i : Fin n // z i = 0} → Bool)).card =
      2 ^ ((Finset.univ : Finset (Fin n)).filter (fun i => z i = 0)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
  rw [← hcard_fn]
  symm
  apply Finset.card_bij (fun (b : {i : Fin n // z i = 0} → Bool) _ => mkColor z b)
  · intro b _
    obtain ⟨h1, h2, h3⟩ := mkColor_valid z b
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, fun x y hxy => h2 x y ((hG x y).mp hxy), h3⟩
  · intro b1 _ b2 _ heq
    funext ⟨i, hi⟩
    have hpt := congrFun heq (midD i, 0)
    dsimp [mkColor, midD] at hpt
    rw [dif_pos hi, dif_pos hi, shift3_zero_left, shift3_zero_left] at hpt
    cases hb1 : b1 ⟨i, hi⟩ <;> cases hb2 : b2 ⟨i, hi⟩ <;> simp_all
  · intro c hc
    rcases Finset.mem_filter.mp hc with ⟨_, hnone, hGadj, htip⟩
    have hedge : ∀ x y, edgeD x y → c x ≠ c y := fun x y h => hGadj x y ((hG x y).mpr h)
    let b : {i : Fin n // z i = 0} → Bool := fun x => decide (c (midD x.1, 0) = 2)
    refine ⟨b, Finset.mem_univ _, ?_⟩
    funext ⟨s, a⟩
    cases s with
    | none => exact (hnone a).symm
    | some p =>
      rcases p with ⟨i, fl⟩
      obtain ⟨hm0, ht0, hmid_eq, htip_eq⟩ := arm_shifts c hnone hedge i
      cases fl
      · change shift3 a _ = c (midD i, a)
        rw [hmid_eq a]
        congr 1
        by_cases hzi : z i = 0
        · rw [dif_pos hzi]
          dsimp [b]
          have hfin : ∀ (m : Fin 3), m ≠ 0 → (if m = 2 then (2 : Fin 3) else 1) = m := by
            intro m hm; revert hm; fin_cases m <;> decide
          have heq : (if decide (c (midD i, 0) = 2) = true then (2 : Fin 3) else 1) =
              (if c (midD i, 0) = 2 then (2 : Fin 3) else 1) := by
            by_cases h2 : c (midD i, 0) = 2 <;> simp [h2]
          rw [heq]
          exact hfin (c (midD i, 0)) hm0
        · rw [dif_neg hzi]
          have hti : c (tipD i, 0) = z i := htip i
          rw [hti] at ht0
          revert hm0 ht0 hzi
          generalize c (midD i, 0) = m
          generalize z i = zi
          fin_cases m <;> fin_cases zi <;> decide
      · change shift3 a (z i) = c (tipD i, a)
        rw [htip_eq a, htip i]

lemma force_mid {n : Nat} (c : V n → Fin 3) (hnone : ∀ a, c (none, a) = a)
    (hedge : ∀ x y, edgeD x y → c x ≠ c y) (i : Fin n) (a col : Fin 3) (hne : col ≠ a) :
    ∃ zi : Fin 3, c (tipD i, 0) = zi → c (midD i, a) = col := by
  let zi : Fin 3 := if shift3 a 2 = col then 1 else 2
  refine ⟨zi, fun htip => ?_⟩
  obtain ⟨hm0, ht0, hmid_eq, _⟩ := arm_shifts c hnone hedge i
  rw [hmid_eq a]
  rw [htip] at ht0
  revert hne hm0 ht0
  dsimp [zi]
  generalize c (midD i, 0) = m
  fin_cases a <;> fin_cases col <;> fin_cases m <;> decide

lemma force_tip {n : Nat} (c : V n → Fin 3) (hnone : ∀ a, c (none, a) = a)
    (hedge : ∀ x y, edgeD x y → c x ≠ c y) (i : Fin n) (a col : Fin 3) :
    ∃ zi : Fin 3, c (tipD i, 0) = zi → c (tipD i, a) = col := by
  let zi : Fin 3 := ⟨(col.val + 3 - a.val) % 3, Nat.mod_lt _ (by omega)⟩
  refine ⟨zi, fun htip => ?_⟩
  obtain ⟨_, _, _, htip_eq⟩ := arm_shifts c hnone hedge i
  rw [htip_eq a, htip]
  dsimp [zi]
  fin_cases a <;> fin_cases col <;> decide

lemma exists_bad_z {n : Nat} {x y : V n} (hne : x ≠ y) (hnot : ¬ edgeD x y) :
    ∃ z : Fin n → Fin 3, ∀ c : V n → Fin 3,
      (∀ a, c (none, a) = a) →
      (∀ u v, edgeD u v → c u ≠ c v) →
      (∀ i, c (tipD i, 0) = z i) →
      c x = c y := by
  rcases x with ⟨sx, a⟩; rcases y with ⟨sy, b⟩
  have hsne : sx ≠ sy := by
    intro h; subst h
    have hab : a ≠ b := fun h' => hne (Prod.ext rfl h')
    exact hnot (Or.inl ⟨rfl, hab⟩)
  have hmid_val : ∀ (a col : Fin 3), col ≠ a →
      let zi : Fin 3 := if shift3 a 2 = col then 1 else 2
      ∀ c : V n → Fin 3, (∀ u, c (none, u) = u) → (∀ u v, edgeD u v → c u ≠ c v) →
        ∀ i, c (tipD i, 0) = zi → c (midD i, a) = col := by
    intro a col hne_col zi c hnone hedge i htip
    obtain ⟨hm0, ht0, hmid_eq, _⟩ := arm_shifts c hnone hedge i
    rw [hmid_eq a]; rw [htip] at ht0
    revert hne_col hm0 ht0; dsimp [zi]; generalize c (midD i, 0) = m
    fin_cases a <;> fin_cases col <;> fin_cases m <;> decide
  have htip_val : ∀ (a col : Fin 3),
      let zi : Fin 3 := ⟨(col.val + 3 - a.val) % 3, Nat.mod_lt _ (by omega)⟩
      ∀ c : V n → Fin 3, (∀ u, c (none, u) = u) → (∀ u v, edgeD u v → c u ≠ c v) →
        ∀ i, c (tipD i, 0) = zi → c (tipD i, a) = col := by
    intro a col zi c hnone hedge i htip
    obtain ⟨_, _, _, htip_eq⟩ := arm_shifts c hnone hedge i
    rw [htip_eq a, htip]; dsimp [zi]
    fin_cases a <;> fin_cases col <;> decide
  cases sx with
  | none =>
    cases sy with
    | none => exact absurd rfl hsne
    | some py =>
      rcases py with ⟨i, fly⟩
      cases fly
      · have hab : a ≠ b := fun h => hnot (Or.inr ⟨h, Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩)
        refine ⟨fun _ => if shift3 b 2 = a then 1 else 2, fun c hnone hedge htip => ?_⟩
        rw [hnone a]
        exact (hmid_val b a hab c hnone hedge i (htip i)).symm
      · refine ⟨fun _ => ⟨(a.val + 3 - b.val) % 3, Nat.mod_lt _ (by omega)⟩, fun c hnone hedge htip => ?_⟩
        rw [hnone a]
        exact (htip_val b a c hnone hedge i (htip i)).symm
  | some px =>
    rcases px with ⟨i, flx⟩
    cases sy with
    | none =>
      cases flx
      · have hab : b ≠ a := fun h => hnot (Or.inr ⟨h.symm, Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩)
        refine ⟨fun _ => if shift3 a 2 = b then 1 else 2, fun c hnone hedge htip => ?_⟩
        rw [hnone b]
        exact hmid_val a b hab c hnone hedge i (htip i)
      · refine ⟨fun _ => ⟨(b.val + 3 - a.val) % 3, Nat.mod_lt _ (by omega)⟩, fun c hnone hedge htip => ?_⟩
        rw [hnone b]
        exact htip_val a b c hnone hedge i (htip i)
    | some py =>
      rcases py with ⟨j, fly⟩
      by_cases hij : i = j
      · subst hij
        cases flx <;> cases fly
        · exact absurd rfl hsne
        · have hab : a ≠ b := fun h => hnot (Or.inr ⟨h, Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩)
          let zi : Fin 3 := if b = shift3 a 1 then 1 else 2
          refine ⟨fun _ => zi, fun c hnone hedge htip => ?_⟩
          obtain ⟨hm0, ht0, hmid_eq, htip_eq⟩ := arm_shifts c hnone hedge i
          change c (midD i, a) = c (tipD i, b)
          rw [hmid_eq a, htip_eq b, htip i]
          rw [htip i] at ht0
          revert hab hm0 ht0; dsimp [zi]; generalize c (midD i, 0) = m
          fin_cases a <;> fin_cases b <;> fin_cases m <;> decide
        · have hab : a ≠ b := fun h => hnot (Or.inr ⟨h, Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩)
          let zi : Fin 3 := if a = shift3 b 1 then 1 else 2
          refine ⟨fun _ => zi, fun c hnone hedge htip => ?_⟩
          obtain ⟨hm0, ht0, hmid_eq, htip_eq⟩ := arm_shifts c hnone hedge i
          change c (tipD i, a) = c (midD i, b)
          rw [hmid_eq b, htip_eq a, htip i]
          rw [htip i] at ht0
          revert hab hm0 ht0; dsimp [zi]; generalize c (midD i, 0) = m
          fin_cases a <;> fin_cases b <;> fin_cases m <;> decide
        · exact absurd rfl hsne
      · have hcol_ex : ∃ col : Fin 3, col ≠ a ∧ col ≠ b := by
          fin_cases a <;> fin_cases b
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
        obtain ⟨col, hca, hcb⟩ := hcol_ex
        let zi : Fin 3 := if flx then ⟨(col.val + 3 - a.val) % 3, Nat.mod_lt _ (by omega)⟩
          else if shift3 a 2 = col then 1 else 2
        let zj : Fin 3 := if fly then ⟨(col.val + 3 - b.val) % 3, Nat.mod_lt _ (by omega)⟩
          else if shift3 b 2 = col then 1 else 2
        refine ⟨fun k => if k = i then zi else zj, fun c hnone hedge htip => ?_⟩
        have hti : c (tipD i, 0) = zi := by simpa using htip i
        have htj : c (tipD j, 0) = zj := by have hji : j ≠ i := Ne.symm hij; simpa [hji] using htip j
        have hx_col : c (some (i, flx), a) = col := by
          cases flx
          · exact hmid_val a col hca c hnone hedge i hti
          · exact htip_val a col c hnone hedge i hti
        have hy_col : c (some (j, fly), b) = col := by
          cases fly
          · exact hmid_val b col hcb c hnone hedge j htj
          · exact htip_val b col c hnone hedge j htj
        exact hx_col.trans hy_col.symm

theorem main_proof (n : Nat) (G : SimpleGraph (V n))
    (hG : ∀ x y, edgeD x y → G.Adj x y) :
    ((∀ z, (fiberD G z).Nonempty) ↔ (∀ x y, G.Adj x y ↔ edgeD x y)) ∧
    ((∀ x y, G.Adj x y ↔ edgeD x y) →
      ∀ z, (fiberD G z).card = 2 ^ ((Finset.univ : Finset (Fin n)).filter (fun i => z i = 0)).card) := by
  classical
  refine ⟨?_, fun hEq z => fiber_card_of_eq_edge G hEq z⟩
  constructor
  · intro hne x y
    refine ⟨?_, hG x y⟩
    intro hxy
    by_contra hnot
    obtain ⟨z, hz⟩ := exists_bad_z (G.ne_of_adj hxy) hnot
    obtain ⟨c, hc⟩ := hne z
    rcases Finset.mem_filter.mp hc with ⟨_, hnone, hGadj, htip⟩
    have hedge : ∀ u v, edgeD u v → c u ≠ c v := fun u v h => hGadj u v (hG u v h)
    exact hGadj x y hxy (hz c hnone hedge htip)
  · intro hEq z
    rw [← Finset.card_pos, fiber_card_of_eq_edge G hEq z]
    exact Nat.pow_pos (by omega)

lemma filter_univ_eq {α : Type} (f1 f2 : Fintype α) (p : α → Prop)
    (d1 d2 : DecidablePred p) :
    @Finset.filter α p d1 (@Finset.univ α f1) = @Finset.filter α p d2 (@Finset.univ α f2) := by
  ext x; simp

end PEqualNP.Outside.L_meta_61227

theorem PEqualNP.Outside.L_meta_61227 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat,
  let T := Option (Fin n × Bool)
  let V := T × Fin 3
  let mid := fun (i : Fin n) => (some (i,false) : T)
  let tip := fun (i : Fin n) => (some (i,true) : T)
  let down := fun (s u : T) => ∃ i, (s = none ∧ u = mid i) ∨
    (s = mid i ∧ u = tip i)
  let edge := fun (x y : V) => (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
    (x.2 = y.2 ∧ (down x.1 y.1 ∨ down y.1 x.1))
  let fiber := fun (G : SimpleGraph V) (z : Fin n → Fin 3) =>
    (Finset.univ : Finset (V → Fin 3)).filter (fun c =>
      (∀ a, c (none,a) = a) ∧ (∀ x y, G.Adj x y → c x ≠ c y) ∧
      (∀ i, c (tip i,0) = z i))
  ∀ G : SimpleGraph V, (∀ x y, edge x y → G.Adj x y) →
    ((∀ z, (fiber G z).Nonempty) ↔ (∀ x y, G.Adj x y ↔ edge x y)) ∧
    ((∀ x y, G.Adj x y ↔ edge x y) →
      ∀ z, (fiber G z).card = 2^((Finset.univ : Finset (Fin n)).filter
        (fun i => z i = 0)).card)
) := by
  intro n
  dsimp only
  intro G hG
  have hmain := PEqualNP.Outside.L_meta_61227.main_proof n G hG
  have hfeq : ∀ z : Fin n → Fin 3,
      @Finset.filter (Option (Fin n × Bool) × Fin 3 → Fin 3)
        (fun c => (∀ a, c (none, a) = a) ∧ (∀ x y, G.Adj x y → c x ≠ c y) ∧
          (∀ i, c (some (i, true), 0) = z i))
        (fun _ => Classical.propDecidable _)
        (@Finset.univ (Option (Fin n × Bool) × Fin 3 → Fin 3)
          (@Pi.instFintype (Option (Fin n × Bool) × Fin 3) (fun _ => Fin 3)
            (fun _ _ => Classical.propDecidable _) _ _)) =
      PEqualNP.Outside.L_meta_61227.fiberD G z := fun z => by
    unfold PEqualNP.Outside.L_meta_61227.fiberD
    exact PEqualNP.Outside.L_meta_61227.filter_univ_eq _ _ _ _ _
  refine ⟨?_, ?_⟩
  · constructor
    · intro h
      exact hmain.1.mp (fun z => by rw [← hfeq z]; exact h z)
    · intro h z
      rw [hfeq z]
      exact hmain.1.mpr h z
  · intro h z
    rw [hfeq z, hmain.2 h z]
    congr 2
    exact PEqualNP.Outside.L_meta_61227.filter_univ_eq _ _ _ _ _
