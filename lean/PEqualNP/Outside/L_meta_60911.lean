import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases

namespace PEqualNP.Outside.L_meta_60911

open Finset
open scoped BigOperators

abbrev Vertex (n : ℕ) := Fin n
abbrev Word (n : ℕ) := Fin n → Bool
abbrev EdgeSet (n : ℕ) := Finset (Finset (Fin n))

noncomputable def Reads (E : EdgeSet n) (code : Word n → Finset (Fin m)) : Prop :=
  ∀ e ∈ E, ∀ a : Word n, ∃ bad : Finset (Fin m),
    ∀ s : Word n, (∀ i ∈ e, s i = a i) ↔ ¬ Disjoint (code s) bad

noncomputable def Clique (E : EdgeSet n) (U : Finset (Fin n)) : Prop :=
  (U.card = 3 ∨ U.card = 4) ∧ U.powersetCard 2 ⊆ E

noncomputable def Design (E : EdgeSet n) : Prop :=
  ∃ D : EdgeSet n, (∀ U ∈ D, Clique E U) ∧ ∀ e ∈ E, ∃! U, U ∈ D ∧ e ⊆ U

noncomputable def Structure (E : EdgeSet n) (code : Word n → Finset (Fin m)) : Prop :=
  ∃ (scope : Fin m → Finset (Fin n)) (word : Fin m → Word n),
    (∀ j, Clique E (scope j) ∧ ∀ s : Word n,
      j ∈ code s ↔ ∀ i ∈ scope j, s i = word j i) ∧
      ∀ (s : Word n) (e : Finset (Fin n)), e ∈ E →
        ∃! j : Fin m, j ∈ code s ∧ e ⊆ scope j

lemma chooseTwo_succ (d : ℕ) : (d+1).choose 2 = d + d.choose 2 := by
  simpa only [Nat.choose_one_right] using Nat.choose_succ_succ d 1

lemma chooseTwo_ge (d : ℕ) (h : 3 ≤ d) : d ≤ d.choose 2 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd : d < 3
    · have : d = 2 := by omega
      subst d
      decide
    · have hd' : 3 ≤ d := by omega
      have := ih hd'
      change d+1 ≤ (d+1).choose 2
      rw [chooseTwo_succ]
      omega

lemma ratioStrict (d : ℕ) (h : 5 ≤ d) : 8 * d.choose 2 < 3 * 2^d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd : d < 5
    · have : d = 4 := by omega
      subst d
      decide
    · have hd' : 5 ≤ d := by omega
      have hp := ih hd'
      have hl := chooseTwo_ge d (by omega)
      change 8 * (d+1).choose 2 < 3 * 2^(d+1)
      rw [chooseTwo_succ, pow_succ]
      omega

lemma ratio (d : ℕ) : 8 * d.choose 2 ≤ 3 * 2^d ∧
    (8 * d.choose 2 = 3 * 2^d ↔ d = 3 ∨ d = 4) := by
  by_cases h : 5 ≤ d
  · have hs := ratioStrict d h
    refine ⟨hs.le, ?_⟩
    omega
  · have : d ≤ 4 := by omega
    interval_cases d <;> decide

noncomputable def cylinder (S : Finset (Fin n)) (w : Word n) : Finset (Word n) := by
  classical
  exact univ.filter fun x => ∀ i ∈ S, x i = w i

lemma memCylinder {S : Finset (Fin n)} {w x : Word n} :
    x ∈ cylinder S w ↔ ∀ i ∈ S, x i = w i := by
  classical
  simp [cylinder]

lemma cylinder_card (S : Finset (Fin n)) (w : Word n) :
    (cylinder S w).card = 2^(n-S.card) := by
  classical
  let C : Finset (Fin n) := Sᶜ
  let equiv : (cylinder S w) ≃ (C → Bool) :=
    { toFun := fun x i => x.val i.val
      invFun := fun z => ⟨fun i => if hi : i ∈ S then w i else z ⟨i, by simpa [C] using hi⟩,
        memCylinder.mpr (by intro i hi; simp [hi])⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ S
        · simpa [hi] using ((memCylinder.mp x.property) i hi).symm
        · simp [hi]
      right_inv := by
        intro z
        funext i
        have hi : i.val ∉ S := Finset.mem_compl.mp i.property
        simp [hi] }
  rw [← Fintype.card_coe, Fintype.card_congr equiv, Fintype.card_fun]
  simp [C]

noncomputable def fiber (code : Word n → Finset (Fin m)) (j : Fin m) : Finset (Word n) := by
  classical
  exact univ.filter fun s => j ∈ code s

lemma memFiber {code : Word n → Finset (Fin m)} {j : Fin m} {s : Word n} :
    s ∈ fiber code j ↔ j ∈ code s := by
  classical
  simp [fiber]

noncomputable def scopeOf (code : Word n → Finset (Fin m)) (w : Fin m → Word n) (j : Fin m) :
    Finset (Fin n) := by
  classical
  exact univ.filter fun i => ∀ s ∈ fiber code j, s i = w j i

lemma memScope {code : Word n → Finset (Fin m)} {w : Fin m → Word n} {j : Fin m} {i : Fin n} :
    i ∈ scopeOf code w j ↔ ∀ s ∈ fiber code j, s i = w j i := by
  classical
  simp [scopeOf]

lemma coverage {E : EdgeSet n} {code : Word n → Finset (Fin m)} (h : Reads E code)
    (w : Fin m → Word n) (hw : ∀ j, (fiber code j).Nonempty → w j ∈ fiber code j)
    (s : Word n) (e : Finset (Fin n)) (he : e ∈ E) :
    ∃ j ∈ code s, e ⊆ scopeOf code w j := by
  obtain ⟨bad, hs⟩ := h e he s
  have hnd := (hs s).mp (fun i _ => rfl)
  obtain ⟨j, hjs, hjb⟩ := Finset.not_disjoint_iff.mp hnd
  have hmem := hw j ⟨s, memFiber.mpr hjs⟩
  refine ⟨j, hjs, ?_⟩
  intro i hi
  apply memScope.mpr
  intro x hx
  have ha : ¬ Disjoint (code x) bad := Finset.not_disjoint_iff.mpr ⟨j, memFiber.mp hx, hjb⟩
  have hb : ¬ Disjoint (code (w j)) bad := Finset.not_disjoint_iff.mpr ⟨j, memFiber.mp hmem, hjb⟩
  exact ((hs x).mpr ha i hi).trans (((hs (w j)).mpr hb i hi).symm)

noncomputable def inScope (E : EdgeSet n) (S : Finset (Fin n)) : EdgeSet n := by
  classical
  exact E.filter (· ⊆ S)

lemma inScope_sub {E : EdgeSet n} (hE : ∀ e ∈ E, e.card = 2) (S : Finset (Fin n)) :
    inScope E S ⊆ S.powersetCard 2 := by
  classical
  intro e he
  obtain ⟨h, hsub⟩ := Finset.mem_filter.mp he
  exact Finset.mem_powersetCard.mpr ⟨hsub, hE e h⟩

lemma scaledBound {E : EdgeSet n} (hE : ∀ e ∈ E, e.card = 2) (S : Finset (Fin n))
    (w : Word n) (F : Finset (Word n)) (hF : F ⊆ cylinder S w) :
    8 * (F.card * (inScope E S).card) ≤ 3 * 2^n ∧
    (8 * (F.card * (inScope E S).card) = 3 * 2^n →
      Clique E S ∧ F = cylinder S w) := by
  classical
  let d := S.card
  let K := inScope E S
  let q := 2^(n-d)
  have hd : d ≤ n := by simpa [d] using S.card_le_univ
  have hq : 0 < q := Nat.pow_pos (by decide)
  have hpow : q * 2^d = 2^n := by
    dsimp [q]
    rw [← pow_add, Nat.sub_add_cancel hd]
  have hf : F.card ≤ q := by simpa [q, d, cylinder_card] using card_le_card hF
  have hk : K.card ≤ d.choose 2 := by
    simpa [K, d, Finset.card_powersetCard] using card_le_card (inScope_sub hE S)
  have hin : 8 * (F.card * K.card) ≤ 8 * (q * d.choose 2) := by
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hf hk)
  have hout : 8 * (q * d.choose 2) ≤ 3 * 2^n := by
    have hmul := Nat.mul_le_mul_left q (ratio d).1
    rw [← hpow]
    simpa only [Nat.mul_left_comm] using hmul
  refine ⟨hin.trans hout, ?_⟩
  intro hEq
  change 8 * (F.card * K.card) = 3 * 2^n at hEq
  have hEq' : 8 * (q * d.choose 2) = 3 * 2^n := by omega
  have hx : 0 < F.card * K.card := by
    have hn : 0 < 2^n := Nat.pow_pos (by decide)
    omega
  have hKpos : 0 < K.card := by
    by_contra! hle
    have hz : K.card = 0 := Nat.eq_zero_of_le_zero hle
    simp [hz] at hx
  have hfeq : F.card = q := by
    by_contra! hne
    have hlt := Nat.mul_lt_mul_of_pos_right (show F.card < q by omega) hKpos
    have hle := Nat.mul_le_mul_left q hk
    omega
  have hkeq : K.card = d.choose 2 := by
    by_contra! hne
    have hlt := Nat.mul_lt_mul_of_pos_left (show K.card < d.choose 2 by omega) hq
    rw [hfeq] at hEq
    omega
  have hratio : 8 * d.choose 2 = 3 * 2^d := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [← hpow] at hEq'
    simpa only [Nat.mul_left_comm] using hEq'
  have hK : K = S.powersetCard 2 :=
    Finset.eq_of_subset_of_card_le (inScope_sub hE S) (by simpa [K, d, Finset.card_powersetCard] using hkeq.ge)
  refine ⟨⟨(ratio d).2.mp hratio, ?_⟩,
    Finset.eq_of_subset_of_card_le hF (by simpa [q, d, cylinder_card] using hfeq.ge)⟩
  rw [← hK]
  exact Finset.filter_subset _ _

noncomputable def frequency (code : Word n → Finset (Fin m)) (scope : Fin m → Finset (Fin n))
    (p : Word n × Finset (Fin n)) : Finset (Fin m) := by
  classical
  exact univ.filter fun j => j ∈ code p.1 ∧ p.2 ⊆ scope j

lemma memFrequency {code : Word n → Finset (Fin m)} {scope : Fin m → Finset (Fin n)}
    {p : Word n × Finset (Fin n)} {j : Fin m} :
    j ∈ frequency code scope p ↔ j ∈ code p.1 ∧ p.2 ⊆ scope j := by
  classical
  simp [frequency]

lemma wordCard (n : ℕ) : Fintype.card (Word n) = 2^n := by
  simp [Word]

lemma frequencySum (E : EdgeSet n) (code : Word n → Finset (Fin m))
    (scope : Fin m → Finset (Fin n)) :
    ∑ p ∈ (univ : Finset (Word n)) ×ˢ E, (frequency code scope p).card =
      ∑ j : Fin m, (fiber code j).card * (inScope E (scope j)).card := by
  classical
  let P : Finset (Word n × Finset (Fin n)) := univ ×ˢ E
  let covers (p : Word n × Finset (Fin n)) (j : Fin m) : Prop := j ∈ code p.1 ∧ p.2 ⊆ scope j
  calc
    ∑ p ∈ P, (frequency code scope p).card = ∑ p ∈ P, ∑ j : Fin m, if covers p j then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      exact card_filter (covers p) univ
    _ = ∑ j : Fin m, ∑ p ∈ P, if covers p j then 1 else 0 := Finset.sum_comm
    _ = ∑ j : Fin m, (fiber code j).card * (inScope E (scope j)).card := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← card_filter]
      have equality : P.filter (fun p => covers p j) = fiber code j ×ˢ inScope E (scope j) := by
        ext p
        simp only [P, mem_filter, mem_product, mem_univ, true_and, covers, memFiber, inScope]
        exact ⟨fun ⟨he, hj, hs⟩ => ⟨hj, he, hs⟩, fun ⟨hj, he, hs⟩ => ⟨he, hj, hs⟩⟩
      rw [equality, card_product]

lemma sumEquality {α : Type*} {S : Finset α} {f g : α → ℕ}
    (h : ∀ a ∈ S, f a ≤ g a) (hs : (∑ a ∈ S, f a) = ∑ a ∈ S, g a)
    {a : α} (ha : a ∈ S) : f a = g a := by
  by_contra! hne
  exact (ne_of_lt (Finset.sum_lt_sum h ⟨a, ha, lt_of_le_of_ne (h a ha) hne⟩)) hs

lemma scopeOfBound {E : EdgeSet n} (hE : ∀ e ∈ E, e.card = 2)
    (code : Word n → Finset (Fin m)) (w : Fin m → Word n) (j : Fin m) :
    8 * ((fiber code j).card * (inScope E (scopeOf code w j)).card) ≤ 3 * 2^n ∧
    (8 * ((fiber code j).card * (inScope E (scopeOf code w j)).card) = 3 * 2^n →
      Clique E (scopeOf code w j) ∧ fiber code j = cylinder (scopeOf code w j) (w j)) := by
  apply scaledBound hE
  intro s hs
  exact memCylinder.mpr fun i hi => (memScope.mp hi) s hs

lemma structureWeight {E : EdgeSet n} (hE : ∀ e ∈ E, e.card = 2)
    (code : Word n → Finset (Fin m)) (scope : Fin m → Finset (Fin n)) (word : Fin m → Word n)
    (h : ∀ j, Clique E (scope j) ∧ ∀ s, j ∈ code s ↔ ∀ i ∈ scope j, s i = word j i)
    (j : Fin m) : 8 * ((fiber code j).card * (inScope E (scope j)).card) = 3 * 2^n := by
  classical
  rcases h j with ⟨⟨hsize, hclique⟩, hword⟩
  let S := scope j
  have hF : fiber code j = cylinder S (word j) := by
    ext s
    exact memFiber.trans ((hword s).trans memCylinder.symm)
  have hK : inScope E S = S.powersetCard 2 := by
    apply Subset.antisymm (inScope_sub hE S)
    intro e he
    exact mem_filter.mpr ⟨hclique he, (mem_powersetCard.mp he).1⟩
  rw [hF, hK, cylinder_card, card_powersetCard]
  have hcard : S.card ≤ n := by simpa using S.card_le_univ
  calc
    8 * (2^(n-S.card) * S.card.choose 2) = 2^(n-S.card) * (8 * S.card.choose 2) := by ac_rfl
    _ = 2^(n-S.card) * (3 * 2^S.card) := by rw [(ratio S.card).2.mpr hsize]
    _ = 3 * 2^n := by rw [Nat.mul_left_comm, ← pow_add, Nat.sub_add_cancel hcard]

lemma eqOfStructure {E : EdgeSet n} (hE : ∀ e ∈ E, e.card = 2)
    {code : Word n → Finset (Fin m)} (h : Structure E code) : 3*m = 8*E.card := by
  classical
  obtain ⟨scope, word, hw, hu⟩ := h
  have hcount (p : Word n × Finset (Fin n))
      (hp : p ∈ (univ : Finset (Word n)) ×ˢ E) : (frequency code scope p).card = 1 := by
    apply card_eq_one_iff_existsUnique.mpr
    simpa only [memFrequency] using hu p.1 p.2 (mem_product.mp hp).2
  let N := 2^n
  have htotal : (∑ j : Fin m, (fiber code j).card * (inScope E (scope j)).card) = N * E.card := by
    rw [← frequencySum E code scope]
    rw [Finset.sum_congr rfl hcount]
    simp [card_product, N]
  have hsum : (∑ j : Fin m, 8 * ((fiber code j).card * (inScope E (scope j)).card)) = m * (3 * N) := by
    rw [Finset.sum_congr rfl (fun j _ => structureWeight hE code scope word hw j)]
    simp [N]
  rw [← Finset.mul_sum, htotal] at hsum
  apply Nat.eq_of_mul_eq_mul_left (show 0 < N by exact Nat.pow_pos (by decide))
  calc
    N * (3*m) = m * (3*N) := by ac_rfl
    _ = 8 * (N*E.card) := hsum.symm
    _ = N * (8*E.card) := by ac_rfl

set_option maxHeartbeats 600000 in
lemma characterize {E : EdgeSet n} (hE : ∀ e ∈ E, e.card = 2)
    {code : Word n → Finset (Fin m)} (h : Reads E code) :
    8*E.card ≤ 3*m ∧ (3*m = 8*E.card ↔ Structure E code) := by
  classical
  let w (j : Fin m) : Word n := if h : (fiber code j).Nonempty then h.choose else fun _ => false
  have hw (j : Fin m) (h : (fiber code j).Nonempty) : w j ∈ fiber code j := by
    simpa [w, h] using h.choose_spec
  let scope := scopeOf code w
  let P : Finset (Word n × Finset (Fin n)) := univ ×ˢ E
  let N := 2^n
  let weights (j : Fin m) := (fiber code j).card * (inScope E (scope j)).card
  let count (p : Word n × Finset (Fin n)) := (frequency code scope p).card
  have hP : P.card = N * E.card := by simp [P, card_product, N]
  have hcount : ∀ p ∈ P, 1 ≤ count p := by
    intro p hp
    obtain ⟨j, hj, hs⟩ := coverage h w hw p.1 p.2 (mem_product.mp hp).2
    exact Nat.succ_le_of_lt (card_pos.mpr ⟨j, memFrequency.mpr ⟨hj, hs⟩⟩)
  have hsum : (∑ p ∈ P, count p) = ∑ j : Fin m, weights j := frequencySum E code scope
  have hl : (N * E.card) ≤ ∑ j : Fin m, weights j := by
    rw [← hP, ← hsum]
    simpa using (Finset.sum_le_sum hcount)
  have hweight (j : Fin m) : 8 * weights j ≤ 3 * N := (scopeOfBound hE code w j).1
  have hu : 8 * (∑ j : Fin m, weights j) ≤ m * (3 * N) := by
    rw [Finset.mul_sum]
    simpa using (Finset.sum_le_sum fun j (_ : j ∈ univ) => hweight j)
  have pN : 0 < N := by exact Nat.pow_pos (by decide)
  have hbound : 8*E.card ≤ 3*m := by
    apply Nat.le_of_mul_le_mul_left (c := N) _ pN
    calc
      N * (8 * E.card) = 8 * (N * E.card) := by ac_rfl
      _ ≤ 8 * (∑ j : Fin m, weights j) := Nat.mul_le_mul_left _ hl
      _ ≤ m * (3 * N) := hu
      _ = N * (3 * m) := by ac_rfl
  refine ⟨hbound, ?_, eqOfStructure hE⟩
  intro heq
  have hb : 8 * (N * E.card) = m * (3 * N) := by
    calc
      8 * (N * E.card) = N * (8 * E.card) := by ac_rfl
      _ = N * (3 * m) := by rw [heq]
      _ = m * (3 * N) := by ac_rfl
  have hm : 8 * (∑ j : Fin m, weights j) = m * (3 * N) :=
    le_antisymm hu (hb ▸ Nat.mul_le_mul_left _ hl)
  have hweightEq (j : Fin m) : 8 * weights j = 3 * N := by
    apply sumEquality (S := (univ : Finset (Fin m))) (fun i _ => hweight i) ?_ (mem_univ j)
    rw [← Finset.mul_sum, hm]
    simp
  have hcountEq (p : Word n × Finset (Fin n)) (hp : p ∈ P) : count p = 1 := by
    symm
    apply sumEquality hcount ?_ hp
    rw [hsum]
    have htotal : N * E.card = ∑ j : Fin m, weights j :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) (hb.trans hm.symm)
    simpa [hP] using htotal
  refine ⟨scope, w, ?_, ?_⟩
  · intro j
    obtain ⟨hc, hf⟩ := (scopeOfBound hE code w j).2 (hweightEq j)
    exact ⟨hc, fun s => memFiber.symm.trans (hf ▸ memCylinder)⟩
  · intro s e he
    have hp : (s,e) ∈ P := mem_product.mpr ⟨mem_univ _, he⟩
    simpa only [memFrequency] using (card_eq_one_iff_existsUnique.mp (hcountEq (s,e) hp))

lemma designOfStructure {E : EdgeSet n} {code : Word n → Finset (Fin m)}
    (h : Structure E code) : Design E := by
  classical
  obtain ⟨scope, word, hw, hu⟩ := h
  let s : Word n := fun _ => false
  refine ⟨(code s).image scope, ?_, ?_⟩
  · intro S hS
    obtain ⟨j, _, rfl⟩ := mem_image.mp hS
    exact (hw j).1
  · intro e he
    obtain ⟨j, h, hu⟩ := hu s e he
    refine ⟨scope j, ⟨mem_image.mpr ⟨j, h.1, rfl⟩, h.2⟩, ?_⟩
    rintro S ⟨hS, hsub⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hS
    exact congrArg scope (hu i ⟨hi, hsub⟩)

lemma readingsOfStructure {E : EdgeSet n} {code : Word n → Finset (Fin m)}
    (h : Structure E code) : Reads E code := by
  classical
  obtain ⟨scope, word, hw, hu⟩ := h
  intro e he a
  let bad := univ.filter fun j => e ⊆ scope j ∧ ∀ i ∈ e, word j i = a i
  refine ⟨bad, ?_⟩
  intro s
  constructor
  · intro ha
    obtain ⟨j, hj, _⟩ := hu s e he
    apply Finset.not_disjoint_iff.mpr
    refine ⟨j, hj.1, mem_filter.mpr ⟨mem_univ _, hj.2, ?_⟩⟩
    intro i hi
    exact (((hw j).2 s).mp hj.1 i (hj.2 hi)).symm.trans (ha i hi)
  · intro ha
    obtain ⟨j, hjs, hjb⟩ := Finset.not_disjoint_iff.mp ha
    have hbad := (mem_filter.mp hjb).2
    intro i hi
    exact (((hw j).2 s).mp hjs i (hbad.1 hi)).trans (hbad.2 i hi)

set_option maxHeartbeats 600000 in
lemma structureOfDesign {E : EdgeSet n} (h : Design E) :
    ∃ (m : ℕ) (code : Word n → Finset (Fin m)), Structure E code := by
  classical
  obtain ⟨D, hD, huniq⟩ := h
  let Labels := Σ U : D, U.val → Bool
  let m := Fintype.card Labels
  let number : Labels ≃ Fin m := Fintype.equivFin Labels
  let scope (j : Fin m) : Finset (Fin n) := (number.symm j).1.val
  let extend (z : Labels) (i : Fin n) : Bool :=
    if h : i ∈ z.1.val then z.2 ⟨i, h⟩ else false
  let word (j : Fin m) (i : Fin n) : Bool := extend (number.symm j) i
  let code (s : Word n) : Finset (Fin m) := univ.filter fun j => ∀ i ∈ scope j, s i = word j i
  have memCode (s : Word n) (j : Fin m) :
      j ∈ code s ↔ ∀ i ∈ scope j, s i = word j i := by simp [code]
  let tag (U : D) (s : Word n) : Fin m := number ⟨U, fun i => s i.val⟩
  have tagScope (U : D) (s : Word n) : scope (tag U s) = U.val := by simp [scope, tag]
  have tagWord (U : D) (s : Word n) (i : Fin n) (hi : i ∈ U.val) : word (tag U s) i = s i := by
    simp only [word, tag, Equiv.symm_apply_apply]
    simp [extend, hi]
  have tagCode (U : D) (s : Word n) : tag U s ∈ code s := by
    apply (memCode _ _).mpr
    intro i hi
    rw [tagScope] at hi
    exact (tagWord U s i hi).symm
  have onlyTag (U : D) (s : Word n) {j : Fin m} (hj : j ∈ code s)
      (hU : scope j = U.val) : j = tag U s := by
    apply number.symm.injective
    change number.symm j = number.symm (number ⟨U, fun i => s i.val⟩)
    rw [number.symm_apply_apply]
    cases hh : number.symm j with
    | mk U' f =>
      have heq : U' = U := Subtype.ext (by simpa [scope, hh] using hU)
      subst U'
      have hval : f = fun i : U.val => s i.val := by
        funext i
        have hi : i.val ∈ scope j := by simp [scope, hh]
        have hv := (memCode _ _).mp hj i.val hi
        change s i.val = extend (number.symm j) i.val at hv
        rw [hh] at hv
        have hm : i.val ∈ U.val := i.property
        simpa [extend, hm] using hv.symm
      rw [hval]
  refine ⟨m, code, scope, word, ?_, ?_⟩
  · intro j
    exact ⟨hD _ (number.symm j).1.property, fun s => memCode s j⟩
  · intro s e he
    obtain ⟨U, hU, hunique⟩ := huniq e he
    let Q : D := ⟨U, hU.1⟩
    refine ⟨tag Q s, ⟨tagCode Q s, ?_⟩, ?_⟩
    · rw [tagScope]
      exact hU.2
    · rintro j ⟨hjs, hscope⟩
      apply onlyTag Q s hjs
      exact hunique _ ⟨(number.symm j).1.property, hscope⟩

lemma result (E : EdgeSet n) (hE : ∀ e ∈ E, e.card = 2) :
    (∀ (m : ℕ) (code : Word n → Finset (Fin m)), Reads E code →
      8 * E.card ≤ 3 * m ∧ (3 * m = 8 * E.card ↔ Structure E code)) ∧
    ((∃ (m : ℕ) (code : Word n → Finset (Fin m)), Reads E code ∧ 3 * m = 8 * E.card) ↔ Design E) := by
  refine ⟨fun _ _ hc => characterize hE hc, ?_, ?_⟩
  · rintro ⟨m, code, hr, he⟩
    exact designOfStructure ((characterize hE hr).2.mp he)
  · intro hD
    obtain ⟨m, code, hs⟩ := structureOfDesign hD
    exact ⟨m, code, readingsOfStructure hs, eqOfStructure hE hs⟩

end PEqualNP.Outside.L_meta_60911

theorem PEqualNP.Outside.L_meta_60911 :
  ∀ v : Nat,
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let I := Fin v
    ∀ E : Finset (Finset I), (∀ e ∈ E, e.card = 2) →
    let clique := fun U : Finset I =>
      (U.card = 3 ∨ U.card = 4) ∧ U.powersetCard 2 ⊆ E
    let design := ∃ D : Finset (Finset I), (∀ U ∈ D, clique U) ∧
      ∀ e ∈ E, ∃! U : Finset I, U ∈ D ∧ e ⊆ U
    let reads := fun (m : Nat) (code : (I → Bool) → Finset (Fin m)) =>
      ∀ e ∈ E, ∀ a : I → Bool, ∃ bad : Finset (Fin m),
        ∀ s : I → Bool, (∀ i ∈ e, s i = a i) ↔ ¬ Disjoint (code s) bad
    (∀ (m : Nat) (code : (I → Bool) → Finset (Fin m)), reads m code →
      8*E.card ≤ 3*m ∧
      (3*m = 8*E.card ↔ ∃ (scope : Fin m → Finset I) (word : Fin m → I → Bool),
        (∀ j, clique (scope j) ∧ ∀ s : I → Bool,
          j ∈ code s ↔ ∀ i ∈ scope j, s i = word j i) ∧
        ∀ (s : I → Bool) (e : Finset I), e ∈ E →
          ∃! j : Fin m, j ∈ code s ∧ e ⊆ scope j)) ∧
    ((∃ (m : Nat) (code : (I → Bool) → Finset (Fin m)),
      reads m code ∧ 3*m = 8*E.card) ↔ design) := by
  intro v
  dsimp only
  intro E hE
  exact PEqualNP.Outside.L_meta_60911.result E hE
