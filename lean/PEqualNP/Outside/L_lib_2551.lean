import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2551

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

private def weightOf (w : I → I → ℤ) (π : Equiv.Perm I) : ℤ :=
  ∑ i, w i (π i)

private def weightTable (w : I → I → ℤ) (a : I → I → ℕ) : ℤ :=
  ∑ i, ∑ j, (a i j : ℤ) * w i j

private def delta (π : Equiv.Perm I) (i j : I) : ℕ := if π i = j then 1 else 0

private theorem deltaRow (π : Equiv.Perm I) (i : I) : ∑ j, delta π i j = 1 := by
  classical
  simp [delta]

private theorem deltaCol (π : Equiv.Perm I) (j : I) : ∑ i, delta π i j = 1 := by
  classical
  simp [delta, ← π.eq_symm_apply]

private theorem deltaWeight (π : Equiv.Perm I) (w : I → I → ℤ) :
    weightTable w (delta π) = weightOf w π := by
  classical
  simp [weightTable, weightOf, delta, apply_ite, ite_mul]

private theorem addWeight (w : I → I → ℤ) (a b : I → I → ℕ) :
    weightTable w (fun i j => a i j + b i j) = weightTable w a + weightTable w b := by
  simp [weightTable, add_mul, sum_add_distrib]

private theorem matchingOfRegular (a : I → I → ℕ) (k : ℕ) (hk : 0 < k)
    (row : ∀ i, ∑ j, a i j = k) (col : ∀ j, ∑ i, a i j = k) :
    ∃ π : Equiv.Perm I, ∀ i, 0 < a i (π i) := by
  classical
  let f (i : I) := univ.filter fun j => 0 < a i j
  have hrow (i : I) : ∑ j ∈ f i, a i j = k := by
    rw [← row i]
    apply sum_subset (filter_subset _ _)
    intro j _ hj
    simpa [f] using hj
  have hall (A : Finset I) : A.card ≤ (A.biUnion f).card := by
    apply Nat.le_of_mul_le_mul_right _ hk
    calc
      A.card * k = ∑ i ∈ A, ∑ j ∈ f i, a i j := by simp [hrow]
      _ ≤ ∑ i ∈ A, ∑ j ∈ A.biUnion f, a i j := by
        exact sum_le_sum fun i hi => sum_le_sum_of_subset (subset_biUnion_of_mem f hi)
      _ = ∑ j ∈ A.biUnion f, ∑ i ∈ A, a i j := sum_comm
      _ ≤ ∑ j ∈ A.biUnion f, ∑ i, a i j := by
        exact sum_le_sum fun j _ => sum_le_sum_of_subset (subset_univ A)
      _ = (A.biUnion f).card * k := by simp [col]
  obtain ⟨g, hginj, hg⟩ := (all_card_le_biUnion_card_iff_exists_injective f).1 hall
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), ?_⟩
  intro i
  simpa [f, Equiv.ofBijective_apply] using hg i

private def subtractPerm (a : I → I → ℕ) (π : Equiv.Perm I) (i j : I) : ℕ :=
  a i j - delta π i j

private theorem restorePerm (a : I → I → ℕ) (π : Equiv.Perm I) (ha : ∀ i, 0 < a i (π i))
    (i j : I) : subtractPerm a π i j + delta π i j = a i j := by
  apply Nat.sub_add_cancel
  by_cases h : π i = j
  · subst j
    simpa [delta] using Nat.succ_le_of_lt (ha i)
  · simp [delta, h]

private theorem subtractRegular (a : I → I → ℕ) (π : Equiv.Perm I) (k : ℕ)
    (h : ∀ i, 0 < a i (π i)) (row : ∀ i, ∑ j, a i j = k+1)
    (col : ∀ j, ∑ i, a i j = k+1) :
    (∀ i, ∑ j, subtractPerm a π i j = k) ∧ (∀ j, ∑ i, subtractPerm a π i j = k) := by
  constructor
  · intro i
    have e := sum_congr (s₁ := (univ : Finset I)) rfl (fun j _ => restorePerm a π h i j)
    rw [sum_add_distrib, deltaRow, row] at e
    omega
  · intro j
    have e := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => restorePerm a π h i j)
    rw [sum_add_distrib, deltaCol, col] at e
    omega

private theorem subtractWeight (a : I → I → ℕ) (π : Equiv.Perm I) (w : I → I → ℤ)
    (h : ∀ i, 0 < a i (π i)) :
    weightTable w (subtractPerm a π) + weightOf w π = weightTable w a := by
  rw [← deltaWeight, ← addWeight]
  simp only [restorePerm a π h]

private theorem regularCostLower (E : I → I → Prop) (w : I → I → ℤ) (lo : ℤ)
    (hlo : ∀ σ : Equiv.Perm I, (∀ i, E i (σ i)) → lo ≤ weightOf w σ)
    (k : ℕ) (a : I → I → ℕ) (row : ∀ i, ∑ j, a i j = k)
    (col : ∀ j, ∑ i, a i j = k) (allowed : ∀ i j, 0 < a i j → E i j) :
    (k : ℤ) * lo ≤ weightTable w a := by
  classical
  induction k generalizing a with
  | zero =>
    have hz (i j : I) : a i j = 0 := by
      have e := single_le_sum (s := (univ : Finset I)) (f := a i) (fun _ _ => Nat.zero_le _) (mem_univ j)
      rw [row] at e
      omega
    simp [weightTable, hz]
  | succ k ih =>
    obtain ⟨π, hπ⟩ := matchingOfRegular a (k+1) (by omega) row col
    obtain ⟨hr,hc⟩ := subtractRegular a π k hπ row col
    have hsub (i j : I) (h : 0 < subtractPerm a π i j) : E i j :=
      allowed i j (lt_of_lt_of_le h (Nat.sub_le _ _))
    have h1 := ih (subtractPerm a π) hr hc hsub
    have h2 := hlo π (fun i => allowed i _ (hπ i))
    have h3 := subtractWeight a π w hπ
    push_cast
    linarith

private def supportTable (P : Finset (Equiv.Perm I)) (i j : I) : ℕ :=
  ∑ π ∈ P, delta π i j

private theorem supportRow (P : Finset (Equiv.Perm I)) (i : I) :
    ∑ j, supportTable P i j = P.card := by
  classical
  simp only [supportTable]
  rw [sum_comm]
  simp [deltaRow]

private theorem supportCol (P : Finset (Equiv.Perm I)) (j : I) :
    ∑ i, supportTable P i j = P.card := by
  classical
  simp only [supportTable]
  rw [sum_comm]
  simp [deltaCol]

private theorem supportWeight (P : Finset (Equiv.Perm I)) (w : I → I → ℤ) :
    weightTable w (supportTable P) = ∑ π ∈ P, weightOf w π := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [weightTable, supportTable]
  | @insert π P hπ ih =>
    have e : supportTable (insert π P) = fun i j => delta π i j + supportTable P i j := by
      funext i j
      simp [supportTable, hπ]
    rw [e, addWeight, deltaWeight, ih, sum_insert hπ]

private theorem supportPos (P : Finset (Equiv.Perm I)) (i j : I) :
    0 < supportTable P i j ↔ ∃ π ∈ P, π i = j := by
  classical
  constructor
  · intro hp
    by_contra! hh
    have hz : supportTable P i j = 0 :=
      sum_eq_zero fun π hπ => by simp [delta, hh π hπ]
    omega
  · rintro ⟨π,hπ,rfl⟩
    have h := single_le_sum (s := P) (f := fun σ => delta σ i (π i)) (fun _ _ => Nat.zero_le _) hπ
    exact lt_of_lt_of_le (by simp [delta]) h

private theorem optimalMatchingGraph (E : I → I → Prop) (w : I → I → ℤ) (lo : ℤ)
    (lower : ∀ π : Equiv.Perm I, (∀ i, E i (π i)) → lo ≤ weightOf w π)
    (attained : ∃ π : Equiv.Perm I, (∀ i, E i (π i)) ∧ weightOf w π = lo) :
    ∃ H : I → I → Prop, ∀ π : Equiv.Perm I,
      (∀ i, H i (π i)) ↔ (∀ i, E i (π i)) ∧ weightOf w π = lo := by
  classical
  let P := univ.filter fun π : Equiv.Perm I => (∀ i, E i (π i)) ∧ weightOf w π = lo
  have memP (π : Equiv.Perm I) : π ∈ P ↔ (∀ i, E i (π i)) ∧ weightOf w π = lo := by simp [P]
  obtain ⟨π₀,hπ₀⟩ := attained
  have positive : 0 < P.card := card_pos.mpr ⟨π₀, (memP π₀).mpr hπ₀⟩
  have count : P.card - 1 + 1 = P.card := by omega
  have allowed i j (h : 0 < supportTable P i j) : E i j := by
    obtain ⟨σ,hσ,rfl⟩ := (supportPos P i j).mp h
    exact ((memP σ).mp hσ).1 i
  have wP : weightTable w (supportTable P) = (P.card : ℤ) * lo := by
    rw [supportWeight]
    calc
      ∑ π ∈ P, weightOf w π = ∑ _π ∈ P, lo :=
        sum_congr rfl fun π hπ => ((memP π).mp hπ).2
      _ = _ := by simp
  refine ⟨fun i j => 0 < supportTable P i j, ?_⟩
  intro π
  constructor
  · intro h
    have feasible i := allowed i (π i) (h i)
    refine ⟨feasible, le_antisymm ?_ (lower π feasible)⟩
    have hr i : ∑ j, supportTable P i j = P.card - 1 + 1 := by rw [count, supportRow]
    have hc j : ∑ i, supportTable P i j = P.card - 1 + 1 := by rw [count, supportCol]
    obtain ⟨br,bc⟩ := subtractRegular (supportTable P) π (P.card-1) h hr hc
    have low := regularCostLower E w lo lower (P.card-1) _ br bc (fun i j hj =>
      allowed i j (lt_of_lt_of_le hj (Nat.sub_le _ _)))
    have relation := subtractWeight (supportTable P) π w h
    have castSub : ((P.card - 1 : ℕ) : ℤ) = P.card - 1 :=
      Nat.cast_sub (Nat.succ_le_of_lt positive)
    rw [castSub] at low
    rw [wP] at relation
    linarith
  · intro ok i
    exact (supportPos P i (π i)).mpr ⟨π,(memP π).mpr ok,rfl⟩

private def padded {B : Type*} (H : I → I → Prop) : I ⊕ B → I ⊕ B → Prop
  | .inl i, .inl j => H i j
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr b, .inr c => b = c

private noncomputable def padMark {B : Type*} (H : I → I → Prop) (mark : B → I × I)
    (b : B) : (I ⊕ B) × (I ⊕ B) := by
  classical
  exact (.inl (mark b).1, if H (mark b).1 (mark b).2 then .inl (mark b).2 else .inr b)

private theorem padMarkAllowed {B : Type*} (H : I → I → Prop) (mark : B → I × I) (b : B) :
    padded H (padMark H mark b).1 (padMark H mark b).2 := by
  classical
  by_cases h : H (mark b).1 (mark b).2 <;> simp [padMark, padded, h]

private theorem padMarkInj {B : Type*} (H : I → I → Prop) (mark : B → I × I)
    (hin : Function.Injective mark) : Function.Injective (padMark H mark) := by
  classical
  intro b c eq
  by_cases hb : H (mark b).1 (mark b).2 <;> by_cases hc : H (mark c).1 (mark c).2 <;>
    simp [padMark, hb, hc] at eq
  · exact hin (Prod.ext eq.1 eq.2)
  · exact eq.2

private theorem restrictPadded {B : Type*} (H : I → I → Prop)
    (π : Equiv.Perm (I ⊕ B)) (h : ∀ x, padded H x (π x)) :
    ∃ σ : Equiv.Perm I, (∀ i, π (.inl i) = .inl (σ i)) ∧ ∀ i, H i (σ i) := by
  classical
  have fix (b : B) : π (.inr b) = .inr b := by
    have hb := h (.inr b)
    cases e : π (.inr b) with
    | inl j => simp [e, padded] at hb
    | inr c => simpa [e, padded, eq_comm] using hb
  have left (i : I) : ∃ j : I, π (.inl i) = .inl j := by
    cases e : π (.inl i) with
    | inl j => exact ⟨j,rfl⟩
    | inr b =>
      have bad := π.injective (e.trans (fix b).symm)
      contradiction
  choose f hf using left
  have inj : Function.Injective f := by
    intro i j hij
    exact Sum.inl.inj (π.injective ((hf i).trans ((congrArg Sum.inl hij).trans (hf j).symm)))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), hf, ?_⟩
  intro i
  simpa [hf i, padded] using h (.inl i)

private theorem padMarkUsed {B : Type*} (H : I → I → Prop) (mark : B → I × I)
    (π : Equiv.Perm (I ⊕ B)) (σ : Equiv.Perm I)
    (hπ : ∀ i, π (.inl i) = .inl (σ i)) (hσ : ∀ i, H i (σ i)) (b : B) :
    π (padMark H mark b).1 = (padMark H mark b).2 ↔ σ (mark b).1 = (mark b).2 := by
  classical
  by_cases h : H (mark b).1 (mark b).2
  · simp [padMark, h, hπ]
  · have hn : σ (mark b).1 ≠ (mark b).2 := fun he => h (he ▸ hσ (mark b).1)
    simp [padMark, h, hπ, hn]

private theorem extendPadded {B : Type*} (H : I → I → Prop) (σ : Equiv.Perm I)
    (hs : ∀ i, H i (σ i)) :
    ∃ π : Equiv.Perm (I ⊕ B), (∀ x, padded H x (π x)) ∧ ∀ i, π (.inl i) = .inl (σ i) := by
  refine ⟨Equiv.sumCongr σ (Equiv.refl B), ?_, fun _ => rfl⟩
  intro x
  cases x with
  | inl i => exact hs i
  | inr b => rfl

private def uses (π : Equiv.Perm I) (edge : I × I) : Prop := π edge.1 = edge.2

private def describes {V : Type*} [DecidableEq V]
    (H : I → I → Prop) (mark : V × Bool → I × I) (P : Finset V → Prop) : Prop :=
  Function.Injective mark ∧ (∀ b, H (mark b).1 (mark b).2) ∧
  (∀ π : Equiv.Perm I, (∀ i, H i (π i)) → ∀ v : V,
    uses π (mark (v,true)) ↔ ¬uses π (mark (v,false))) ∧
  ∀ S, P S ↔ ∃ π : Equiv.Perm I, (∀ i, H i (π i)) ∧ ∀ v, v ∈ S ↔ uses π (mark (v,true))

private theorem realizeOptimal {V : Type*} [DecidableEq V]
    (E : I → I → Prop) (w : I → I → ℤ) (lo : ℤ) (mark : V × Bool → I × I)
    (P : Finset V → Prop) (hin : Function.Injective mark)
    (lower : ∀ π : Equiv.Perm I, (∀ i, E i (π i)) → lo ≤ weightOf w π)
    (attained : ∃ π : Equiv.Perm I, (∀ i, E i (π i)) ∧ weightOf w π = lo)
    (comp : ∀ π : Equiv.Perm I, (∀ i, E i (π i)) → ∀ v : V,
      uses π (mark (v,true)) ↔ ¬uses π (mark (v,false)))
    (rep : ∀ S, P S ↔ ∃ π : Equiv.Perm I,
      (∀ i, E i (π i)) ∧ weightOf w π = lo ∧ ∀ v, v ∈ S ↔ uses π (mark (v,true))) :
    ∃ H' : (I ⊕ (V × Bool)) → (I ⊕ (V × Bool)) → Prop,
      ∃ mark', describes H' mark' P := by
  obtain ⟨H,hH⟩ := optimalMatchingGraph E w lo lower attained
  refine ⟨padded H, padMark H mark, padMarkInj H mark hin, padMarkAllowed H mark, ?_, ?_⟩
  · intro π hπ v
    obtain ⟨σ,hs,ha⟩ := restrictPadded H π hπ
    have he (b : V × Bool) : uses π (padMark H mark b) ↔ uses σ (mark b) :=
      padMarkUsed H mark π σ hs ha b
    rw [he, he]
    exact comp σ ((hH σ).mp ha).1 v
  · intro S
    constructor
    · intro hp
      obtain ⟨σ,hE,hw,hbits⟩ := (rep S).mp hp
      have ha := (hH σ).mpr ⟨hE,hw⟩
      obtain ⟨π,hπ,hs⟩ := extendPadded (B := V × Bool) H σ ha
      exact ⟨π,hπ, fun v => (hbits v).trans (padMarkUsed H mark π σ hs ha (v,true)).symm⟩
    · rintro ⟨π,hπ,hbits⟩
      obtain ⟨σ,hs,ha⟩ := restrictPadded H π hπ
      obtain ⟨hE,hw⟩ := (hH σ).mp ha
      exact (rep S).mpr ⟨σ,hE,hw,fun v => (hbits v).trans (padMarkUsed H mark π σ hs ha (v,true))⟩

private def increment (g : ℕ → ℤ) (j : ℕ) : ℤ := g (j+1) - g j

private theorem incrementMono (g : ℕ → ℤ) (N : ℕ)
    (conv : ∀ j, j+2 ≤ N → increment g j ≤ increment g (j+1))
    {a b : ℕ} (hab : a ≤ b) (hb : b < N) : increment g a ≤ increment g b := by
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (conv b (by omega))

private theorem slotsLower (g : ℕ → ℤ) (N : ℕ)
    (conv : ∀ j, j+2 ≤ N → increment g j ≤ increment g (j+1))
    (U : Finset ℕ) (hu : ∀ j ∈ U, j < N) :
    g U.card - g 0 ≤ ∑ j ∈ U, increment g j := by
  induction U using Finset.induction_on_max with
  | empty => simp
  | insert a U hmax ih =>
    have ha : a ∉ U := fun e => (Nat.lt_irrefl a) (hmax a e)
    have hcard : U.card ≤ a := calc
      U.card ≤ (range a).card := card_le_card (fun j hj => mem_range.mpr (hmax j hj))
      _ = a := card_range _
    have hinc := incrementMono g N conv hcard (hu a (mem_insert_self a U))
    have hprev := ih (fun j hj => hu j (mem_insert_of_mem hj))
    rw [card_insert_of_notMem ha, sum_insert ha]
    unfold increment at hinc hprev ⊢
    linarith

private theorem slotsFirst (g : ℕ → ℤ) (k : ℕ) :
    ∑ j ∈ range k, increment g j = g k - g 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; unfold increment; omega

private theorem sameFibersGivePerm {J : Type*} [DecidableEq J] (f g : I → J)
    (h : ∀ z, (univ.filter (fun i => f i = z)).card = (univ.filter (fun i => g i = z)).card) :
    ∃ π : Equiv.Perm I, ∀ i, g (π i) = f i := by
  classical
  let e (z : J) : {i // f i = z} ≃ {i // g i = z} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using h z)
  let π := (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨π, fun i => (e (f i) ⟨i,rfl⟩).property⟩

private theorem permGivesSameFibers {J : Type*} [DecidableEq J] (f g : I → J)
    (π : Equiv.Perm I) (h : ∀ i, g (π i) = f i) (z : J) :
    (univ.filter (fun i => f i = z)).card = (univ.filter (fun i => g i = z)).card := by
  classical
  apply card_bij (fun i _ => π i)
  · intro i hi
    simpa [h] using hi
  · intro i _ j _ he
    exact π.injective he
  · intro j hj
    refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    have he := h (π.symm j)
    simpa [← he] using hj

private def slotKey {J : Type*} (U : Finset I) (d : I → J) (i : I) : J ⊕ I :=
  if i ∈ U then .inl (d i) else .inr i

private theorem slotKeyLeft {J : Type*} [DecidableEq J] (U : Finset I) (d : I → J) (z : J) :
    univ.filter (fun i => slotKey U d i = Sum.inl z) = U.filter (fun i => d i = z) := by
  classical
  ext i
  simp only [mem_filter, mem_univ, true_and]
  by_cases hi : i ∈ U <;> simp [slotKey,hi]

private def balanced {J : Type*} [DecidableEq J] (s d : I → J) (U : Finset I) : Prop :=
  ∀ z, (U.filter (fun i => d i = z)).card = (U.filter (fun i => s i = z)).card

private def connectedSlots {J : Type*} (s d : I → J) (mandatory : I → Prop) (i j : I) : Prop :=
  (i = j ∧ ¬mandatory i) ∨ d i = s j

private theorem packSlots {J : Type*} [DecidableEq J] (s d : I → J) (mandatory : I → Prop)
    (nonloop : ∀ i, d i ≠ s i) (U : Finset I) (bal : balanced s d U)
    (hm : ∀ i, mandatory i → i ∈ U) :
    ∃ π : Equiv.Perm I, (∀ i, connectedSlots s d mandatory i (π i)) ∧
      ∀ i, π i ≠ i ↔ i ∈ U := by
  classical
  have eq (z : J ⊕ I) :
      (univ.filter (fun i => slotKey U d i = z)).card =
      (univ.filter (fun i => slotKey U s i = z)).card := by
    cases z with
    | inl a => simpa only [slotKeyLeft] using bal a
    | inr a =>
      apply congrArg card
      ext i
      simp only [mem_filter, mem_univ, true_and]
      by_cases hi : i ∈ U <;> simp [slotKey,hi]
  obtain ⟨π,hπ⟩ := sameFibersGivePerm (slotKey U d) (slotKey U s) eq
  have inactive (i : I) (hi : i ∉ U) : π i = i := by
    have e := hπ i
    by_cases hj : π i ∈ U
    · simp [slotKey,hi,hj] at e
    · simpa [slotKey,hi,hj] using e
  have active (i : I) (hi : i ∈ U) : d i = s (π i) := by
    have e := hπ i
    by_cases hj : π i ∈ U <;> simp [slotKey,hi,hj] at e
    exact e.symm
  refine ⟨π,fun i => ?_,fun i => ?_⟩
  · by_cases hi : i ∈ U
    · exact Or.inr (active i hi)
    · exact Or.inl ⟨(inactive i hi).symm,fun h => hi (hm i h)⟩
  · by_cases hi : i ∈ U
    · have hn : π i ≠ i := fun e => nonloop i ((active i hi).trans (congrArg s e))
      simp [hi,hn]
    · simp [hi,inactive i hi]

private def moved (π : Equiv.Perm I) : Finset I := univ.filter fun i => π i ≠ i

private theorem unpackSlots {J : Type*} [DecidableEq J] (s d : I → J) (mandatory : I → Prop)
    (nonloop : ∀ i, d i ≠ s i) (π : Equiv.Perm I)
    (hπ : ∀ i, connectedSlots s d mandatory i (π i)) :
    balanced s d (moved π) ∧ ∀ i, mandatory i → i ∈ moved π := by
  classical
  have key (i : I) : slotKey (moved π) s (π i) = slotKey (moved π) d i := by
    by_cases hi : π i = i
    · simp [slotKey,moved,hi]
    · have hj : π (π i) ≠ π i := fun h => hi (π.injective h)
      have e : d i = s (π i) := (hπ i).resolve_left (fun h => hi h.1.symm)
      simp [slotKey,moved,hi,hj,e]
  refine ⟨fun z => ?_,fun i hm => ?_⟩
  · simpa only [slotKeyLeft] using permGivesSameFibers _ _ π key (Sum.inl z)
  · have hn : π i ≠ i := by
      intro e
      rcases hπ i with h | h
      · exact h.2 hm
      · exact nonloop i (h.trans (congrArg s e))
    simp [moved,hn]


private def signature (C : Finset (Finset I)) (t : ℕ) (i : I) : Finset (Finset I) :=
  C.filter fun A => t < A.card ∧ i ∈ A

private theorem signatureNext (C : Finset (Finset I)) (t : ℕ) (i : I) :
    signature C (t+1) i = (signature C t i).filter (fun A => t+1 < A.card) := by
  ext A
  simp only [signature, mem_filter]
  constructor
  · rintro ⟨ha,hs,hi⟩
    exact ⟨⟨ha,by omega,hi⟩,hs⟩
  · rintro ⟨⟨ha,_,hi⟩,hs⟩
    exact ⟨ha,hs,hi⟩

private def fiber {Q : Type*} [DecidableEq Q] (f : I → Q) (c : Q) : Finset I :=
  univ.filter fun i => f i = c

private theorem signatureFiber (C : Finset (Finset I))
    (lam : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    {A : Finset I} (ha : A ∈ C) {t : ℕ} (ht : A.card = t+1) {i : I} (hi : i ∈ A) :
    fiber (signature C t) (signature C t i) = A := by
  classical
  ext j
  simp only [fiber, mem_filter, mem_univ, true_and]
  constructor
  · intro e
    have h : A ∈ signature C t j := e ▸ (show A ∈ signature C t i by simp [signature, ha, ht, hi])
    exact (mem_filter.mp h).2.2
  · intro hj
    ext B
    simp only [signature, mem_filter]
    by_cases hb : B ∈ C <;> by_cases hsize : t < B.card <;> simp [hb,hsize]
    rcases lam A ha B hb with sub | sub | dis
    · simp [sub hi, sub hj]
    · have eq : B = A := eq_of_subset_of_card_le sub (by omega)
      simp [eq,hi,hj]
    · have h₁ : i ∉ B := fun h => Finset.disjoint_left.mp dis hi h
      have h₂ : j ∉ B := fun h => Finset.disjoint_left.mp dis hj h
      simp [h₁,h₂]

private noncomputable def rankEquiv (A : Finset I) : (↑A : Type _) ≃ Fin A.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe A)

private noncomputable def rankIn (A : Finset I) (i : I) : ℕ :=
  if hi : i ∈ A then (rankEquiv A ⟨i,hi⟩).val else 0

private theorem rankBound {A : Finset I} {i : I} (h : i ∈ A) : rankIn A i < A.card := by
  simpa [rankIn,h] using (rankEquiv A ⟨i,h⟩).isLt

private theorem rankInj (A : Finset I) : Set.InjOn (rankIn A) A := by
  intro i hi j hj e
  simp only [rankIn, show i ∈ A from hi, show j ∈ A from hj, dite_true] at e
  exact congrArg Subtype.val ((rankEquiv A).injective (Fin.ext e))

private theorem rankRange (A : Finset I) {k : ℕ} (hk : k ≤ A.card) :
    (A.filter (fun i => rankIn A i < k)).image (rankIn A) = range k := by
  ext j
  simp only [mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨i,⟨_,hi⟩,rfl⟩
    exact hi
  · intro hj
    let q : Fin A.card := ⟨j,lt_of_lt_of_le hj hk⟩
    let x := (rankEquiv A).symm q
    have hx : rankIn A x.val = j := by
      simp [rankIn, x.property, x, q]
    exact ⟨x.val,⟨x.property,hx ▸ hj⟩,hx⟩

private noncomputable def sortedAt {Q : Type*} [DecidableEq Q] (f : I → Q) (S : Finset I) :
    Finset I := univ.filter fun i => rankIn (fiber f (f i)) i < (S ∩ fiber f (f i)).card

private theorem sortedFiber {Q : Type*} [DecidableEq Q] (f : I → Q) (S : Finset I) (c : Q) :
    sortedAt f S ∩ fiber f c =
      (fiber f c).filter (fun i => rankIn (fiber f c) i < (S ∩ fiber f c).card) := by
  ext i
  simp only [sortedAt, mem_inter, mem_filter, mem_univ, true_and]
  have he : i ∈ fiber f c ↔ f i = c := by simp [fiber]
  by_cases hi : f i = c <;> simp [he,hi]

private theorem sortedCard {Q : Type*} [DecidableEq Q] (f : I → Q) (S : Finset I) (c : Q) :
    (sortedAt f S ∩ fiber f c).card = (S ∩ fiber f c).card := by
  rw [sortedFiber]
  let A := fiber f c
  let k := (S ∩ A).card
  have hk : k ≤ A.card := card_le_card inter_subset_right
  have inj : Set.InjOn (rankIn A) (A.filter fun i => rankIn A i < k) :=
    (rankInj A).mono (fun _ h => (mem_filter.mp h).1)
  change (A.filter _).card = k
  rw [← card_image_of_injOn inj, rankRange A hk, card_range]

private theorem sumByFiber {Q : Type*} [Fintype Q] [DecidableEq Q] (f : I → Q) (S : Finset I)
    (v : Q → ℤ) : (∑ i ∈ S, v (f i)) = ∑ c, ((S ∩ fiber f c).card : ℤ) * v c := by
  classical
  calc
    _ = ∑ i ∈ S, ∑ c : Q, if f i = c then v c else 0 := by simp
    _ = ∑ c, ∑ i ∈ S, if f i = c then v c else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro c _
      have he : S.filter (fun i => f i = c) = S ∩ fiber f c := by ext; simp [fiber]
      rw [← sum_filter, he, sum_const, nsmul_eq_mul]

private theorem sortedTest {Q : Type*} [Fintype Q] [DecidableEq Q] (f : I → Q) (S : Finset I)
    (v : Q → ℤ) : (∑ i ∈ sortedAt f S, v (f i)) = ∑ i ∈ S, v (f i) := by
  rw [sumByFiber f, sumByFiber f S]
  simp only [sortedCard]


private def stagePrice (C : Finset (Finset I)) (g : Finset I → ℕ → ℤ) (t : ℕ) (S : Finset I) : ℤ :=
  ∑ A ∈ C, if A.card = t+1 then g A (S ∩ A).card - g A 0 else 0

private noncomputable def priceAt (C : Finset (Finset I)) (g : Finset I → ℕ → ℤ) (t : ℕ) (i : I) : ℤ :=
  ∑ A ∈ C, if A.card = t+1 ∧ i ∈ A then increment (g A) (rankIn A i) else 0

private theorem priceSplit (C : Finset (Finset I)) (g : Finset I → ℕ → ℤ) (t : ℕ) (U : Finset I) :
    (∑ i ∈ U, priceAt C g t i) =
      ∑ A ∈ C, if A.card = t+1 then ∑ i ∈ U ∩ A, increment (g A) (rankIn A i) else 0 := by
  classical
  unfold priceAt
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  by_cases h : A.card = t+1
  · simp only [h, true_and, if_true]
    rw [← sum_filter]
    congr 1
  · simp [h]

private theorem subsetPrice (A U : Finset I) (g : ℕ → ℤ)
    (conv : ∀ j, j+2 ≤ A.card → increment g j ≤ increment g (j+1)) :
    g (U ∩ A).card - g 0 ≤ ∑ i ∈ U ∩ A, increment g (rankIn A i) := by
  let B := U ∩ A
  have inj : Set.InjOn (rankIn A) B := (rankInj A).mono (fun _ h => (mem_inter.mp h).2)
  have lower := slotsLower g A.card conv (B.image (rankIn A)) (by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact rankBound (mem_inter.mp hi).2)
  rwa [card_image_of_injOn inj, sum_image (fun i hi j hj e => inj hi hj e)] at lower

private theorem sortedPrice (C : Finset (Finset I))
    (lam : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    {A : Finset I} (ha : A ∈ C) {t : ℕ} (ht : A.card = t+1) (S : Finset I) (g : ℕ → ℤ) :
    (∑ i ∈ sortedAt (signature C t) S ∩ A, increment g (rankIn A i)) =
      g (S ∩ A).card - g 0 := by
  obtain ⟨a,hai⟩ := card_pos.mp (show 0 < A.card by omega)
  have hf := signatureFiber C lam ha ht hai
  have eq := sortedFiber (signature C t) S (signature C t a)
  rw [hf] at eq
  rw [eq, ← slotsFirst g]
  let k := (S ∩ A).card
  have hk : k ≤ A.card := card_le_card inter_subset_right
  have inj : Set.InjOn (rankIn A) (A.filter fun i => rankIn A i < k) :=
    (rankInj A).mono (fun _ hi => (mem_filter.mp hi).1)
  rw [← rankRange A hk, sum_image (fun i hi j hj e => inj hi hj e)]

private theorem stageLower (C : Finset (Finset I)) (g : Finset I → ℕ → ℤ) (t : ℕ) (S U : Finset I)
    (conv : ∀ A ∈ C, ∀ j, j+2 ≤ A.card → increment (g A) j ≤ increment (g A) (j+1))
    (counts : ∀ A ∈ C, A.card = t+1 → (S ∩ A).card = (U ∩ A).card) :
    stagePrice C g t S ≤ ∑ i ∈ U, priceAt C g t i := by
  rw [stagePrice,priceSplit]
  apply sum_le_sum
  intro A ha
  by_cases ht : A.card = t+1
  · simpa [ht,counts A ha ht] using subsetPrice A U (g A) (conv A ha)
  · simp [ht]

private theorem stageExact (C : Finset (Finset I)) (g : Finset I → ℕ → ℤ) (t : ℕ) (S : Finset I)
    (lam : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) :
    (∑ i ∈ sortedAt (signature C t) S, priceAt C g t i) = stagePrice C g t S := by
  rw [priceSplit, stagePrice]
  apply sum_congr rfl
  intro A ha
  by_cases ht : A.card = t+1
  · simp [ht, sortedPrice C lam ha ht S (g A)]
  · simp [ht]

private theorem allStages (n : ℕ) (C : Finset (Finset (Fin n))) (g : Finset (Fin n) → ℕ → ℤ)
    (S : Finset (Fin n)) : (∑ t : Fin n, stagePrice C g t.val S) =
      (∑ A ∈ C, g A (S ∩ A).card) - ∑ A ∈ C, g A 0 := by
  classical
  unfold stagePrice
  rw [sum_comm,← sum_sub_distrib]
  apply sum_congr rfl
  intro A _
  by_cases h : A.card = 0
  · have ha := Finset.card_eq_zero.mp h
    simp [ha]
  · have hb : A.card ≤ n := by simpa using A.card_le_univ
    let q : Fin n := ⟨A.card-1,by omega⟩
    have hq : A.card = q.val+1 := by dsimp [q]; omega
    rw [sum_eq_single q, if_pos hq]
    · intro b _ hn
      exact if_neg (fun e => hn (Fin.ext (by omega)))
    · simp


private theorem netBalance {Q : Type*} [DecidableEq Q] (s d : I → Q) (U : Finset I) :
    balanced s d U ↔ ∀ φ : Q → ℤ, (∑ i ∈ U, (φ (d i) - φ (s i))) = 0 := by
  classical
  constructor
  · intro h φ
    unfold balanced at h
    let W := U.image d ∪ U.image s
    have split (f : I → Q) (hf : ∀ i ∈ U, f i ∈ W) :
        (∑ i ∈ U, φ (f i)) = ∑ z ∈ W, ((U.filter (fun i => f i = z)).card : ℤ) * φ z := by
      calc
        _ = ∑ i ∈ U, ∑ z ∈ W, if f i = z then φ z else 0 := by
          apply sum_congr rfl
          intro i hi
          simp [hf i hi]
        _ = ∑ z ∈ W, ∑ i ∈ U, if f i = z then φ z else 0 := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro z _
          rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [sum_sub_distrib, split d (fun i hi => mem_union_left _ (mem_image_of_mem _ hi)),
      split s (fun i hi => mem_union_right _ (mem_image_of_mem _ hi))]
    simp only [h,sub_self]
  · intro h z
    have he := h (fun x => if x = z then 1 else 0)
    rw [sum_sub_distrib, ← sum_filter, ← sum_filter] at he
    simp only [sum_const, nsmul_eq_mul, mul_one] at he
    omega

private abbrev Key (n : ℕ) := Finset (Finset (Fin n))
private abbrev Port (n : ℕ) := ℕ × Key n
private abbrev HalfNode (n : ℕ) := Port n ⊕ Fin n
private abbrev Hub (n : ℕ) := (Port n ⊕ Port n) ⊕ Fin n
private abbrev Arm (n : ℕ) := (Fin n × Fin n) ⊕ Fin n
private abbrev Ticket (n k : ℕ) := Arm n ⊕ (Arm n ⊕ Fin k)

private def level {n : ℕ} (C : Key n) (t : ℕ) (i : Fin n) : HalfNode n :=
  .inl (t,signature C t i)

private def aSource {n : ℕ} (C : Key n) : Arm n → HalfNode n
  | .inl (t,i) => level C t.val i
  | .inr i => .inr i

private def aDest {n : ℕ} (C : Key n) : Arm n → HalfNode n
  | .inl (t,i) => level C (t.val+1) i
  | .inr i => level C 0 i

private def leftHub {n : ℕ} : HalfNode n → Hub n
  | .inl p => .inl (.inl p)
  | .inr i => .inr i

private def rightHub {n : ℕ} : HalfNode n → Hub n
  | .inl p => .inl (.inr p)
  | .inr i => .inr i

private def origin {n k : ℕ} (L R : Key n) : Ticket n k → Hub n
  | .inl a => leftHub (aDest L a)
  | .inr (.inl a) => rightHub (aSource R a)
  | .inr (.inr _) => .inl (.inr (n,∅))

private def target {n k : ℕ} (L R : Key n) : Ticket n k → Hub n
  | .inl a => leftHub (aSource L a)
  | .inr (.inl a) => rightHub (aDest R a)
  | .inr (.inr _) => .inl (.inl (n,∅))

private def forced {n k : ℕ} : Ticket n k → Prop
  | .inr (.inr _) => True
  | _ => False

private theorem distinctEnds {n k : ℕ} (L R : Key n) (x : Ticket n k) :
    target L R x ≠ origin L R x := by
  rcases x with (⟨t,i⟩ | i) | ((⟨t,i⟩ | i) | b) <;>
    simp [target,origin,aSource,aDest,level,leftHub,rightHub]

private abbrev Activity (n k : ℕ) :=
  (Fin n → Finset (Fin n)) × Finset (Fin n) × (Fin n → Finset (Fin n)) × Finset (Fin n) × Finset (Fin k)

private abbrev Activity.lrow {n k : ℕ} (a : Activity n k) := a.1
private abbrev Activity.lbits {n k : ℕ} (a : Activity n k) := a.2.1
private abbrev Activity.rrow {n k : ℕ} (a : Activity n k) := a.2.2.1
private abbrev Activity.rbits {n k : ℕ} (a : Activity n k) := a.2.2.2.1
private abbrev Activity.bridge {n k : ℕ} (a : Activity n k) := a.2.2.2.2

private def Activity.selects {n k : ℕ} (a : Activity n k) : Ticket n k → Prop
  | .inl (.inl (t,i)) => i ∈ a.lrow t
  | .inl (.inr i) => i ∈ a.lbits
  | .inr (.inl (.inl (t,i))) => i ∈ a.rrow t
  | .inr (.inl (.inr i)) => i ∈ a.rbits
  | .inr (.inr b) => b ∈ a.bridge

private noncomputable def Activity.taken {n k : ℕ} (a : Activity n k) : Finset (Ticket n k) := by
  classical
  exact univ.filter a.selects

private theorem memTaken {n k : ℕ} (a : Activity n k) (x : Ticket n k) :
    x ∈ a.taken ↔ a.selects x := by classical simp [Activity.taken]

private def activityOf {n k : ℕ} (U : Finset (Ticket n k)) : Activity n k :=
  ⟨fun t => univ.filter (fun i => .inl (.inl (t,i)) ∈ U),
    univ.filter (fun i => .inl (.inr i) ∈ U),
    fun t => univ.filter (fun i => .inr (.inl (.inl (t,i))) ∈ U),
    univ.filter (fun i => .inr (.inl (.inr i)) ∈ U),
    univ.filter (fun b => .inr (.inr b) ∈ U)⟩

private theorem activityRebuild {n k : ℕ} (U : Finset (Ticket n k)) : (activityOf U).taken = U := by
  ext x
  rw [memTaken]
  rcases x with (⟨t,i⟩ | i) | ((⟨t,i⟩ | i) | b) <;> simp [Activity.selects,activityOf,
    Activity.lrow,Activity.lbits,Activity.rrow,Activity.rbits,Activity.bridge]

private theorem sumTaken {n k : ℕ} (a : Activity n k) (v : Ticket n k → ℤ) :
    (∑ x ∈ a.taken, v x) =
      ((∑ t, ∑ i ∈ a.lrow t, v (.inl (.inl (t,i)))) + ∑ i ∈ a.lbits, v (.inl (.inr i))) +
      (((∑ t, ∑ i ∈ a.rrow t, v (.inr (.inl (.inl (t,i))))) +
        ∑ i ∈ a.rbits, v (.inr (.inl (.inr i)))) + ∑ b ∈ a.bridge, v (.inr (.inr b))) := by
  classical
  unfold Activity.taken
  rw [sum_filter]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [← sum_filter]
  have ll (t : Fin n) : univ.filter (fun i => a.selects (.inl (.inl (t,i)))) = a.lrow t := by
    ext; rw [mem_filter]; simp [Activity.selects]
  have lb : univ.filter (fun i => a.selects (.inl (.inr i))) = a.lbits := by ext; rw [mem_filter]; simp [Activity.selects]
  have rr (t : Fin n) : univ.filter (fun i => a.selects (.inr (.inl (.inl (t,i))))) = a.rrow t := by
    ext; rw [mem_filter]; simp [Activity.selects]
  have rb : univ.filter (fun i => a.selects (.inr (.inl (.inr i)))) = a.rbits := by ext; rw [mem_filter]; simp [Activity.selects]
  have br : univ.filter (fun b => a.selects (.inr (.inr b))) = a.bridge := by ext; rw [mem_filter]; simp [Activity.selects]
  simp only [ll,lb,rr,rb,br]

private def armFlux {n : ℕ} (C : Key n) (rows : Fin n → Finset (Fin n)) (bits : Finset (Fin n))
    (φ : HalfNode n → ℤ) : ℤ :=
  (∑ t, ∑ i ∈ rows t, (φ (level C (t.val+1) i) - φ (level C t.val i))) +
    ∑ i ∈ bits, (φ (level C 0 i) - φ (.inr i))

private theorem totalFlux {n k : ℕ} (L R : Key n) (a : Activity n k) (φ : Hub n → ℤ) :
    (∑ x ∈ a.taken, (φ (target L R x) - φ (origin L R x))) =
      -armFlux L a.lrow a.lbits (φ ∘ leftHub) + armFlux R a.rrow a.rbits (φ ∘ rightHub) +
        (a.bridge.card : ℤ) * (φ (.inl (.inl (n,∅))) - φ (.inl (.inr (n,∅)))) := by
  rw [sumTaken]
  simp only [target,origin,aSource,aDest,armFlux,Function.comp_apply,neg_add_rev,
    ← sum_neg_distrib,neg_sub,sum_const,nsmul_eq_mul]
  ring


private theorem signatureEnd {n : ℕ} (C : Key n) (i : Fin n) : signature C n i = ∅ := by
  ext A
  have hb : A.card ≤ n := by simpa using A.card_le_univ
  simp [signature,Nat.not_lt.mpr hb]

private theorem canonicalFlux {n : ℕ} (C : Key n) (S : Finset (Fin n)) (φ : HalfNode n → ℤ) :
    armFlux C (fun t => sortedAt (signature C t.val) S) S φ =
      (S.card : ℤ) * φ (.inl (n,∅)) - ∑ i ∈ S, φ (.inr i) := by
  let F (t : ℕ) := ∑ i ∈ S, φ (level C t i)
  have current (t : Fin n) : (∑ i ∈ sortedAt (signature C t.val) S, φ (level C t.val i)) = F t.val :=
    sortedTest (signature C t.val) S (fun c => φ (.inl (t.val,c)))
  have next (t : Fin n) :
      (∑ i ∈ sortedAt (signature C t.val) S, φ (level C (t.val+1) i)) = F (t.val+1) := by
    simpa only [level, F, signatureNext] using
      sortedTest (signature C t.val) S (fun c => φ (.inl (t.val+1, c.filter (fun A => t.val+1 < A.card))))
  have steps : (∑ t : Fin n, (F (t.val+1) - F t.val)) = F n - F 0 := by
    exact (Fin.sum_univ_eq_sum_range (increment F) n).trans (slotsFirst F n)
  unfold armFlux
  simp only [sum_sub_distrib,current,next]
  rw [← sum_sub_distrib,steps]
  have root : F n = (S.card : ℤ) * φ (.inl (n,∅)) := by simp [F,level,signatureEnd]
  change F n - F 0 + (F 0 - _) = _
  rw [root]
  omega

private noncomputable def canonical {n k : ℕ} (L R : Key n) (S : Finset (Fin n)) : Activity n k :=
  ⟨fun t => sortedAt (signature L t.val) S,S, fun t => sortedAt (signature R t.val) S,S,univ⟩

private theorem canonicalBalance {n k : ℕ} (L R : Key n) (S : Finset (Fin n)) (hs : S.card = k) :
    balanced (origin L R) (target L R) (canonical (k := k) L R S).taken := by
  apply (netBalance _ _ _).mpr
  intro φ
  rw [totalFlux]
  simp only [canonical,Activity.lrow,Activity.lbits,Activity.rrow,Activity.rbits,Activity.bridge,
    canonicalFlux,Function.comp_apply,leftHub,rightHub,card_univ,Fintype.card_fin,hs]
  ring

private theorem probeBalance {n k : ℕ} (L R : Key n) (a : Activity n k)
    (hb : balanced (origin L R) (target L R) a.taken) (l r : Port n → ℤ) (m : Fin n → ℤ) :
    -armFlux L a.lrow a.lbits (Sum.elim l m) + armFlux R a.rrow a.rbits (Sum.elim r m) +
      (a.bridge.card : ℤ) * (l (n,∅) - r (n,∅)) = 0 := by
  have e := (netBalance _ _ _).mp hb (Sum.elim (Sum.elim l r) m)
  rw [totalFlux] at e
  simpa only [armFlux,level,Function.comp_apply,leftHub,rightHub,Sum.elim_inl,Sum.elim_inr] using e

private theorem bitBalance {n k : ℕ} (L R : Key n) (a : Activity n k)
    (hb : balanced (origin L R) (target L R) a.taken) : a.lbits = a.rbits := by
  ext j
  have e := probeBalance L R a hb (fun _ => 0) (fun _ => 0) (fun i => if i=j then 1 else 0)
  simp only [armFlux,level,Sum.elim_inl,Sum.elim_inr,sub_self,sum_const_zero,zero_sub,
    sum_neg_distrib,zero_add,neg_neg,mul_zero,add_zero] at e
  by_cases h₁ : j ∈ a.lbits <;> by_cases h₂ : j ∈ a.rbits <;> simp_all

private theorem gridCard {n k : ℕ} (L R : Key n) (a : Activity n k)
    (hb : balanced (origin L R) (target L R) a.taken) : a.lbits.card = a.bridge.card := by
  have e := probeBalance L R a hb (fun _ => 1) (fun _ => 0) (fun _ => 0)
  simp [armFlux,level] at e
  omega

private theorem sumIndicator (S A : Finset I) :
    (∑ i ∈ S, if i ∈ A then (1:ℤ) else 0) = (S ∩ A).card := by
  classical
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]

private def bagProbe {n : ℕ} (A : Finset (Fin n)) (p : Port n) : ℤ := if A ∈ p.2 then 1 else 0

private theorem armBag {n : ℕ} (C : Key n) (rows : Fin n → Finset (Fin n)) (bits : Finset (Fin n))
    (A : Finset (Fin n)) (ha : A ∈ C) (t : Fin n) (ht : A.card = t.val+1) :
    armFlux C rows bits (Sum.elim (bagProbe A) (fun _ => 0)) =
      ((bits ∩ A).card : ℤ) - ((rows t ∩ A).card : ℤ) := by
  have val (b : ℕ) (i : Fin n) :
      Sum.elim (bagProbe A) (fun _ => 0) (level C b i) =
        if b < A.card ∧ i ∈ A then (1:ℤ) else 0 := by simp [level,bagProbe,signature,ha]
  have row (b : Fin n) : (∑ i ∈ rows b, (Sum.elim (bagProbe A) (fun _ => 0) (level C (b.val+1) i) -
      Sum.elim (bagProbe A) (fun _ => 0) (level C b.val i))) =
      if b=t then -((rows t ∩ A).card : ℤ) else 0 := by
    by_cases e : b=t
    · subst b
      simp only [val,ht,lt_self_iff_false,false_and,if_false,Nat.lt_succ_self,true_and,zero_sub,
        sum_neg_distrib,sumIndicator,if_true]
    · have ne : b.val ≠ t.val := fun h => e (Fin.ext h)
      have iff : b.val+1 < A.card ↔ b.val < A.card := by omega
      simp [val,iff,e]
  have hp : 0 < A.card := by omega
  have step : (∑ b : Fin n, if b=t then -((rows t ∩ A).card : ℤ) else 0) = -((rows t ∩ A).card : ℤ) := by simp
  unfold armFlux
  rw [sum_congr rfl (fun b _ => row b),step]
  simp only [val,hp,true_and,Sum.elim_inr,sub_zero,sumIndicator]
  omega

private theorem bagCounts {n k : ℕ} (L R : Key n) (a : Activity n k)
    (hb : balanced (origin L R) (target L R) a.taken) (t : Fin n) :
    (∀ A ∈ L, A.card = t.val+1 → (a.lbits ∩ A).card = (a.lrow t ∩ A).card) ∧
    (∀ A ∈ R, A.card = t.val+1 → (a.rbits ∩ A).card = (a.rrow t ∩ A).card) := by
  constructor <;> intro A ha ht
  · have e := probeBalance L R a hb (bagProbe A) (fun _ => 0) (fun _ => 0)
    rw [armBag L _ _ A ha t ht] at e
    simp [armFlux,level,bagProbe] at e
    omega
  · have e := probeBalance L R a hb (fun _ => 0) (bagProbe A) (fun _ => 0)
    rw [armBag R _ _ A ha t ht] at e
    simp [armFlux,level,bagProbe] at e
    omega


private def lbit {n k : ℕ} (i : Fin n) : Ticket n k := .inl (.inr i)
private def rbit {n k : ℕ} (i : Fin n) : Ticket n k := .inr (.inl (.inr i))

private def markBit {n k : ℕ} (b : Fin n × Bool) : Ticket n k × Ticket n k :=
  (lbit b.1,if b.2 then rbit b.1 else lbit b.1)

private theorem markInjective {n k : ℕ} : Function.Injective (markBit (n := n) (k := k)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ e
  cases b <;> cases c <;> simp_all [markBit,lbit,rbit]

private theorem markState {n k : ℕ} (L R : Key n) (π : Equiv.Perm (Ticket n k))
    (he : ∀ x, connectedSlots (origin L R) (target L R) forced x (π x)) (i : Fin n) :
    uses π (markBit (i,true)) ↔ π (lbit i) ≠ lbit i := by
  have decode (j : Ticket n k) : target (k := k) L R (lbit i) = origin L R j → j = rbit i := by
    rcases j with (⟨t,v⟩ | v) | ((⟨t,v⟩ | v) | b) <;>
      simp [target,origin,lbit,rbit,aSource,aDest,level,leftHub,rightHub,eq_comm]
  change π (lbit i) = rbit i ↔ π (lbit i) ≠ lbit i
  constructor
  · intro e
    rw [e]
    exact Sum.inr_ne_inl
  · intro e
    exact decode _ ((he (lbit i)).resolve_left (fun h => e h.1.symm))

private def baseline {n : ℕ} (C : Key n) (g : Finset (Fin n) → ℕ → ℤ) : ℤ := ∑ A ∈ C, g A 0

private def charge {n : ℕ} (C : Key n) (g : Finset (Fin n) → ℕ → ℤ) (S : Finset (Fin n)) : ℤ :=
  ∑ A ∈ C, g A (S ∩ A).card

private noncomputable def ticketCost {n k : ℕ} (L R : Key n)
    (g h : Finset (Fin n) → ℕ → ℤ) : Ticket n k → ℤ
  | .inl (.inl (t,i)) => priceAt L g t.val i
  | .inr (.inl (.inl (t,i))) => priceAt R h t.val i
  | _ => 0

private def edgeCost (c : I → ℤ) (i j : I) : ℤ := if j = i then 0 else c i

private theorem movedCost (c : I → ℤ) (π : Equiv.Perm I) :
    weightOf (edgeCost c) π = ∑ x ∈ moved π, c x := by
  classical
  rw [weightOf,moved,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases e : π i = i <;> simp [edgeCost,e]

private theorem activityCost {n k : ℕ} (L R : Key n) (g h : Finset (Fin n) → ℕ → ℤ) (a : Activity n k) :
    (∑ x ∈ a.taken, ticketCost L R g h x) =
      (∑ t, ∑ i ∈ a.lrow t, priceAt L g t.val i) + ∑ t, ∑ i ∈ a.rrow t, priceAt R h t.val i := by
  rw [sumTaken]
  simp [ticketCost]

private theorem modelLower {n k : ℕ} (L R : Key n) (g h : Finset (Fin n) → ℕ → ℤ)
    (cg : ∀ A ∈ L, ∀ j, j+2 ≤ A.card → increment (g A) j ≤ increment (g A) (j+1))
    (ch : ∀ A ∈ R, ∀ j, j+2 ≤ A.card → increment (h A) j ≤ increment (h A) (j+1))
    (π : Equiv.Perm (Ticket n k)) (he : ∀ x, connectedSlots (origin L R) (target L R) forced x (π x)) :
    ∃ S : Finset (Fin n), S.card = k ∧
      charge L g S + charge R h S - (baseline L g + baseline R h) ≤ weightOf (edgeCost (ticketCost L R g h)) π ∧
      ∀ i, i ∈ S ↔ uses π (markBit (i,true)) := by
  let a := activityOf (moved π)
  have ha : a.taken = moved π := activityRebuild _
  obtain ⟨hb,mandatory⟩ := unpackSlots (origin L R) (target L R) forced (distinctEnds L R) π he
  rw [← ha] at hb mandatory
  have br : a.bridge = univ := by
    apply eq_univ_of_forall
    intro b
    exact (memTaken a _).mp (mandatory (.inr (.inr b)) trivial)
  have hs := gridCard L R a hb
  rw [br,card_univ,Fintype.card_fin] at hs
  refine ⟨a.lbits,hs,?_,?_⟩
  · have hl := sum_le_sum (s := (univ : Finset (Fin n))) (fun t _ =>
      stageLower L g t.val a.lbits (a.lrow t) cg (bagCounts L R a hb t).1)
    have hr := sum_le_sum (s := (univ : Finset (Fin n))) (fun t _ =>
      stageLower R h t.val a.rbits (a.rrow t) ch (bagCounts L R a hb t).2)
    rw [allStages] at hl hr
    rw [← bitBalance L R a hb] at hr
    rw [movedCost,← ha,activityCost]
    unfold charge baseline
    linarith
  · intro i
    rw [markState L R π he]
    change i ∈ (activityOf (moved π)).lbits ↔ _
    simp [activityOf,Activity.lbits,moved,lbit]

private theorem modelExact {n k : ℕ} (L R : Key n) (g h : Finset (Fin n) → ℕ → ℤ)
    (lamL : ∀ A ∈ L, ∀ B ∈ L, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (lamR : ∀ A ∈ R, ∀ B ∈ R, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (S : Finset (Fin n)) (hs : S.card = k) : ∃ π : Equiv.Perm (Ticket n k),
      (∀ x, connectedSlots (origin L R) (target L R) forced x (π x)) ∧
      weightOf (edgeCost (ticketCost L R g h)) π = charge L g S + charge R h S - (baseline L g + baseline R h) ∧
      ∀ i, i ∈ S ↔ uses π (markBit (i,true)) := by
  let a := canonical (k := k) L R S
  have mandatory (x : Ticket n k) (hx : forced x) : x ∈ a.taken := by
    rw [memTaken]
    rcases x with (⟨t,i⟩ | i) | ((⟨t,i⟩ | i) | b) <;> simp_all [a,canonical,Activity.selects,forced,Activity.bridge]
  obtain ⟨π,he,hm⟩ := packSlots (origin L R) (target L R) forced (distinctEnds L R)
    a.taken (canonicalBalance L R S hs) mandatory
  have eq : moved π = a.taken := by
    ext x
    simpa only [moved,mem_filter,mem_univ,true_and] using hm x
  refine ⟨π,he,?_,?_⟩
  · rw [movedCost,eq,activityCost]
    simp only [a,canonical,Activity.lrow,Activity.rrow,stageExact L g _ S lamL,stageExact R h _ S lamR,
      allStages,charge,baseline]
    ring
  · intro i
    rw [markState L R π he,hm,memTaken]
    rfl


private def minimizes {V : Type*} (F : Finset V → ℤ) (k : ℕ) (S : Finset V) : Prop :=
  S.card = k ∧ ∀ T, T.card = k → F S ≤ F T

private theorem commonGraph {n k : ℕ} (hk : k ≤ n) (L R : Key n) (g h : Finset (Fin n) → ℕ → ℤ)
    (lamL : ∀ A ∈ L, ∀ B ∈ L, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (lamR : ∀ A ∈ R, ∀ B ∈ R, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (cg : ∀ A ∈ L, ∀ j, j+2 ≤ A.card → increment (g A) j ≤ increment (g A) (j+1))
    (ch : ∀ A ∈ R, ∀ j, j+2 ≤ A.card → increment (h A) j ≤ increment (h A) (j+1)) :
    ∃ H : (Ticket n k ⊕ (Fin n × Bool)) → (Ticket n k ⊕ (Fin n × Bool)) → Prop,
      ∃ m, describes H m (minimizes (fun S => charge L g S + charge R h S) k) := by
  classical
  let F (S : Finset (Fin n)) := charge L g S + charge R h S
  let b := baseline L g + baseline R h
  let D := (univ : Finset (Fin n)).powersetCard k
  have hD : D.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨X,hX,hmin⟩ := exists_min_image D F hD
  have memD (T : Finset (Fin n)) : T ∈ D ↔ T.card = k := by simp [D]
  have top : X.card = k := (memD X).mp hX
  have best (T : Finset (Fin n)) (ht : T.card=k) : F X ≤ F T := hmin T ((memD T).mpr ht)
  let w := edgeCost (ticketCost (k := k) L R g h)
  let E := connectedSlots (origin (k := k) L R) (target L R) forced
  have extract (π : Equiv.Perm (Ticket n k)) (he : ∀ x, E x (π x)) :
      ∃ S, S.card = k ∧ F S - b ≤ weightOf w π ∧ ∀ i, i ∈ S ↔ uses π (markBit (i,true)) :=
    modelLower L R g h cg ch π he
  have encode (S : Finset (Fin n)) (hs : S.card=k) : ∃ π : Equiv.Perm (Ticket n k),
      (∀ x, E x (π x)) ∧ weightOf w π = F S - b ∧ ∀ i, i ∈ S ↔ uses π (markBit (i,true)) :=
    modelExact L R g h lamL lamR S hs
  apply realizeOptimal E w (F X - b) markBit _ markInjective
  · intro π he
    obtain ⟨S,hs,hw,_⟩ := extract π he
    exact (sub_le_sub_right (best S hs) b).trans hw
  · obtain ⟨π,he,hw,_⟩ := encode X top
    exact ⟨π,he,hw⟩
  · intro π he i
    exact markState L R π he i
  · intro S
    constructor
    · rintro ⟨hs,hm⟩
      obtain ⟨π,he,hw,bits⟩ := encode S hs
      have eq : F S = F X := le_antisymm (hm X top) (best S hs)
      exact ⟨π,he,hw.trans (congrArg (fun j => j-b) eq),bits⟩
    · rintro ⟨π,he,hw,bits⟩
      obtain ⟨T,ht,lt,htb⟩ := extract π he
      have eq : T = S := by ext i; exact (htb i).trans (bits i).symm
      subst T
      have hSX : F S ≤ F X := by rw [hw] at lt; omega
      exact ⟨ht, fun Q hQ => hSX.trans (best Q hQ)⟩

private theorem renumber {J V : Type*} [DecidableEq V] (e : I ≃ J) (H : I → I → Prop)
    (m : V × Bool → I × I) (P : Finset V → Prop) (h : describes H m P) :
    ∃ H' : J → J → Prop, ∃ m', describes H' m' P := by
  let H' (x y : J) := H (e.symm x) (e.symm y)
  let m' (b : V × Bool) := (e (m b).1,e (m b).2)
  have ok (π : Equiv.Perm J) : (∀ j, H' j (π j)) ↔ ∀ i, H i ((e.symm.permCongr π) i) := by
    constructor
    · intro a i
      simpa [H'] using a (e i)
    · intro a j
      simpa [H'] using a (e.symm j)
  have used (π : Equiv.Perm J) (b : V × Bool) : uses π (m' b) ↔ uses (e.symm.permCongr π) (m b) := by
    change π (e (m b).1) = e (m b).2 ↔ e.symm (π (e (m b).1)) = (m b).2
    exact (e.symm_apply_eq).symm
  obtain ⟨hin,hallowed,hbit,hrep⟩ := h
  refine ⟨H',m',?_,?_,?_,?_⟩
  · intro x y eq
    apply hin
    exact Prod.ext (e.injective (congrArg Prod.fst eq)) (e.injective (congrArg Prod.snd eq))
  · intro b
    simpa [H',m'] using hallowed b
  · intro π hp i
    rw [used,used]
    exact hbit _ ((ok π).mp hp) i
  · intro S
    constructor
    · intro hs
      obtain ⟨σ,hσ,bits⟩ := (hrep S).mp hs
      let π := (e.symm.permCongr).symm σ
      have he : e.symm.permCongr π = σ := (e.symm.permCongr).apply_symm_apply _
      exact ⟨π,(ok π).mpr (he ▸ hσ), fun i => (bits i).trans (he ▸ (used π (i,true))).symm⟩
    · rintro ⟨π,hπ,bits⟩
      exact (hrep S).mpr ⟨_,(ok π).mp hπ,fun i => (bits i).trans (used π (i,true))⟩

end PEqualNP.Outside.L_lib_2551

open PEqualNP.Outside.L_lib_2551 Finset

theorem PEqualNP.Outside.L_lib_2551 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n k : Nat, k ≤ n →
  let V := Fin n
  let SetV := Finset V
  let lam := fun C : Finset SetV => ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B
  let convex := fun (C : Finset SetV) (g : SetV → Nat → Int) =>
    ∀ A ∈ C, ∀ j : Nat, j+2 ≤ A.card →
      g A (j+1) - g A j ≤ g A (j+2) - g A (j+1)
  let val := fun (C : Finset SetV) (g : SetV → Nat → Int) (S : SetV) =>
    ∑ A ∈ C, g A (S ∩ A).card
  let opt := fun (cost : SetV → Int) (S : SetV) =>
    S.card = k ∧ ∀ T : SetV, T.card = k → cost S ≤ cost T
  ∀ (L R : Finset SetV) (g h : SetV → Nat → Int),
    lam L → lam R → convex L g → convex R h →
    let f := val L g
    let z := val R h
    ∃ m : Nat, m ≤ 8*(n+1)^2 ∧
      ∃ (G : Finset (Fin m × Fin m)) (mark : V × Bool → Fin m × Fin m),
        Function.Injective mark ∧ (∀ b, mark b ∈ G) ∧
        let matchG := fun π : Equiv.Perm (Fin m) => ∀ v, (v, π v) ∈ G
        let used := fun (π : Equiv.Perm (Fin m)) (e : Fin m × Fin m) => π e.1 = e.2
        (∀ π, matchG π → ∀ i : V, used π (mark (i,true)) ↔ ¬used π (mark (i,false))) ∧
        ∀ S : SetV, opt (fun T => f T + z T) S ↔ ∃ π, matchG π ∧
          ∀ i : V, i ∈ S ↔ used π (mark (i,true))) := by
  classical
  dsimp only
  intro n k hk L R g h lamL lamR cg ch
  have dec : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [dec]
  obtain ⟨H,m,hm⟩ := commonGraph hk L R g h lamL lamR cg ch
  let X := Ticket n k ⊕ (Fin n × Bool)
  let j := Fintype.card X
  have size : j = (n*n+n) + ((n*n+n)+k) + n*2 := by
    simp [j,X,Ticket,Arm,Fintype.card_sum,Fintype.card_prod]
  have bound : j ≤ 8*(n+1)^2 := by rw [size]; nlinarith
  obtain ⟨H',m',hin,allow,bits,rep⟩ := renumber (Fintype.equivFin X) H m _ hm
  let G : Finset (Fin j × Fin j) := univ.filter fun p => H' p.1 p.2
  have memG (p : Fin j × Fin j) : p ∈ G ↔ H' p.1 p.2 := by simp only [G,mem_filter,mem_univ,true_and]
  refine ⟨j,bound,G,m',hin,fun b => (memG _).mpr (allow b),?_,?_⟩
  · intro π hp i
    exact bits π (fun v => (memG _).mp (hp v)) i
  · intro S
    constructor
    · intro hs
      have opt : minimizes (fun T => charge L g T + charge R h T) k S := by
        simpa only [minimizes,charge] using hs
      obtain ⟨π,hπ,hbits⟩ := (rep S).mp opt
      exact ⟨π,fun v => (memG _).mpr (hπ v),hbits⟩
    · rintro ⟨π,hπ,hbits⟩
      simpa only [minimizes,charge] using (rep S).mpr ⟨π,fun v => (memG _).mp (hπ v),hbits⟩
