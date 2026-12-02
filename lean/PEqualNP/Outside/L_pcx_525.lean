import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PEqualNP.Defs
import Mathlib.Data.Fintype.Fin

namespace PEqualNP.Outside.L_pcx_525_aux

open Finset
open scoped BigOperators
noncomputable section
open scoped Classical

abbrev E (n : Nat) := Fin n × Fin n

def fixed (n : Nat) : Finset (E n) :=
  univ.filter (fun u => u.1 = u.2 ∨ u.1.val = (u.2.val + 1) % n)

def data (n : Nat) : Finset (E n) := univ \ fixed n

def pm {n : Nat} (A : Finset (E n)) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A

abbrev shift {n : Nat} (i : Fin n) := finRotate n i
abbrev prev {n : Nat} (i : Fin n) := (finRotate n).symm i

theorem val_shift {n} [NeZero n] (j : Fin n) :
    (shift j).val = (j.val + 1) % n := by
  change (finRotate n j).val = _
  rw [finRotate_apply]
  simp [Fin.add_def]

theorem fixed_iff {n} [NeZero n] (i j : Fin n) :
    (i,j) ∈ fixed n ↔ i = j ∨ j = prev i := by
  simp only [fixed, Finset.mem_filter, Finset.mem_univ, true_and]
  have hv := val_shift j
  have hh : i.val = (j.val+1)%n ↔ j = prev i := by
    rw [← hv]
    constructor
    · intro h
      have e : i = shift j := Fin.ext h
      rw [e]
      exact ((finRotate n).symm_apply_apply j).symm
    · intro h
      have e : shift j = i := by rw [h]; exact (finRotate n).apply_symm_apply i
      exact congrArg Fin.val e.symm
  rw [hh]

theorem translate_fixed {n} [NeZero n] (r i j : Fin n) :
    (i+r,j+r) ∈ fixed n ↔ (i,j) ∈ fixed n := by
  simp only [fixed_iff, finRotate_symm_apply]
  have hh : i+r-1 = i-1+r := by abel
  rw [hh, add_left_inj, add_left_inj]

theorem translate_data {n} [NeZero n] (r i j : Fin n) :
    (i+r,j+r) ∈ data n ↔ (i,j) ∈ data n := by
  simp only [data, mem_sdiff, mem_univ, true_and, translate_fixed]

theorem data_iff {n} [NeZero n] (i j : Fin n) :
    (i,j) ∈ data n ↔ i ≠ j ∧ j ≠ prev i := by
  simp [data, fixed_iff, not_or]

theorem shift_ne {n} [NeZero n] (hn : 3 ≤ n) (r : Fin n) : shift r ≠ r := by
  change finRotate n r ≠ r
  rw [finRotate_apply]
  intro h
  have he : (1 : Fin n) = 0 := add_left_cancel (h.trans (add_zero r).symm)
  have he' := congrArg Fin.val he
  simp [Fin.val_one, Nat.mod_eq_of_lt (show 1 < n by omega)] at he'

theorem shift_ne_prev {n} [NeZero n] (hn : 3 ≤ n) (r : Fin n) :
    shift r ≠ prev r := by
  simp only [finRotate_apply, finRotate_symm_apply]
  intro h
  have h' : (1 : Fin n) + 1 = 0 := by
    rw [← add_right_inj r]
    calc
      r + ((1 : Fin n) + 1) = (r + 1) + 1 := by abel
      _ = (r - 1) + 1 := by rw [h]
      _ = r + 0 := by simp
  have h'' := congrArg Fin.val h'
  simp [Fin.add_def, Fin.val_one, Nat.mod_eq_of_lt (show 1 < n by omega),
    Nat.mod_eq_of_lt (show 2 < n by omega)] at h''

theorem marker_data {n} [NeZero n] (hn : 3 ≤ n) (r : Fin n) :
    (r,shift r) ∈ data n :=
  (data_iff ..).2 ⟨(shift_ne hn r).symm, shift_ne_prev hn r⟩

def routeMap {n : Nat} (k i : Fin n) : Fin n :=
  if i.val = 0 then k
  else if i.val ≤ k.val then ⟨i.val-1, by omega⟩
  else i

theorem routeMap_injective {n : Nat} (k : Fin n) :
    Function.Injective (routeMap k) := by
  intro a b h
  have he := congrArg Fin.val h
  apply Fin.ext
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
  · omega
  · by_cases hb' : b.val ≤ k.val
    · simp [routeMap, ha, hb, hb'] at he
      omega
    · simp [routeMap, ha, hb, hb'] at he
      omega
  · by_cases ha' : a.val ≤ k.val
    · simp [routeMap, ha, hb, ha'] at he
      omega
    · simp [routeMap, ha, hb, ha'] at he
      omega
  · by_cases ha' : a.val ≤ k.val <;> by_cases hb' : b.val ≤ k.val
    all_goals simp [routeMap, ha, hb, ha', hb'] at he; omega

noncomputable def route {n : Nat} (k : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (routeMap k)
    ⟨routeMap_injective k, (Finite.injective_iff_surjective).mp (routeMap_injective k)⟩

theorem route_apply {n} (k i : Fin n) : route k i = routeMap k i := rfl

theorem route_fixed {n} [NeZero n] (k i : Fin n) (hi : i ≠ 0) :
    (i, route k i) ∈ fixed n := by
  have hi' : i.val ≠ 0 := by
    intro e
    exact hi (Fin.ext (by simpa using e))
  by_cases h : i.val ≤ k.val
  · apply (fixed_iff ..).2
    right
    rw [route_apply, routeMap, if_neg hi', if_pos h]
    apply Fin.ext
    rw [coe_finRotate_symm_of_ne_zero hi]
  · apply (fixed_iff ..).2
    left
    simp [route_apply, routeMap, hi', h]

theorem route_one {n} [NeZero n] (hn : 3 ≤ n) (k : Fin n) (hk : 1 ≤ k.val) :
    route k 1 = 0 := by
  have h1 : (1 : Fin n).val = 1 := by simp [Fin.val_one, Nat.mod_eq_of_lt (show 1 < n by omega)]
  rw [route_apply, routeMap, if_neg (by omega), if_pos (by omega)]
  apply Fin.ext
  simp [Nat.mod_eq_of_lt (show 1 < n by omega)]

def pairAsk {n : Nat} [NeZero n] (S : Finset (E n)) (a : Fin n) : Finset (E n) :=
  ((fixed n).erase (a, prev a)).erase (shift a, shift a) ∪
    S.filter (fun u => u.1 = a ∨ u.1 = shift a)

theorem pair_necessity {n} [NeZero n] (hn : 3 ≤ n)
    (X S : Finset (E n)) (hX : X ⊆ data n) (hS : S ⊆ data n) (a : Fin n)
    (h : pm ((fixed n ∪ X) ∩ pairAsk S a)) :
    ∃ u ∈ X ∩ S, u.1 = a ∨ u.1 = shift a := by
  rcases h with ⟨p,hp⟩
  by_contra! no
  have only (i : Fin n) (ha : i = a ∨ i = shift a) :
      (i, p i) ∈ ((fixed n).erase (a, prev a)).erase (shift a, shift a) := by
    have h := mem_inter.mp (hp i)
    rcases mem_union.mp h.2 with h' | h'
    · exact h'
    · obtain ⟨hm, _⟩ := mem_filter.mp h'
      have hf : (i,p i) ∉ fixed n := (mem_sdiff.mp (hS hm)).2
      have hx : (i,p i) ∈ X := (mem_union.mp h.1).resolve_left hf
      exact False.elim (ha.elim (no (i,p i) (mem_inter.mpr ⟨hx, hm⟩)).1
        (no (i,p i) (mem_inter.mpr ⟨hx, hm⟩)).2)
  have ha := mem_erase.mp (mem_erase.mp (only a (Or.inl rfl))).2
  have hs := mem_erase.mp (only (shift a) (Or.inr rfl))
  have hpa : p a = a := by
    rcases (fixed_iff ..).1 ha.2 with h | h
    · exact h.symm
    · exact False.elim (ha.1 (by rw [h]))
  have hps : p (shift a) = a := by
    rcases (fixed_iff ..).1 (mem_erase.mp hs.2).2 with h | h
    · exact False.elim (hs.1 (by rw [← h]))
    · simpa only [Equiv.symm_apply_apply] using h
  exact (shift_ne hn a) (p.injective (hps.trans hpa.symm))

theorem val_one {n} [NeZero n] (hn : 3 ≤ n) :
    (1 : Fin n).val = 1 := by
  simp [Nat.mod_eq_of_lt (show 1 < n by omega)]

theorem val_prev_zero {n} [NeZero n] : (prev (0 : Fin n)).val = n-1 := by
  have h := (finRotate n).apply_symm_apply (0 : Fin n)
  have hv := val_shift (prev (0 : Fin n))
  change shift (prev (0 : Fin n)) = 0 at h
  rw [h, Fin.val_zero] at hv
  have hn := (prev (0 : Fin n)).isLt
  by_cases lt : (prev (0 : Fin n)).val + 1 < n
  · rw [Nat.mod_eq_of_lt lt] at hv
    omega
  · omega

def runRoute {n} [NeZero n] (a k : Fin n) : Equiv.Perm (Fin n) :=
  (finCycle a).symm.trans ((route k).trans (finCycle a))

theorem runRoute_apply {n} [NeZero n] (a k i : Fin n) :
    runRoute a k i = route k (i-a) + a := rfl

theorem runRoute_self {n} [NeZero n] (a j : Fin n) :
    runRoute a (j-a) a = j := by
  rw [runRoute_apply, sub_self, route_apply, routeMap]
  simp

theorem runRoute_fixed {n} [NeZero n] (a j i : Fin n) (hi : i ≠ a) :
    (i, runRoute a (j-a) i) ∈ fixed n := by
  have hd : i-a ≠ 0 := fun h => hi (sub_eq_zero.mp h)
  have hf := (translate_fixed a (i-a) (route (j-a) (i-a))).2 (route_fixed _ _ hd)
  simpa only [sub_add_cancel, runRoute_apply] using hf

theorem runRoute_shift {n} [NeZero n] (hn : 3 ≤ n) (a j : Fin n) (hj : j ≠ a) :
    runRoute a (j-a) (shift a) = a := by
  have hk : (j-a).val ≠ 0 := by
    intro h
    have hv : j-a = 0 := Fin.ext (by simpa using h)
    exact hj (sub_eq_zero.mp hv)
  rw [runRoute_apply]
  have hx : shift a - a = 1 := by simp [finRotate_apply, add_comm]
  rw [hx, route_one hn _ (by omega), zero_add]

theorem runRoute_prev {n} [NeZero n] (hn : 3 ≤ n) (a j : Fin n) (hj : j ≠ prev a) :
    runRoute a (j-a) (prev a) = prev a := by
  have hx : prev a - a = prev (0 : Fin n) := by simp only [finRotate_symm_apply]; abel
  have hd : j-a ≠ prev (0 : Fin n) := by
    intro h
    exact hj (sub_left_injective (h.trans hx.symm))
  have h' : (j-a).val < (prev (0 : Fin n)).val := by
    have hv := val_prev_zero (n := n)
    have hne : (j-a).val ≠ (prev (0 : Fin n)).val := fun e => hd (Fin.ext e)
    have hi := (j-a).isLt
    omega
  have hne : (prev (0 : Fin n)).val ≠ 0 := by rw [val_prev_zero]; omega
  rw [runRoute_apply, hx, route_apply, routeMap, if_neg hne, if_neg (by omega), ← hx, sub_add_cancel]

theorem pair_sufficiency {n} [NeZero n] (hn : 3 ≤ n)
    (X S : Finset (E n)) (hX : X ⊆ data n) (a : Fin n)
    (h : ∃ u ∈ X ∩ S, u.1 = a ∨ u.1 = shift a) :
    pm ((fixed n ∪ X) ∩ pairAsk S a) := by
  rcases h with ⟨⟨a',j⟩,hu,ha⟩
  rcases mem_inter.mp hu with ⟨hX',hS'⟩
  have hj := (data_iff ..).mp (hX hX')
  refine ⟨runRoute a' (j-a'), fun i => ?_⟩
  by_cases hkey : i = a'
  · subst i
    rw [runRoute_self]
    exact mem_inter.mpr ⟨mem_union_right _ hX', mem_union_right _
      (mem_filter.mpr ⟨hS', ha⟩)⟩
  have hf := runRoute_fixed a' j i hkey
  refine mem_inter.mpr ⟨mem_union_left _ hf, mem_union_left _ ?_⟩
  apply mem_erase.mpr
  have hprev : prev (shift a) = a := (finRotate n).symm_apply_apply a
  have hpa : (runRoute a' (j-a')) (shift a) = a ∨ shift a = a' := by
    rcases ha with h | h
    · change a' = a at h
      subst a'
      exact Or.inl (runRoute_shift hn a j hj.1.symm)
    · exact Or.inr h.symm
  have hpb : (runRoute a' (j-a')) a = a ∨ a = a' := by
    rcases ha with h | h
    · exact Or.inr h.symm
    · change a' = shift a at h
      subst a'
      exact Or.inl (by
        have h := runRoute_prev hn (shift a) j hj.2
        rw [hprev] at h
        exact h)
  refine ⟨?_, mem_erase.mpr ⟨?_,hf⟩⟩
  · intro bad
    have first : i = shift a := congrArg Prod.fst bad
    subst i
    rcases hpa with h | h
    · exact (shift_ne hn a).symm (h.symm.trans (congrArg Prod.snd bad))
    · exact hkey h
  · intro bad
    have first : i = a := congrArg Prod.fst bad
    subst i
    rcases hpb with h | h
    · exact (shift_ne hn a) (by
        have e : a = prev a := h.symm.trans (congrArg Prod.snd bad)
        exact (congrArg shift e).trans ((finRotate n).apply_symm_apply a))
    · exact hkey h

theorem pair_iff {n} [NeZero n] (hn : 3 ≤ n)
    (X S : Finset (E n)) (hX : X ⊆ data n) (hS : S ⊆ data n) (a : Fin n) :
    pm ((fixed n ∪ X) ∩ pairAsk S a) ↔
    ∃ u ∈ X ∩ S, u.1 = a ∨ u.1 = shift a :=
  ⟨pair_necessity hn X S hX hS a, pair_sufficiency hn X S hX a⟩


theorem marker_perm_origin {n} [NeZero n] (hn : 3 ≤ n)
    (p : Equiv.Perm (Fin n)) (hzero : p 0 = 1)
    (hrest : ∀ i, i ≠ 0 → (i, p i) ∈ fixed n) :
    ∀ i, i ≠ 0 → i ≠ 1 → p i = i := by
  intro i
  induction h : i.val using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    intro h0 h1
    rcases (fixed_iff ..).mp (hrest i h0) with hh | hh
    · exact hh.symm
    exfalso
    have kv : 2 ≤ k := by
      have zz : i.val ≠ 0 := fun e => h0 (Fin.ext (by simpa using e))
      have one : i.val ≠ 1 := fun e => h1 (Fin.ext (e.trans (val_one hn).symm))
      omega
    have hv := coe_finRotate_symm_of_ne_zero h0
    have k' : (prev i).val = k-1 := hv.trans (congrArg (·-1) h)
    have kn : prev i ≠ i := by
      intro eq
      have ev := congrArg Fin.val eq
      omega
    by_cases he : prev i = 1
    · exact h0 (p.injective (hh.trans (he.trans hzero.symm)))
    · have hne : prev i ≠ 0 := by intro eq; simp [eq] at k'; omega
      have h' := ih (k-1) (by omega) (prev i) k' hne he
      exact kn (p.injective (h'.trans hh.symm))

theorem marker_perm {n} [NeZero n] (hn : 3 ≤ n)
    (p : Equiv.Perm (Fin n)) (r : Fin n)
    (h : ∀ i, (i,p i) ∈ fixed n ∪ {(r,shift r)}) (hr : p r = shift r) :
    ∀ i, i ≠ r → i ≠ shift r → p i = i := by
  let q : Equiv.Perm (Fin n) := (finCycle r).trans (p.trans (finCycle r).symm)
  have qapp (i : Fin n) : q i = p (i+r)-r := rfl
  have hq0 : q 0 = 1 := by rw [qapp, zero_add, hr]; simp [finRotate_apply]
  have hq (i : Fin n) (hi : i ≠ 0) : (i,q i) ∈ fixed n := by
    have zone := h (i+r)
    have hd : (i+r,p (i+r)) ∉ ({(r,shift r)} : Finset _) := by
      intro he
      have hf : i+r = r := congrArg Prod.fst (mem_singleton.mp he)
      exact hi (add_right_cancel (hf.trans (zero_add r).symm))
    exact (translate_fixed r i (q i)).mp (by
      rw [qapp, sub_add_cancel]
      exact (mem_union.mp zone).resolve_right hd)
  intro i h1 h2
  have d0 : i-r ≠ 0 := fun hh => h1 (sub_eq_zero.mp hh)
  have d1 : i-r ≠ 1 := by
    intro hh
    apply h2
    have he := congrArg (·+r) hh
    simpa [finRotate_apply, add_comm] using he
  have eq := marker_perm_origin hn q hq0 hq (i-r) d0 d1
  rw [qapp, sub_add_cancel] at eq
  exact sub_left_injective eq

def queryBit {n} (Q X : Finset (E n)) : Bool :=
  decide (pm ((fixed n ∪ X) ∩ Q))

def singleton {n} (r : Fin n) : Finset (E n) := {(r,shift r)}

theorem query_changes_le_two {n} [NeZero n] (hn : 3 ≤ n) (Q : Finset (E n)) :
    (univ.filter (fun r : Fin n => queryBit Q (singleton r) ≠ queryBit Q ∅)).card ≤ 2 := by
  by_cases base : pm ((fixed n ∪ ∅) ∩ Q)
  · have all (r : Fin n) : pm ((fixed n ∪ singleton r) ∩ Q) := by
      rcases base with ⟨p,hp⟩
      exact ⟨p, fun i => mem_inter.mpr ⟨mem_union_left _ (by simpa using (mem_inter.mp (hp i)).1),
        (mem_inter.mp (hp i)).2⟩⟩
    have hb : pm (fixed n ∩ Q) := by simpa using base
    simp [queryBit, all, hb]
  · have missing : ∃ d : Fin n, (d,d) ∉ Q := by
      by_contra! d
      exact base ⟨Equiv.refl _, fun i => mem_inter.mpr
        ⟨mem_union_left _ ((fixed_iff ..).mpr (Or.inl rfl)), d i⟩⟩
    obtain ⟨d,hd⟩ := missing
    refine (card_le_card (t := {d, prev d}) ?_).trans ?_
    · intro r hm
      have htrue : pm ((fixed n ∪ singleton r) ∩ Q) := by
        have hb : ¬pm (fixed n ∩ Q) := by simpa using base
        simpa [queryBit, hb] using (mem_filter.mp hm).2
      rcases htrue with ⟨p,hp⟩
      have hperm : ∀ i, (i,p i) ∈ fixed n ∪ singleton r := fun i => (mem_inter.mp (hp i)).1
      have hr : p r = shift r := by
        by_contra hh
        apply base
        refine ⟨p, fun i => mem_inter.mpr ⟨?_, (mem_inter.mp (hp i)).2⟩⟩
        refine mem_union_left _ ((mem_union.mp (hperm i)).resolve_right ?_)
        intro he
        have eq : (i,p i) = (r,shift r) := mem_singleton.mp he
        have eq' : i = r := congrArg Prod.fst eq
        subst i
        exact hh (congrArg Prod.snd eq)
      by_contra hh
      simp only [mem_insert, mem_singleton, not_or] at hh
      have hnr : d ≠ r := Ne.symm hh.1
      have hns : d ≠ shift r := by
        intro e
        apply hh.2
        rw [e]
        exact ((finRotate n).symm_apply_apply r).symm
      have eq := marker_perm hn p r hperm hr d hnr hns
      exact hd (by simpa [eq] using (mem_inter.mp (hp d)).2)
    · exact (card_insert_le _ _).trans (by simp)

end
end PEqualNP.Outside.L_pcx_525_aux


namespace PEqualNP.Outside.L_pcx_525_aux

open Finset
open scoped BigOperators
noncomputable section
open scoped Classical

abbrev Reply := Option Bool
abbrev Tape := List Reply

def seen {m} (y : Fin m → Reply) (mood : Reply) : Finset (Fin m) :=
  univ.filter (fun i => y i = mood)

def flips {m} (y : Fin m → Reply) (b : Fin m → Bool) : Finset (Fin m) :=
  univ.filter (fun i => y i = some (!(b i)))

theorem seen_count {m} (y : Fin m → Reply) (a : Reply) :
    (List.ofFn y).count a = (seen y a).card := by
  rw [List.count_eq_countP, List.countP_ofFn, seen]
  congr 1
  ext
  simp

theorem seen_total {m} (y : Fin m → Reply) :
    (seen y none).card + (seen y (some true)).card + (seen y (some false)).card = m := by
  let a := seen y none
  let b := seen y (some true)
  let c := seen y (some false)
  have abc : a ∪ b ∪ c = univ := by
    ext i
    rcases hi : y i with _ | (_|_) <;> simp [a,b,c,seen,hi]
  have ab : Disjoint a b := by
    refine disjoint_left.mpr (fun i hi hj => ?_)
    have he := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
    contradiction
  have bc : Disjoint (a ∪ b) c := by
    refine disjoint_left.mpr (fun i hi hj => ?_)
    rcases mem_union.mp hi with h | h
    · have he := (mem_filter.mp h).2.symm.trans (mem_filter.mp hj).2
      contradiction
    · have he := (mem_filter.mp h).2.symm.trans (mem_filter.mp hj).2
      contradiction
  change a.card + b.card + c.card = m
  rw [← card_union_of_disjoint ab, ← card_union_of_disjoint bc, abc]
  simp

theorem count_rank (v : Reply) (t : Tape) (k : Nat) (hk : k < t.count v) :
    ∃ i, t[i]? = some v ∧ (t.take i).count v = k := by
  induction t generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    by_cases eq : a = v
    · subst a
      simp at hk
      cases k with
      | zero => exact ⟨0, rfl, rfl⟩
      | succ k =>
        obtain ⟨i,hi,hc⟩ := ih k (by omega)
        exact ⟨i+1, by simpa using hi, by simp [hc]⟩
    · have hh : k < t.count v := by simpa [List.count_cons, eq] using hk
      obtain ⟨i,hi,hc⟩ := ih k hh
      exact ⟨i+1, by simpa using hi, by simp [List.count_cons, eq, hc]⟩

theorem false_slot {m} (y : Fin m → Reply) (k : Nat)
    (hk : k < (seen y (some false)).card) :
    ∃ i : Fin m, y i = some false ∧ ((List.ofFn y).take i.val).count (some false) = k := by
  obtain ⟨i,hi,hc⟩ := count_rank (some false) (List.ofFn y) k
    (by rwa [seen_count])
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hi
  have h' : i < m := by simpa using hlt
  exact ⟨⟨i,h'⟩, by simpa using he, hc⟩

def pairStart (n : Nat) [NeZero n] (k : Nat) : Fin n :=
  ⟨(2*k)%n, Nat.mod_lt _ (NeZero.pos n)⟩

theorem pair_cover {n r c} [NeZero n] (hn : 3 ≤ n) (h : n*c ≤ 2*r) (x : Fin n) :
    ∃ f : Fin c → Fin r, Function.Injective f ∧
      ∀ q, x = pairStart n (f q).val ∨ x = finRotate n (pairStart n (f q).val) := by
  let v (q : Fin c) := n*q.val + x.val
  have hv (q : Fin c) : v q < 2*r := by
    have hx := x.isLt
    have hq := Nat.mul_le_mul_left n (Nat.succ_le_of_lt q.isLt)
    rw [Nat.mul_succ] at hq
    dsimp [v]
    omega
  let f (q : Fin c) : Fin r := ⟨v q / 2, by have := hv q; omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro p q eq
    have eq' : v p / 2 = v q / 2 := congrArg Fin.val eq
    rcases lt_trichotomy p.val q.val with lt | he | lt
    · have hq := Nat.mul_le_mul_left n (Nat.succ_le_of_lt lt)
      rw [Nat.mul_succ] at hq
      dsimp [v] at eq'
      omega
    · exact Fin.ext he
    · have hq := Nat.mul_le_mul_left n (Nat.succ_le_of_lt lt)
      rw [Nat.mul_succ] at hq
      dsimp [v] at eq'
      omega
  · intro q
    have vx : v q % n = x.val := by simp [v, Nat.mod_eq_of_lt x.isLt]
    have vv : v q = 2*(v q/2) ∨ v q = 2*(v q/2)+1 := by omega
    rcases vv with he | he
    · left
      apply Fin.ext
      change x.val = (2*(v q/2))%n
      exact vx.symm.trans (congrArg (· % n) he)
    · right
      apply Fin.ext
      rw [finRotate_apply]
      change x.val = ((2*(v q/2))%n + (1 : Fin n).val)%n
      rw [show (1 : Fin n).val = 1 by change 1%n = 1; exact Nat.mod_eq_of_lt (by omega), Nat.mod_add_mod]
      exact vx.symm.trans (congrArg (· % n) he)

def schedule (adapt : Bool) (i : Nat) (p : Tape) : Nat :=
  if adapt then p.count (some false) else i

def decision (e : Nat) (p : Tape) : Bool :=
  decide (e < p.count (some true))

theorem induction_metric {n m e z} [NeZero n] (hn : 3 ≤ n) (adapt : Bool)
    (y : Fin m → Reply) (bits : Fin m → Bool) (wanted : Prop)
    (he : (flips y bits).card ≤ e) (hz : (seen y none).card ≤ z)
    (hb0 : ¬wanted → ∀ i, bits i = false)
    (hb1 : wanted → ∃ x : Fin n, ∀ i : Fin m,
      (x = pairStart n (schedule adapt i.val ((List.ofFn y).take i.val)) ∨
        x = finRotate n (pairStart n (schedule adapt i.val ((List.ofFn y).take i.val)))) →
      bits i = true)
    (enough : if adapt then ∃ r : Nat, r + e + z ≤ m ∧ n*(e+1) ≤ 2*r
      else n*(2*e+z+1) ≤ 2*m) :
    decision e (List.ofFn y) = true ↔ wanted := by
  have dec : decision e (List.ofFn y) = true ↔ e < (seen y (some true)).card := by
    simp only [decision, decide_eq_true_eq, seen_count]
  rw [dec]
  constructor
  · intro h
    by_contra hw
    have eq : flips y bits = seen y (some true) := by
      ext i
      simp [flips,seen,hb0 hw i]
    rw [eq] at he
    exact (not_lt_of_ge he) h
  · intro hw
    by_contra! ht
    obtain ⟨x,hx⟩ := hb1 hw
    cases adapt
    · simp only [Bool.false_eq_true, if_false] at enough
      obtain ⟨f,hf,hcover⟩ := pair_cover hn enough x
      have hit (q : Fin (2*e+z+1)) : bits (f q) = true :=
        hx (f q) (hcover q)
      let bad := (seen y (some true) ∪ seen y none) ∪ flips y bits
      have sub : Set.MapsTo f (univ : Finset (Fin (2*e+z+1))) bad := by
        intro q _
        rcases hy : y (f q) with _ | (_|_)
        · simp [bad,seen,hy]
        · simp [bad,flips,hit q,hy]
        · simp [bad,seen,hy]
      have le := card_le_card_of_injOn f sub hf.injOn
      have ub := card_union_le (seen y (some true) ∪ seen y none) (flips y bits)
      have ab := card_union_le (seen y (some true)) (seen y none)
      simp only [card_univ, Fintype.card_fin] at le
      dsimp [bad] at le
      omega
    · simp only [if_true] at enough
      obtain ⟨r,hr,hnr⟩ := enough
      have hfals := seen_total y
      have hspan : r ≤ (seen y (some false)).card := by omega
      obtain ⟨want, hinj, hpair⟩ := pair_cover hn hnr x
      have pos (q : Fin (e+1)) : ∃ i : Fin m, y i = some false ∧
          ((List.ofFn y).take i.val).count (some false) = (want q).val :=
        false_slot y _ ((want q).isLt.trans_le hspan)
      let f (q : Fin (e+1)) := Classical.choose (pos q)
      have resp (q : Fin (e+1)) := (Classical.choose_spec (pos q)).1
      have dep (q : Fin (e+1)) := (Classical.choose_spec (pos q)).2
      have hfi : Function.Injective f := by
        intro a b hh
        apply hinj
        apply Fin.ext
        change f a = f b at hh
        have p : ((List.ofFn y).take (f a).val).count (some false) = (want a).val := dep a
        have q : ((List.ofFn y).take (f b).val).count (some false) = (want b).val := dep b
        rw [hh,q] at p
        exact p.symm
      have sub : Set.MapsTo f (univ : Finset (Fin (e+1))) (flips y bits) := by
        intro q _
        have hdep : ((List.ofFn y).take (f q).val).count (some false) = (want q).val := dep q
        have hbit : bits (f q) = true := hx (f q) (by
          dsimp [schedule]
          rw [hdep]
          exact hpair q)
        have reply : y (f q) = some false := resp q
        simp [flips, hbit, reply]
      have le := card_le_card_of_injOn f sub hfi.injOn
      simp only [card_univ, Fintype.card_fin] at le
      omega

end
end PEqualNP.Outside.L_pcx_525_aux


namespace PEqualNP.Outside.L_pcx_525_aux

open Finset
open scoped BigOperators
noncomputable section
open scoped Classical

theorem sparse_queries {n r e : Nat} (short : 2*r < n*(e+1))
    (delta : Fin n → Fin r → Prop)
    (perQuery : ∀ i, (univ.filter (fun x => delta x i)).card ≤ 2) :
    ∃ x, (univ.filter (delta x)).card ≤ e := by
  by_contra! big
  have count {k : Nat} (p : Fin k → Prop) :
      (univ.filter p).card = ∑ j : Fin k, if p j then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  have h :=
    calc n*(e+1) = ∑ _x : Fin n, (e+1) := by simp
      _ ≤ ∑ x : Fin n, (univ.filter (delta x)).card := sum_le_sum fun x _ => big x
      _ = ∑ i : Fin r, (univ.filter (fun x => delta x i)).card := by
        simp_rw [count]
        exact Finset.sum_comm
      _ ≤ ∑ _i : Fin r, 2 := sum_le_sum fun i _ => perQuery i
      _ = 2*r := by simp [Nat.mul_comm]
  omega

theorem fixed_ambiguity {m e z} (b0 b1 : Fin m → Bool)
    (short : (univ.filter (fun i => b0 i ≠ b1 i)).card ≤ 2*e+z) :
    ∃ y : Fin m → Reply, (seen y none).card ≤ z ∧
      (flips y b0).card ≤ e ∧ (flips y b1).card ≤ e := by
  let D := univ.filter (fun i => b0 i ≠ b1 i)
  obtain ⟨Z,hZ,hZc⟩ := exists_subset_card_eq (s := D) (Nat.min_le_right z D.card)
  let R := D \ Z
  have hR : R.card ≤ 2*e := by
    change D.card ≤ 2*e+z at short
    dsimp [R]
    rw [card_sdiff_of_subset hZ,hZc]
    omega
  obtain ⟨F,hF,hFc⟩ := exists_subset_card_eq (s := R) (Nat.min_le_right e R.card)
  let y (i : Fin m) : Reply := if i ∈ Z then none else
    if i ∈ F then some (b1 i) else some (b0 i)
  have eZ : seen y none = Z := by
    ext i
    by_cases hi : i ∈ Z <;> by_cases hf : i ∈ F <;> simp [seen,y,hi,hf]
  have e0 : flips y b0 ⊆ F := by
    intro i hi
    by_contra hf
    have h := (mem_filter.mp hi).2
    by_cases hz : i ∈ Z
    · simp [y,hz] at h
    · cases hb : b0 i <;> simp [y,hz,hf,hb] at h
  have e1 : flips y b1 ⊆ R \ F := by
    intro i hi
    have h := (mem_filter.mp hi).2
    have hz : i ∉ Z := by
      intro hz
      simp [y,hz] at h
    have hf : i ∉ F := by
      intro hf
      cases hb : b1 i <;> simp [y,hz,hf,hb] at h
    have hd : i ∈ D := by
      change i ∈ univ.filter _
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro he
      cases hb : b1 i <;> simp [y,hz,hf,he,hb] at h
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hd,hz⟩,hf⟩
  refine ⟨y, by rw [eZ,hZc]; exact Nat.min_le_left ..,
    (card_le_card e0).trans (by rw [hFc]; exact Nat.min_le_left ..), ?_⟩
  apply (card_le_card e1).trans
  rw [card_sdiff_of_subset hF,hFc]
  omega

def trace (act : Nat → Tape → Reply) : Nat → Tape
  | 0 => []
  | k+1 => let t := trace act k; t ++ [act k t]

def sampled {m : Nat} (act : Nat → Tape → Reply) (i : Fin m) : Reply :=
  act i.val (trace act i.val)

theorem trace_take {m : Nat} (act : Nat → Tape → Reply) {k : Nat} (hk : k ≤ m) :
    (List.ofFn (sampled (m := m) act)).take k = trace act k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < (List.ofFn (sampled (m := m) act)).length := by simpa using hk
    rw [List.take_succ_eq_append_getElem hlt, ih (by omega), trace, List.getElem_ofFn]
    rfl

theorem trace_eq_before (act A : Nat → Tape → Reply) {r : Nat}
    (same : ∀ i < r, ∀ w, act i w = A i w) :
    ∀ k ≤ r, trace act k = trace A k := by
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro hk
    simp only [trace, ih (by omega : k ≤ r), same k (by omega : k < r)]

theorem adaptive_ambiguity {n m e z : Nat} (r : Nat)
    (hr : r = m - (e+z)) (short : 2*r < n*(e+1))
    (base : Nat → Tape → Bool) (single : Fin n → Nat → Tape → Bool)
    (perQuery : ∀ i w, (univ.filter (fun x => single x i w ≠ base i w)).card ≤ 2) :
    ∃ x : Fin n, ∃ y : Fin m → Reply, (seen y none).card ≤ z ∧
      (flips y (fun i => base i.val ((List.ofFn y).take i.val))).card ≤ e ∧
      (flips y (fun i => single x i.val ((List.ofFn y).take i.val))).card ≤ e := by
  let A (i : Nat) (w : Tape) := some (base i w)
  let delta (x : Fin n) (i : Fin r) := single x i.val (trace A i.val) ≠
    base i.val (trace A i.val)
  have capacity (i : Fin r) :
      (@Finset.filter (Fin n) (fun x => delta x i) (fun _ => Classical.propDecidable _) univ).card ≤ 2 := by
    have h := perQuery i.val (trace A i.val)
    convert h using 1
    congr 1
    ext x
    simp [delta]
  obtain ⟨x,hx⟩ := sparse_queries short delta capacity
  let last := m-z
  have hrl : r ≤ last := by omega
  have hgap : last-r ≤ e := by omega
  let act (i : Nat) (w : Tape) : Reply :=
    if i < r then A i w else if i < last then some (single x i w) else none
  have agree (k : Nat) (hk : k ≤ r) : trace act k = trace A k :=
    trace_eq_before act A (fun i hi w => by simp [act,hi]) k hk
  let y : Fin m → Reply := sampled act
  have tape (i : Fin m) : (List.ofFn y).take i.val = trace act i.val :=
    trace_take act i.isLt.le
  refine ⟨x,y,?_ ,?_ ,?_⟩
  · let tail := univ.filter (fun i : Fin m => last ≤ i.val)
    let map (i : Fin m) := i.val-last
    have hmap : Set.MapsTo map (seen y none) (range z : Finset Nat) := by
      intro i hi
      have hy := (mem_filter.mp hi).2
      have hlast : last ≤ i.val := by
        by_contra! lt
        by_cases hlo : i.val < r <;>
          simp [y, sampled, act, hlo, lt, A] at hy
      have hk := i.isLt
      exact mem_range.mpr (by dsimp [map,last] at *; omega)
    have hinj : (↑(seen y none) : Set (Fin m)).InjOn map := by
      intro a ha b hb h
      have ha' : last ≤ a.val := by
        have hy := (mem_filter.mp ha).2
        by_contra! lt
        by_cases hlo : a.val < r <;> simp [y,sampled,act,hlo,lt,A] at hy
      have hb' : last ≤ b.val := by
        have hy := (mem_filter.mp hb).2
        by_contra! lt
        by_cases hlo : b.val < r <;> simp [y,sampled,act,hlo,lt,A] at hy
      apply Fin.ext
      dsimp [map] at h
      omega
    simpa using card_le_card_of_injOn map hmap hinj
  · let gap := flips y (fun i => base i.val ((List.ofFn y).take i.val))
    have inside (i : Fin m) (hi : i ∈ gap) : r ≤ i.val ∧ i.val < last := by
      have hy := (mem_filter.mp hi).2
      dsimp only at hy
      rw [tape] at hy
      constructor
      · by_contra! lt
        cases b : base i.val (trace act i.val) <;>
          simp [y,sampled,act,lt,A,b] at hy
      · by_contra! high
        have lt : ¬i.val < r := by omega
        simp [y,sampled,act,lt,show ¬i.val < last by omega] at hy
    let map (i : Fin m) := i.val-r
    have hmap : Set.MapsTo map gap (range e : Finset Nat) := by
      intro i hi
      have h := inside i hi
      exact mem_range.mpr (by dsimp [map]; omega)
    have hinj : (↑gap : Set (Fin m)).InjOn map := by
      intro a ha b hb h
      have pa := (inside a ha).1
      have pb := (inside b hb).1
      apply Fin.ext
      dsimp [map] at h
      omega
    simpa [gap] using card_le_card_of_injOn map hmap hinj
  · let gap := flips y (fun i => single x i.val ((List.ofFn y).take i.val))
    have inside (i : Fin m) (hi : i ∈ gap) : i.val < r := by
      have hy := (mem_filter.mp hi).2
      dsimp only at hy
      rw [tape] at hy
      by_contra! hr'
      by_cases hl : i.val < last
      · cases b : single x i.val (trace act i.val) <;>
          simp [y,sampled,act,show ¬i.val < r by omega,hl,b] at hy
      · simp [y,sampled,act,show ¬i.val < r by omega,hl] at hy
    have hcase : ∀ i ∈ gap, ∃ j ∈ univ.filter (delta x), i.val = j.val := by
      intro i hi
      have lt := inside i hi
      refine ⟨⟨i.val,lt⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      have hy := (mem_filter.mp hi).2
      dsimp only at hy
      rw [tape] at hy
      simp only [y,sampled,act,lt,ite_true,A,agree i.val lt.le] at hy
      change single x i.val (trace A i.val) ≠ base i.val (trace A i.val)
      intro eq
      change some (base i.val (trace A i.val)) = some (!(single x i.val (trace A i.val))) at hy
      cases b : base i.val (trace A i.val) <;> simp [eq,b] at hy
    let F (i : {i // i ∈ gap}) : {j // j ∈ univ.filter (delta x)} :=
      ⟨Classical.choose (hcase i.val i.property), (Classical.choose_spec (hcase i.val i.property)).1⟩
    have hF : Function.Injective F := by
      intro a b h
      apply Subtype.ext
      apply Fin.ext
      have ha := (Classical.choose_spec (hcase a.val a.property)).2
      have hb := (Classical.choose_spec (hcase b.val b.property)).2
      exact ha.trans ((congrArg (fun v => v.val.val) h).trans hb.symm)
    have le := Fintype.card_le_of_injective F hF
    simp only [Fintype.card_coe] at le
    apply le.trans
    convert hx using 1
    congr 1
    ext j
    simp

end
end PEqualNP.Outside.L_pcx_525_aux


namespace PEqualNP.Outside.L_pcx_525_aux

open Finset
open scoped BigOperators
noncomputable section
open scoped Classical

def enough (n e z m : Nat) (adapt : Bool) : Prop :=
  if adapt then ∃ r : Nat, r + e + z ≤ m ∧ n*(e+1) ≤ 2*r
  else n*(2*e+z+1) ≤ 2*m

def bits {n m} (adapt : Bool) (ask : Nat → Tape → Finset (E n))
    (X : Finset (E n)) (y : Fin m → Reply) (i : Fin m) : Bool :=
  queryBit (ask i.val (if adapt then (List.ofFn y).take i.val else [])) X

def works {n} (e z m : Nat) (adapt : Bool) (S : Finset (E n)) : Prop :=
  ∃ (ask : Nat → Tape → Finset (E n)) (answer : Tape → Bool),
  ∀ X ⊆ data n, ∀ y : Fin m → Reply,
    (seen y none).card ≤ z →
    (flips y (bits adapt ask X y)).card ≤ e →
    (answer (List.ofFn y) = true ↔ (X ∩ S).Nonempty)

theorem sufficient {n e z m} [NeZero n] (hn : 3 ≤ n) (adapt : Bool)
    (S : Finset (E n)) (hS : S ⊆ data n) (h : enough n e z m adapt) :
    works e z m adapt S := by
  let ask (i : Nat) (w : Tape) := pairAsk S (pairStart n (schedule adapt i w))
  refine ⟨ask,decision e,?_⟩
  intro X hX y hz he
  apply induction_metric hn adapt y (bits adapt ask X y) _ he hz _ _ h
  · intro no i
    simp only [bits,queryBit, decide_eq_false_iff_not]
    intro hp
    have hpair := (pair_iff hn X S hX hS _).1 hp
    obtain ⟨u,hu,_⟩ := hpair
    exact no ⟨u,hu⟩
  · rintro ⟨u,hu⟩
    refine ⟨u.1, fun i hp => ?_⟩
    simp only [bits, queryBit, decide_eq_true_eq]
    have hs : schedule adapt i.val (if adapt then (List.ofFn y).take i.val else []) =
        schedule adapt i.val ((List.ofFn y).take i.val) := by cases adapt <;> rfl
    simp only [ask, hs]
    exact (pair_iff hn X S hX hS _).2 ⟨u,hu,hp⟩

theorem necessary {n e z m} [NeZero n] (hn : 3 ≤ n) (adapt : Bool)
    (h : works e z m adapt (data n)) : enough n e z m adapt := by
  obtain ⟨ask,answer,correct⟩ := h
  have amb (x : Fin n) (y : Fin m → Reply)
      (hz : (seen y none).card ≤ z)
      (empty : (flips y (bits adapt ask ∅ y)).card ≤ e)
      (one : (flips y (bits adapt ask (singleton x) y)).card ≤ e) : False := by
    have sub : singleton x ⊆ data n := by
      intro u hu
      have eq : u = (x, shift x) := mem_singleton.mp hu
      rw [eq]
      exact marker_data hn x
    have he := correct ∅ (empty_subset _) y hz empty
    have hs := correct (singleton x) sub y hz one
    have pos : (singleton x ∩ data n).Nonempty :=
      ⟨(x,shift x), mem_inter.mpr ⟨mem_singleton_self _, marker_data hn x⟩⟩
    simpa using he.mp (hs.mpr pos)
  cases adapt
  · simp only [enough, Bool.false_eq_true, if_false]
    by_contra! short
    let base (i : Fin m) := queryBit (ask i.val []) ∅
    let single (x : Fin n) (i : Fin m) := queryBit (ask i.val []) (singleton x)
    let delta (x : Fin n) (i : Fin m) := single x i ≠ base i
    have cap (i : Fin m) :
        (@Finset.filter (Fin n) (fun x => delta x i) (fun _ => Classical.propDecidable _) univ).card ≤ 2 := by
      have hc := query_changes_le_two hn (ask i.val [])
      convert hc using 1
      congr 1
      ext x
      simp [delta,base,single]
    obtain ⟨x,hx⟩ := sparse_queries short delta cap
    have same : univ.filter (fun i => base i ≠ single x i) =
        (@Finset.filter (Fin m) (delta x) (fun _ => Classical.propDecidable _) univ) := by
      ext i
      simp [delta, ne_comm]
    have hx' : (univ.filter (fun i => base i ≠ single x i)).card ≤ 2*e+z := by rwa [same]
    obtain ⟨y,hz,he,hs⟩ := fixed_ambiguity base (single x) hx'
    exact amb x y hz he hs
  · simp only [enough, if_true]
    by_contra! short
    let r := m-(e+z)
    have hr : 2*r < n*(e+1) := by
      by_cases b : e+z ≤ m
      · exact short r (by dsimp [r]; omega)
      · have r0 : r = 0 := by dsimp [r]; omega
        rw [r0,Nat.mul_zero]
        exact Nat.mul_pos (by omega) (by omega)
    let base (i : Nat) (w : Tape) := queryBit (ask i w) ∅
    let single (x : Fin n) (i : Nat) (w : Tape) := queryBit (ask i w) (singleton x)
    obtain ⟨x,y,hz,he,hs⟩ := adaptive_ambiguity r rfl hr base single
      (fun i w => query_changes_le_two hn (ask i w))
    exact amb x y hz he hs

end
end PEqualNP.Outside.L_pcx_525_aux


namespace PEqualNP.Outside.L_pcx_525_aux
open Finset
noncomputable section
open scoped Classical

def exactFixed (n : Nat) : Finset (E n) :=
  letI : ∀ a : Prop, Decidable a := Classical.propDecidable
  (Finset.univ : Finset (E n)).filter (fun u =>
    u.1 = u.2 ∨ u.1.val = (u.2.val + 1) % n)

def exactData (n : Nat) : Finset (E n) :=
  letI : ∀ a : Prop, Decidable a := Classical.propDecidable
  Finset.univ \ exactFixed n

def exactIntersection {n : Nat} (A B : Finset (E n)) : Finset (E n) :=
  letI : ∀ a : Prop, Decidable a := Classical.propDecidable
  A ∩ B

def exactErase {m : Nat} (y : Fin m → Reply) : Finset (Fin m) :=
  letI : ∀ a : Prop, Decidable a := Classical.propDecidable
  Finset.univ.filter (fun i => y i = none)

def exactFlip {m : Nat} (y : Fin m → Reply) (b : Fin m → Bool) : Finset (Fin m) :=
  letI : ∀ a : Prop, Decidable a := Classical.propDecidable
  Finset.univ.filter (fun i => y i = some (!(b i)))

def exactBit {n m : Nat} (adapt : Bool) (ask : Nat → Tape → Finset (E n))
    (X : Finset (E n)) (y : Fin m → Reply) (i : Fin m) : Bool :=
  letI : ∀ a : Prop, Decidable a := Classical.propDecidable
  let pm := fun A : Finset (E n) => ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A
  decide (pm ((exactFixed n ∪ X) ∩ ask i.val (if adapt then (List.ofFn y).take i.val else [])))

def exactWorks {n : Nat} (e z m : Nat) (adapt : Bool) (S : Finset (E n)) : Prop :=
  ∃ (ask : Nat → Tape → Finset (E n)) (answer : Tape → Bool),
  ∀ X ⊆ exactData n, ∀ y : Fin m → Reply,
    (exactErase y).card ≤ z →
    (exactFlip y (exactBit adapt ask X y)).card ≤ e →
    (answer (List.ofFn y) = true ↔ (exactIntersection X S).Nonempty)

def exactEnough (n e z m : Nat) (adapt : Bool) : Prop :=
  letI : ∀ a : Prop, Decidable a := Classical.propDecidable
  if adapt then ∃ r : Nat, r + e + z ≤ m ∧ n*(e+1) ≤ 2*r
  else n*(2*e+z+1) ≤ 2*m

theorem exact_fixed_eq (n : Nat) : exactFixed n = fixed n := by
  ext u
  simp [exactFixed,fixed]

theorem exact_data_eq (n : Nat) : exactData n = data n := by
  ext u
  simp [exactData,data,exact_fixed_eq]

theorem exact_int_eq {n} (A B : Finset (E n)) : exactIntersection A B = A ∩ B := by
  ext u
  simp [exactIntersection]

theorem exact_erase_eq {m} (y : Fin m → Reply) : exactErase y = seen y none := by
  ext i
  simp [exactErase,seen]

theorem exact_flip_eq {m} (y : Fin m → Reply) (b : Fin m → Bool) : exactFlip y b = flips y b := by
  ext i
  simp [exactFlip,flips]

theorem exact_bit_eq {n m} (adapt : Bool) (ask : Nat → Tape → Finset (E n))
    (X : Finset (E n)) (y : Fin m → Reply) : exactBit adapt ask X y = bits adapt ask X y := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [exactBit,bits,queryBit,decide_eq_true_eq]
  cases adapt <;> simp only [Bool.false_eq_true, ite_false, ite_true, exact_fixed_eq]
  all_goals unfold pm
  all_goals
    apply exists_congr
    intro p
    simp only [mem_inter,mem_union]

theorem exact_works_eq {n} (e z m : Nat) (adapt : Bool) (S : Finset (E n)) :
    exactWorks e z m adapt S ↔ works e z m adapt S := by
  simp only [exactWorks,works,exact_data_eq,exact_erase_eq,exact_flip_eq,exact_bit_eq,exact_int_eq]

theorem exact_enough_eq (n e z m : Nat) (adapt : Bool) :
    exactEnough n e z m adapt = enough n e z m adapt := by
  cases adapt <;> simp [exactEnough,enough]

end
end PEqualNP.Outside.L_pcx_525_aux

open PEqualNP.Outside.L_pcx_525_aux in
theorem PEqualNP.Outside.L_pcx_525 : (letI : ∀ a : Prop, Decidable a := Classical.propDecidable
∀ (n e z m : Nat) (adapt : Bool), 3 ≤ n →
  let E := Fin n × Fin n
  let F := (Finset.univ : Finset E).filter (fun u =>
    u.1 = u.2 ∨ u.1.val = (u.2.val + 1) % n)
  let D := Finset.univ \ F
  let pm := fun A : Finset E => ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A
  let works := fun S : Finset E =>
    ∃ (ask : Nat → List (Option Bool) → Finset E) (answer : List (Option Bool) → Bool),
      ∀ X ⊆ D, ∀ y : Fin m → Option Bool,
        let w := List.ofFn y
        let bit := fun i : Fin m =>
          decide (pm ((F ∪ X) ∩ ask i.val (if adapt then w.take i.val else [])))
        (Finset.univ.filter (fun i : Fin m => y i = none)).card ≤ z →
        (Finset.univ.filter (fun i : Fin m => y i = some (!(bit i)))).card ≤ e →
        (answer w = true ↔ (X ∩ S).Nonempty)
  let enough := if adapt then ∃ r : Nat, r + e + z ≤ m ∧ n*(e+1) ≤ 2*r
    else n*(2*e+z+1) ≤ 2*m
  (works D ↔ enough) ∧ (enough → ∀ S ⊆ D, works S)) := by
  intro n e z m adapt hn
  letI : NeZero n := ⟨by omega⟩
  change (exactWorks e z m adapt (exactData n) ↔ exactEnough n e z m adapt) ∧
    (exactEnough n e z m adapt → ∀ S ⊆ exactData n, exactWorks e z m adapt S)
  simp only [exact_works_eq, exact_data_eq, exact_enough_eq]
  exact ⟨⟨necessary hn adapt, sufficient hn adapt _ (fun _ h => h)⟩,
    fun h S hS => sufficient hn adapt S hS h⟩
