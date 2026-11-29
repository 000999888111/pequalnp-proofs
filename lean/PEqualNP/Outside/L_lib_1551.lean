import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1551

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open Finset
open scoped BigOperators

noncomputable section

def bit {n : Nat} (i : Fin n) (x : Finset (Fin n)) : Bool :=
  @decide (i ∈ x) (Classical.propDecidable _)

def neg {n : Nat} (i : Fin n) (x : Finset (Fin n)) : Bool := !(bit i x)

def seeds {n : Nat} (S : Finset (Fin n)) : List (Finset (Fin n) → Bool) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ((({fun _ => false, fun _ => true} : Finset (Finset (Fin n) → Bool)) ∪
    Finset.univ.image bit) ∪ S.image neg).toList

lemma mem_seeds {n : Nat} {S : Finset (Fin n)} {g : Finset (Fin n) → Bool} :
    g ∈ seeds S ↔ g = (fun _ => false) ∨ g = (fun _ => true) ∨
      (∃ i, bit i = g) ∨ ∃ i ∈ S, neg i = g := by
  classical
  simp only [seeds, mem_toList, mem_union, mem_insert, mem_singleton, mem_image,
    mem_univ, true_and]
  tauto

lemma bit_true {n : Nat} {i : Fin n} {x : Finset (Fin n)} :
    bit i x = true ↔ i ∈ x := by
  simp [bit]

lemma neg_true {n : Nat} {i : Fin n} {x : Finset (Fin n)} :
    neg i x = true ↔ i ∉ x := by
  simp [neg, bit]

abbrev Input (n : Nat) := List (Finset (Fin n) → Bool)

def sample {n : Nat} (L : Input n) (x : Finset (Fin n)) : List Bool :=
  L.map (fun g => g x)

def Good {n : Nat} (L : Input n) (C : Circuit) : Prop :=
  Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧ C.output < L.length + C.size

def Has {n : Nat} (L : Input n) (C : Circuit) (f : Finset (Fin n) → Bool) : Prop :=
  ∃ j < L.length + C.size, ∀ x, (C.wires (sample L x)).getD j false = f x

def Push {n : Nat} (L : Input n) (f : Finset (Fin n) → Bool) : Prop :=
  ∀ C, Good L C → ∃ D, Good L D ∧ C.gates <+: D.gates ∧ Has L D f

lemma fold_len (gs : List Gate) (v : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) v).length =
      v.length + gs.length := by
  induction gs generalizing v with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons, ih]; simp; omega

lemma fold_prefix (gs : List Gate) (v : List Bool) :
    v <+: gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) v := by
  induction gs generalizing v with
  | nil => exact (List.prefix_iff_exists_append_eq.mpr ⟨[], by simp⟩)
  | cons g gs ih => exact (List.prefix_append v _).trans (ih _)

lemma has_mono {n : Nat} {L : Input n} {C D : Circuit}
    (h : C.gates <+: D.gates) {f} (hf : Has L C f) : Has L D f := by
  obtain ⟨gs, hg⟩ := List.prefix_iff_exists_append_eq.mp h
  obtain ⟨j, hj, he⟩ := hf
  refine ⟨j, ?_, fun x => ?_⟩
  · simp only [Circuit.size, ← hg, List.length_append] at *
    omega
  · have hlen : j < (C.wires (sample L x)).length := by
      simpa only [Circuit.wires, Circuit.size, fold_len, sample, List.length_map] using hj
    have hp : C.wires (sample L x) <+: D.wires (sample L x) := by
      simp only [Circuit.wires, ← hg, List.foldl_append]
      exact fold_prefix _ _
    obtain ⟨t, ht⟩ := List.prefix_iff_exists_append_eq.mp hp
    rw [← ht, List.getD_append _ _ _ _ hlen, he]

lemma has_input {n : Nat} (L : Input n) (C : Circuit) (j : Nat) (hj : j < L.length) :
    Has L C L[j] := by
  refine ⟨j, by omega, fun x => ?_⟩
  have hp : sample L x <+: C.wires (sample L x) := fold_prefix _ _
  obtain ⟨t, ht⟩ := List.prefix_iff_exists_append_eq.mp hp
  have hl : j < (sample L x).length := by simpa [sample]
  rw [← ht, List.getD_append _ _ _ _ hl, List.getD_eq_getElem _ _ hl]
  simp [sample]

lemma push_input {n : Nat} (L : Input n) (j : Nat) (hj : j < L.length) :
    Push L L[j] :=
  fun C h => ⟨C, h, (List.prefix_iff_exists_append_eq.mpr ⟨[], by simp⟩), has_input L C j hj⟩

lemma push_mem {n : Nat} {L : Input n} {f} (hf : f ∈ L) : Push L f := by
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hf
  rw [← e]
  exact push_input L j hj

lemma extend_gate {n : Nat} {L : Input n} {C : Circuit}
    (hc : Good L C) {f g} (hf : Has L C f) (hg : Has L C g) (a : Bool) :
    ∃ D, Good L D ∧ C.gates <+: D.gates ∧
      Has L D (fun x => if a then f x && g x else f x || g x) := by
  obtain ⟨j, hj, ej⟩ := hf
  obtain ⟨k, hk, ek⟩ := hg
  let G : Gate := ⟨if a then .and else .or, [j, k]⟩
  let D : Circuit := ⟨C.gates ++ [G], C.output⟩
  have hd : D.size = C.size + 1 := by simp [D, Circuit.size]
  refine ⟨D, ⟨?_, ?_, ?_⟩, List.prefix_append _ _, L.length + C.size, ?_, ?_⟩
  · intro u hu
    simp only [D, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact hc.1 _ hu
    · cases a <;> simp [G]
  · intro t ht r hr
    change t < (C.gates ++ [G]).length at ht
    by_cases h : t < C.gates.length
    · apply hc.2.1 t h r
      simpa only [NestedCover.gateAt, D, List.getD_append _ _ _ _ h] using hr
    · have te : t = C.gates.length := by simp at ht; omega
      subst t
      simp [NestedCover.gateAt, D, List.getD_append_right, G] at hr
      change j < L.length + C.gates.length at hj
      change k < L.length + C.gates.length at hk
      rcases hr with rfl | rfl <;> assumption
  · rw [hd]
    exact Nat.lt_succ_of_lt hc.2.2
  · omega
  · intro x
    have hl : (C.wires (sample L x)).length = L.length + C.size := by
      simp only [Circuit.wires, fold_len, sample, Circuit.size, List.length_map]
    change ((C.gates ++ [G]).foldl _ (sample L x)).getD _ _ = _
    rw [List.foldl_append]
    change (C.wires (sample L x) ++
      [G.op.eval (G.inputs.map fun i => (C.wires (sample L x)).getD i false)]).getD
        (L.length + C.size) false = _
    rw [← hl, List.getD_append_right _ _ _ _ (le_refl _)]
    simp only [Nat.sub_self, List.getD_cons_zero, G, List.map_cons, List.map_nil, ej, ek]
    cases a <;> cases f x <;> cases g x <;> rfl

lemma push_gate {n : Nat} {L : Input n} {f g} (hf : Push L f) (hg : Push L g)
    (a : Bool) : Push L fun x => if a then f x && g x else f x || g x := by
  intro C hc
  obtain ⟨D, hd, cd, df⟩ := hf C hc
  obtain ⟨E, he, de, eg⟩ := hg D hd
  obtain ⟨F, hF, ef, hfg⟩ := extend_gate he (has_mono de df) eg a
  exact ⟨F, hF, cd.trans (de.trans ef), hfg⟩

lemma push_all {n : Nat} {L : Input n} (ht : (fun _ => true) ∈ L)
    (fs : List (Finset (Fin n) → Bool)) (h : ∀ f ∈ fs, Push L f) :
    Push L (fun x => fs.all (fun f => f x)) := by
  induction fs with
  | nil => exact push_mem ht
  | cons f fs ih =>
    exact push_gate (h f (by simp))
      (ih (fun g hg => h g (by simp [hg]))) true

lemma push_any {n : Nat} {L : Input n} (ht : (fun _ => false) ∈ L)
    (fs : List (Finset (Fin n) → Bool)) (h : ∀ f ∈ fs, Push L f) :
    Push L (fun x => fs.any (fun f => f x)) := by
  induction fs with
  | nil => exact push_mem ht
  | cons f fs ih =>
    exact push_gate (h f (by simp))
      (ih (fun g hg => h g (by simp [hg]))) false

lemma fold_mono (gs : List Gate)
    (h : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) (u v : List Bool)
    (hl : u.length = v.length) (hv : ∀ j, u.getD j false ≤ v.getD j false) :
    ∀ j, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) u).getD j false ≤
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) v).getD j false := by
  induction gs generalizing u v with
  | nil => exact hv
  | cons g gs ih =>
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun g hg => h g (by simp [hg])) _ _ (by simpa using hl)
    intro j
    by_cases hj : j < u.length
    · rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ (hl ▸ hj)]
      exact hv j
    · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega), hl]
      by_cases he : j = v.length
      · simp only [he, Nat.sub_self, List.getD_cons_zero, Bool.le_iff_imp]
        rcases h g (by simp) with ho | ho
        · simp only [ho, GateOp.eval, List.all_eq_true, List.mem_map, forall_exists_index,
            and_imp, forall_apply_eq_imp_iff₂, id_eq]
          exact fun hp i hi => Bool.le_iff_imp.mp (hv i) (hp i hi)
        · simp only [ho, GateOp.eval, List.any_eq_true, List.mem_map, exists_exists_and_eq_and, id_eq]
          exact fun ⟨i, hi, hp⟩ => ⟨i, hi, Bool.le_iff_imp.mp (hv i) hp⟩
      · rw [List.getD_eq_default, List.getD_eq_default] <;> simp <;> omega

lemma wire_mono {n : Nat} {L : Input n} {C : Circuit} (hc : Monotone2 C)
    {x y : Finset (Fin n)} (h : ∀ g ∈ L, g x ≤ g y) (j : Nat) :
    (C.wires (sample L x)).getD j false ≤ (C.wires (sample L y)).getD j false := by
  apply fold_mono C.gates (fun g hg => by simpa using (hc g hg).1)
    _ _ (by simp [sample]) _ j
  intro t
  by_cases ht : t < L.length
  · have hx : t < (sample L x).length := by simpa [sample]
    have hy : t < (sample L y).length := by simpa [sample]
    rw [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy]
    simpa only [sample, List.getElem_map] using h L[t] (List.getElem_mem ht)
  · rw [List.getD_eq_default, List.getD_eq_default] <;> simp [sample, Nat.le_of_not_lt ht]

def Survives {n m : Nat} (row : Fin m → Finset (Fin n)) : Prop :=
  ∀ lost : Finset (Fin m), lost.card ≤ 3 → ∀ i : Fin n,
    ∃ u ∉ lost, ∃ v ∉ lost, i ∉ row u ∧ row v = insert i (row u)

def Keeps {n m : Nat} (row : Fin m → Finset (Fin n)) : Prop :=
  ∀ (lost : Finset (Fin m)), lost.card ≤ 3 → ∀ (S : Finset (Fin n)) (p : Nat),
    (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (seeds S).length C ∧
      C.output < (seeds S).length + C.size ∧ C.size ≤ p ∧
      ∀ i : Fin n, ∃ j < (seeds S).length + C.size, ∀ k : Fin m, k ∉ lost →
        (C.wires (sample (seeds S) (row k))).getD j false = neg i (row k)) ↔ S = univ

lemma start_good {n : Nat} (S : Finset (Fin n)) : Good (seeds S) ⟨[], 0⟩ := by
  have hm : (fun _ => false) ∈ seeds S := mem_seeds.mpr (Or.inl rfl)
  exact ⟨by simp [Monotone2], by simp [NestedCover.ReadsBack],
    by simpa [Circuit.size] using List.length_pos_of_mem hm⟩

lemma keeps_of_survives {n m : Nat} {row : Fin m → Finset (Fin n)}
    (h : Survives row) : Keeps row := by
  classical
  intro lost hl S p
  constructor
  · rintro ⟨C, hc, _, _, _, hw⟩
    apply eq_univ_of_forall
    intro i
    by_contra hi
    obtain ⟨u, hu, v, hv, hiu, e⟩ := h lost hl i
    obtain ⟨j, _, hj⟩ := hw i
    have hm := wire_mono hc (L := seeds S) (x := row u) (y := row v) (j := j) (by
      intro g hg
      rcases mem_seeds.mp hg with rfl | rfl | ⟨t, rfl⟩ | ⟨t, ht, rfl⟩
      · rfl
      · rfl
      · exact Bool.le_iff_imp.mpr fun hp =>
          bit_true.mpr (e ▸ mem_insert_of_mem (bit_true.mp hp))
      · have hne : t ≠ i := fun q => hi (q ▸ ht)
        exact Bool.le_iff_imp.mpr fun hp => neg_true.mpr (by
          simp [e, hne, neg_true.mp hp]))
    rw [hj _ hu, hj _ hv, neg_true.mpr hiu] at hm
    have hf : neg i (row v) = false := by
      cases he : neg i (row v)
      · rfl
      · exact ((neg_true.mp he) (by simp [e])).elim
    rw [hf] at hm
    cases Bool.le_iff_imp.mp hm rfl
  · intro hS
    let C : Circuit := ⟨[], 0⟩
    obtain ⟨hc, hr, ho⟩ := start_good S
    refine ⟨C, hc, hr, ho, by simp [C, Circuit.size], fun i => ?_⟩
    have hm : neg i ∈ seeds S := mem_seeds.mpr (Or.inr (Or.inr (Or.inr ⟨i, by simp [hS], rfl⟩)))
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
    obtain ⟨k, hk, he⟩ := has_input (seeds S) C j hj
    exact ⟨k, hk, fun t _ => (he (row t)).trans (congrFun e (row t))⟩

lemma survives_of_keeps {n m : Nat} {row : Fin m → Finset (Fin n)}
    (h : Keeps row) : Survives row := by
  classical
  intro lost hl i
  by_contra hflip
  let S : Finset (Fin n) := univ.erase i
  let L := seeds S
  let pos := (univ : Finset (Fin m)).filter (fun k => k ∉ lost ∧ i ∉ row k)
  let clause := fun k : Fin m => L.filter (fun g => g (row k))
  let fs := pos.toList.map (fun k => fun x => (clause k).all (fun g => g x))
  have ht : (fun _ => true) ∈ L := mem_seeds.mpr (Or.inr (Or.inl rfl))
  have hf : (fun _ => false) ∈ L := mem_seeds.mpr (Or.inl rfl)
  have hp : Push L (fun x => fs.any (fun f => f x)) := by
    apply push_any hf
    intro f hm
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
    apply push_all ht
    intro g hg
    exact push_mem (List.mem_filter.mp hg).1
  let C₀ : Circuit := ⟨[], 0⟩
  obtain ⟨C, ⟨hc, hr, ho⟩, _, j, hj, he⟩ := hp C₀ (start_good S)
  have heq (v : Fin m) (hv : v ∉ lost) : fs.any (fun f => f (row v)) = neg i (row v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [neg_true, List.any_eq_true, fs, List.mem_map, mem_toList,
      pos, mem_filter, mem_univ, true_and, List.all_eq_true, clause, List.mem_filter]
    constructor
    · rintro ⟨f, ⟨u, hu, rfl⟩, hle⟩ hiv
      obtain ⟨hu, hiu⟩ := hu
      simp only [List.all_eq_true, List.mem_filter] at hle
      apply hflip
      refine ⟨u, hu, v, hv, hiu, ?_⟩
      ext t
      by_cases hti : t = i
      · subst t
        simp [hiv]
      · simp only [mem_insert, hti, false_or]
        constructor
        · intro ht
          by_contra htu
          have hn : neg t ∈ L := mem_seeds.mpr
            (Or.inr (Or.inr (Or.inr ⟨t, by simp [S, hti], rfl⟩)))
          exact (neg_true.mp (hle _ ⟨hn, neg_true.mpr htu⟩)) ht
        · intro ht
          have hb : bit t ∈ L := mem_seeds.mpr (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩)))
          exact bit_true.mp (hle _ ⟨hb, bit_true.mpr ht⟩)
    · intro hv'
      exact ⟨_, ⟨v, ⟨hv, hv'⟩, rfl⟩, by
        simp only [List.all_eq_true, List.mem_filter]
        exact fun g hg => hg.2⟩
  have hh : S = univ := (h lost hl S C.size).mp ⟨C, hc, hr, ho, le_rfl, fun t => by
    by_cases hti : t = i
    · subst t
      exact ⟨j, hj, fun k hk => (he _).trans (heq k hk)⟩
    · have hm : neg t ∈ L := mem_seeds.mpr
        (Or.inr (Or.inr (Or.inr ⟨t, by simp [S, hti], rfl⟩)))
      obtain ⟨a, ha, ea⟩ := List.getElem_of_mem hm
      obtain ⟨q, hq, eq⟩ := has_input L C a ha
      exact ⟨q, hq, fun k _ => (eq _).trans (congrFun ea (row k))⟩⟩
  have hi : i ∈ S := by rw [hh]; simp
  simpa [S] using hi


section Weights

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Weight (α : Type*) := Finset α → Nat

def mass (w : Weight α) : Nat := ∑ x, w x

def edgeMass (w : Weight α) (i : α) : Nat :=
  ∑ x ∈ (univ : Finset (Finset α)) with i ∉ x, min (w x) (w (insert i x))

def sortBit (w : Weight α) (i : α) (x : Finset α) : Nat :=
  if i ∈ x then min (w (x.erase i)) (w x) else max (w x) (w (insert i x))

lemma sorted_pair (w : Weight α) {i : α} {x : Finset α} (hx : i ∉ x) :
    sortBit w i x = max (w x) (w (insert i x)) ∧
    sortBit w i (insert i x) = min (w x) (w (insert i x)) := by
  simp [sortBit, hx, erase_insert hx]

lemma split_sum (i : α) (p : Finset α → Prop) [DecidablePred p]
    (hp : ∀ x, i ∉ x → (p (insert i x) ↔ p x)) (f : Finset α → Nat) :
    (∑ x ∈ (univ : Finset (Finset α)) with p x, f x) =
      ∑ x ∈ (univ : Finset (Finset α)) with p x ∧ i ∉ x, (f x + f (insert i x)) := by
  have hs := sum_filter_add_sum_filter_not
    ((univ : Finset (Finset α)).filter p) (fun x => i ∈ x) f
  simp only [filter_filter] at hs
  rw [← hs, sum_add_distrib, Nat.add_comm]
  congr 1
  symm
  apply sum_bij (fun x _ => insert i x)
  · intro x hx
    obtain ⟨hx, hi⟩ := (mem_filter.mp hx).2
    simp [(hp x hi).mpr hx]
  · intro x hx y hy e
    have hxi := (mem_filter.mp hx).2.2
    have hyi := (mem_filter.mp hy).2.2
    simpa [erase_insert hxi, erase_insert hyi] using congrArg (fun z : Finset α => z.erase i) e
  · intro x hx
    obtain ⟨hpx, hi⟩ := (mem_filter.mp hx).2
    refine ⟨x.erase i, ?_, insert_erase hi⟩
    have he := notMem_erase i x
    exact mem_filter.mpr ⟨mem_univ _, (hp _ he).mp (by rwa [insert_erase hi]), he⟩
  · intro x hx
    rfl

lemma split_all (i : α) (f : Finset α → Nat) :
    (∑ x, f x) = ∑ x ∈ (univ : Finset (Finset α)) with i ∉ x, (f x + f (insert i x)) := by
  simpa using split_sum i (fun _ => True) (fun _ _ => Iff.rfl) f

lemma sort_mass (w : Weight α) (i : α) : mass (sortBit w i) = mass w := by
  unfold mass
  rw [split_all i, split_all i w]
  apply sum_congr rfl
  intro x hx
  obtain ⟨h₁, h₂⟩ := sorted_pair w (mem_filter.mp hx).2
  rw [h₁, h₂]
  omega

lemma min_sort (a b c d : Nat) :
    min a c + min b d ≤ min (max a b) (max c d) + min (min a b) (min c d) := by
  omega

lemma sort_edges (w : Weight α) (i j : α) : edgeMass w j ≤ edgeMass (sortBit w i) j := by
  classical
  by_cases h : i = j
  · subst j
    apply le_of_eq
    unfold edgeMass
    apply sum_congr rfl
    intro x hx
    obtain ⟨h₁, h₂⟩ := sorted_pair w (mem_filter.mp hx).2
    rw [h₁, h₂, min_eq_right (le_trans (min_le_left _ _) (le_max_left _ _))]
  · have hp (x : Finset α) (_ : i ∉ x) : j ∉ insert i x ↔ j ∉ x := by
      simp [Ne.symm h]
    unfold edgeMass
    rw [split_sum i _ hp (fun x => min (w x) (w (insert j x))),
      split_sum i _ hp (fun x => min (sortBit w i x) (sortBit w i (insert j x)))]
    apply sum_le_sum
    intro x hx
    obtain ⟨hj, hi⟩ := (mem_filter.mp hx).2
    have hi' : i ∉ insert j x := by simp [h, hi]
    obtain ⟨h₁, h₂⟩ := sorted_pair w hi
    obtain ⟨h₃, h₄⟩ := sorted_pair w hi'
    rw [h₁, h₂, h₃, insert_comm j i x, h₄]
    exact min_sort _ _ _ _

def energy (w : Weight α) : Nat := ∑ x, w x * x.card

lemma sort_energy (w : Weight α) {i : α} {x : Finset α} (hi : i ∈ x)
    (hw : w (x.erase i) < w x) : energy (sortBit w i) < energy w := by
  unfold energy
  rw [split_all i, split_all i (fun t => w t * t.card)]
  have hp (t : Finset α) (ht : t ∈ (univ : Finset (Finset α)).filter (fun t => i ∉ t)) :
      sortBit w i t * t.card + sortBit w i (insert i t) * (insert i t).card
        + (w (insert i t) - w t) = w t * t.card + w (insert i t) * (insert i t).card := by
    have hn := (mem_filter.mp ht).2
    obtain ⟨h₁, h₂⟩ := sorted_pair w hn
    rw [h₁, h₂, card_insert_of_notMem hn]
    by_cases he : w t ≤ w (insert i t)
    · rw [max_eq_right he, min_eq_left he]
      simp only [Nat.mul_succ]
      omega
    · have he' := Nat.le_of_not_ge he
      rw [max_eq_left he', min_eq_right he']
      omega
  have he := sum_congr rfl hp
  rw [sum_add_distrib] at he
  have hs : 0 < ∑ t ∈ (univ : Finset (Finset α)) with i ∉ t, (w (insert i t) - w t) := by
    have hh : {x.erase i} ⊆ (univ : Finset (Finset α)).filter (fun t => i ∉ t) := by simp
    have hh' := sum_le_sum_of_subset (f := fun t : Finset α => w (insert i t) - w t) hh
    simp [insert_erase hi] at hh'
    omega
  omega

lemma erase_antitone (w : Weight α) (h : ∀ x i, i ∈ x → w x ≤ w (x.erase i)) :
    ∀ x y, y ⊆ x → w x ≤ w y := by
  intro x
  induction x using Finset.strongInductionOn with
  | _ x ih =>
    intro y hy
    by_cases e : y = x
    · simp [e]
    · obtain ⟨i, hi, hiy⟩ := not_subset.mp (fun hxy => e (Subset.antisymm hy hxy))
      exact (h _ _ hi).trans (ih _ (erase_ssubset hi) _ (by
        intro j hj
        exact mem_erase.mpr ⟨fun e => hiy (e ▸ hj), hy hj⟩))

lemma compress_exists (w : Weight α) :
    ∃ v : Weight α, mass v = mass w ∧ (∀ i, edgeMass w i ≤ edgeMass v i) ∧
      (∀ x y, y ⊆ x → v x ≤ v y) := by
  induction e : energy w using Nat.strong_induction_on generalizing w with
  | ind a ih =>
    by_cases h : ∀ x i, i ∈ x → w x ≤ w (x.erase i)
    · exact ⟨w, rfl, fun _ => le_rfl, erase_antitone w h⟩
    · push Not at h
      obtain ⟨x, i, hi, hw⟩ := h
      obtain ⟨v, hv, he, ha⟩ := ih _ (e ▸ sort_energy w hi hw) (sortBit w i) rfl
      exact ⟨v, hv.trans (sort_mass w i), fun j => (sort_edges w i j).trans (he j), ha⟩

def countRows {m : Nat} (row : Fin m → Finset α) : Weight α :=
  fun x => ((univ : Finset (Fin m)).filter fun k => row k = x).card

lemma row_mass {m : Nat} (row : Fin m → Finset α) : mass (countRows row) = m := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin m)))
    (t := (univ : Finset (Finset α))) (f := row) (fun k _ => mem_univ (row k))
  simpa [mass, countRows] using h.symm

lemma rows_le_of_no_flip {m : Nat} (row : Fin m → Finset α) (lost : Finset (Fin m)) (i : α)
    (h : ¬ ∃ u ∉ lost, ∃ v ∉ lost, i ∉ row u ∧ row v = insert i (row u)) :
    edgeMass (countRows row) i ≤ lost.card := by
  classical
  let low := (univ : Finset (Finset α)).filter fun x => i ∉ x
  have he := card_eq_sum_card_fiberwise (s := lost) (t := low)
    (f := fun k => (row k).erase i) (fun k _ => by simp [low])
  unfold edgeMass
  change low.sum _ ≤ lost.card
  rw [he]
  apply sum_le_sum
  intro x hx
  have hix := (mem_filter.mp hx).2
  by_cases hu : ∃ u ∉ lost, row u = x
  · obtain ⟨u, hu, eu⟩ := hu
    apply (min_le_right _ _).trans
    apply card_le_card
    intro v hv
    have ev := (mem_filter.mp hv).2
    have hl : v ∈ lost := by
      by_contra hn
      exact h ⟨u, hu, v, hn, eu ▸ hix, by rw [eu, ev]⟩
    exact mem_filter.mpr ⟨hl, by rw [ev, erase_insert hix]⟩
  · apply (min_le_left _ _).trans
    apply card_le_card
    intro u hu'
    have eu := (mem_filter.mp hu').2
    have hl : u ∈ lost := by
      by_contra hn
      exact hu ⟨u, hn, eu⟩
    exact mem_filter.mpr ⟨hl, by rw [eu, erase_eq_of_notMem hix]⟩

lemma exists_deletion {m : Nat} (row : Fin m → Finset α) (i : α) :
    ∃ lost : Finset (Fin m), lost.card = edgeMass (countRows row) i ∧
      ¬ ∃ u ∉ lost, ∃ v ∉ lost, i ∉ row u ∧ row v = insert i (row u) := by
  classical
  let w := countRows row
  let pick := fun x : Finset α => if w x ≤ w (insert i x) then x else insert i x
  let lost := (univ : Finset (Fin m)).filter fun k => row k = pick ((row k).erase i)
  let low := (univ : Finset (Finset α)).filter fun x => i ∉ x
  refine ⟨lost, ?_, ?_⟩
  · rw [card_eq_sum_card_fiberwise (s := lost) (t := low)
      (f := fun k => (row k).erase i) (fun k _ => by simp [low])]
    apply sum_congr rfl
    intro x hx
    have hi : i ∉ x := (mem_filter.mp hx).2
    have hp : (pick x).erase i = x := by
      by_cases he : w x ≤ w (insert i x)
      · simp [pick, he, erase_eq_of_notMem hi]
      · simp [pick, he, erase_insert hi]
    have hh : lost.filter (fun k => (row k).erase i = x) =
        (univ : Finset (Fin m)).filter (fun k => row k = pick x) := by
      ext k
      simp only [lost, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h, e⟩
        rwa [e] at h
      · intro e
        have hh : (row k).erase i = x := by rw [e, hp]
        exact ⟨by rwa [hh], hh⟩
    rw [hh]
    change w (pick x) = min (w x) (w (insert i x))
    by_cases h : w x ≤ w (insert i x)
    · simp [pick, h, min_eq_left h]
    · simp [pick, h, min_eq_right (Nat.le_of_not_ge h)]
  · rintro ⟨u, hu, v, hv, hi, e⟩
    by_cases h : w (row u) ≤ w (insert i (row u))
    · apply hu
      simp [lost, pick, erase_eq_of_notMem hi, h]
    · apply hv
      simp [lost, e, erase_insert hi, pick, h]

lemma survives_iff_edges {n m : Nat} (row : Fin m → Finset (Fin n)) :
    Survives row ↔ ∀ i, 4 ≤ edgeMass (countRows row) i := by
  constructor
  · intro h i
    obtain ⟨lost, e, hl⟩ := exists_deletion row i
    by_contra hh
    exact hl (h lost (by omega) i)
  · intro h lost hl i
    by_contra hh
    have := rows_le_of_no_flip row lost i hh
    have := h i
    omega

end Weights


section Lower

variable {α : Type*} [Fintype α] [DecidableEq α]

def upper (i : α) : Finset (Finset α) :=
  univ.filter (fun x => i ∈ x)

def degree (w : Weight α) (i : α) : Nat := ∑ x ∈ upper i, w x

lemma edge_degree (w : Weight α) (ha : ∀ x y, y ⊆ x → w x ≤ w y) (i : α) :
    edgeMass w i = degree w i := by
  unfold edgeMass degree upper
  apply sum_bij (fun x _ => insert i x)
  · intro x hx
    simp
  · intro x hx y hy e
    simpa [erase_insert (mem_filter.mp hx).2, erase_insert (mem_filter.mp hy).2] using
      congrArg (fun z : Finset α => z.erase i) e
  · intro x hx
    exact ⟨x.erase i, by simp, insert_erase (mem_filter.mp hx).2⟩
  · intro x hx
    exact min_eq_right (ha _ _ (subset_insert _ _))

def chip (x : Finset α) : Nat :=
  if x.card = 1 then 6 else if x.card = 2 then 3 else if x.card = 3 then 2 else 0

def charge (w : Weight α) (i : α) : Nat := ∑ x ∈ upper i, chip x * w x

def Triangle (w : Weight α) (i : α) : Prop :=
  ∃ j k, j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ 0 < w {i, j, k}

lemma triangle_large (w : Weight α) (ha : ∀ x y, y ⊆ x → w x ≤ w y)
    {x : Finset α} {i : α} (hi : i ∈ x) (hx : 3 ≤ x.card) (hw : 0 < w x) :
    Triangle w i := by
  have hh : 2 ≤ (x.erase i).card := by rw [card_erase_of_mem hi]; omega
  obtain ⟨s, hs, hc⟩ := exists_subset_card_eq hh
  obtain ⟨j, k, hjk, rfl⟩ := card_eq_two.mp hc
  have hj := mem_erase.mp (hs (show j ∈ ({j, k} : Finset α) by simp))
  have hk := mem_erase.mp (hs (show k ∈ ({j, k} : Finset α) by simp))
  exact ⟨j, k, hj.1, hk.1, Ne.symm hjk,
    hw.trans_le (ha _ _ (by simp [insert_subset_iff, hi, hj.2, hk.2]))⟩

lemma no_triangle_charge (w : Weight α) (ha : ∀ x y, y ⊆ x → w x ≤ w y)
    (i : α) (ht : ¬ Triangle w i) :
    charge w i = 3 * degree w i + 3 * w {i} := by
  unfold charge degree
  rw [Finset.mul_sum]
  have hsingle : ∑ x ∈ upper i, (if x = {i} then 3 * w x else 0) = 3 * w {i} := by
    have hmem : ({i} : Finset α) ∈ upper i := by simp [upper]
    rw [sum_eq_single (s := upper i) (f := fun x => if x = {i} then 3 * w x else 0) {i}
      (fun x _ h => if_neg h) (fun h => (h hmem).elim), if_pos rfl]
  rw [← hsingle, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have hi := (mem_filter.mp hx).2
  by_cases e : x = {i}
  · subst x
    simp [chip]
    omega
  · have hcard : 2 ≤ x.card := by
      have hs : ({i} : Finset α) ⊂ x :=
        Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hi, Ne.symm e⟩
      have hh := card_lt_card hs
      simp only [card_singleton] at hh
      omega
    by_cases hw : w x = 0
    · simp [hw, e]
    · have htwo : x.card = 2 := by
        by_contra hne
        exact ht (triangle_large w ha hi (by omega) (by omega))
      simp [chip, htwo, e]

def square (i j k : α) : Finset (Finset α) := {{i}, {i, j}, {i, k}, {i, j, k}}

lemma square_sum (w : Weight α) {i j k : α} (hj : j ≠ i) (hk : k ≠ i) (hkj : k ≠ j) :
    ∑ x ∈ square i j k, chip x * w x =
      6 * w {i} + 3 * w {i, j} + 3 * w {i, k} + 2 * w {i, j, k} := by
  have h₁ : ({i} : Finset α).card = 1 := by simp
  have h₂ : ({i, j} : Finset α).card = 2 := by simp [Ne.symm hj, card_insert_of_notMem]
  have h₃ : ({i, k} : Finset α).card = 2 := by simp [Ne.symm hk, card_insert_of_notMem]
  have h₄ : ({i, j, k} : Finset α).card = 3 := by
    simp [Ne.symm hj, Ne.symm hk, Ne.symm hkj, card_insert_of_notMem]
  have n₂₃ : ({i, j} : Finset α) ≠ {i, k} := by
    intro e
    have he : j ∈ ({i, k} : Finset α) := e ▸ (by simp : j ∈ ({i, j} : Finset α))
    simpa [hj, Ne.symm hkj] using he
  have hn {x y : Finset α} (h : x.card ≠ y.card) : x ≠ y := fun e => h (congrArg card e)
  have n₁₂ := hn (x := {i}) (y := {i,j}) (by omega)
  have n₁₃ := hn (x := {i}) (y := {i,k}) (by omega)
  have n₁₄ := hn (x := {i}) (y := {i,j,k}) (by omega)
  have n₂₄ := hn (x := {i,j}) (y := {i,j,k}) (by omega)
  have n₃₄ := hn (x := {i,k}) (y := {i,j,k}) (by omega)
  unfold square
  rw [sum_insert (by simp [n₁₂, n₁₃, n₁₄]), sum_insert (by simp [n₂₃, n₂₄]), sum_pair n₃₄]
  simp [chip, h₁, h₂, h₃, h₄, Nat.add_assoc]

lemma square_members {i j k : α} {x : Finset α} (hx : x ∈ square i j k) :
    i ∈ x ∧ x ⊆ {i, j, k} := by
  simp only [square, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp [insert_subset_iff]

lemma mem_square_of_subset {i j k : α} {x : Finset α} (hi : i ∈ x)
    (hx : x ⊆ {i, j, k}) : x ∈ square i j k := by
  have hh (t : α) : t ∈ x → t = i ∨ t = j ∨ t = k := fun ht => by simpa using hx ht
  by_cases hj : j ∈ x <;> by_cases hk : k ∈ x
  · have e : x = {i, j, k} := Subset.antisymm hx (by simp [insert_subset_iff, hi, hj, hk])
    simp [e, square]
  · have e : x = {i, j} := by
      apply Subset.antisymm _ (by simp [insert_subset_iff, hi, hj])
      intro t ht
      rcases hh t ht with rfl | rfl | rfl <;> simp_all
    simp [e, square]
  · have e : x = {i, k} := by
      apply Subset.antisymm _ (by simp [insert_subset_iff, hi, hk])
      intro t ht
      rcases hh t ht with rfl | rfl | rfl <;> simp_all
    simp [e, square]
  · have e : x = {i} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr hi)
      intro t ht
      rcases hh t ht with rfl | rfl | rfl <;> simp_all
    simp [e, square]

lemma square_lower (w : Weight α) (ha : ∀ x y, y ⊆ x → w x ≤ w y)
    {i j k : α} (hj : j ≠ i) (hk : k ≠ i) (hkj : k ≠ j) (hw : 0 < w {i, j, k}) :
    14 ≤ ∑ x ∈ square i j k, chip x * w x := by
  rw [square_sum w hj hk hkj]
  have h₁ := ha {i,j,k} {i} (by simp)
  have h₂ := ha {i,j,k} {i,j} (by simp [insert_subset_iff])
  have h₃ := ha {i,j,k} {i,k} (by simp [insert_subset_iff])
  omega

lemma singleton_positive (w : Weight α) (ha : ∀ x y, y ⊆ x → w x ≤ w y)
    {i : α} (hd : 4 ≤ degree w i) : 0 < w {i} := by
  by_contra h
  have hzero : ∀ x ∈ upper i, w x = 0 := by
    intro x hx
    have hl := ha x {i} (singleton_subset_iff.mpr (mem_filter.mp hx).2)
    omega
  have hz : degree w i = 0 := by
    unfold degree
    rw [sum_congr rfl hzero, sum_const_zero]
  omega

lemma charge_min (w : Weight α) (ha : ∀ x y, y ⊆ x → w x ≤ w y)
    {i : α} (hd : 4 ≤ degree w i) : 14 ≤ charge w i := by
  classical
  by_cases ht : Triangle w i
  · obtain ⟨j, k, hj, hk, hkj, hw⟩ := ht
    exact (square_lower w ha hj hk hkj hw).trans
      (sum_le_sum_of_subset (fun x hx => by simp [upper, (square_members hx).1]))
  · have hpos := singleton_positive w ha hd
    rw [no_triangle_charge w ha i ht]
    omega

lemma confined_square (w : Weight α) (ha : ∀ x y, y ⊆ x → w x ≤ w y)
    {i j k : α} (hj : j ≠ i) (hk : k ≠ i) (hkj : k ≠ j) (hw : 0 < w {i, j, k})
    (hc : charge w i ≤ 16) :
    ∀ x, i ∈ x → 0 < w x → x ∈ square i j k := by
  intro x hi hpos
  apply mem_square_of_subset hi
  by_contra hn
  obtain ⟨l, hl, hlout⟩ := not_subset.mp hn
  have hli : l ≠ i := by intro e; exact hlout (by simp [e])
  have hpair : 0 < w {i,l} := hpos.trans_le (ha _ _ (by simp [insert_subset_iff, hi, hl]))
  have hout : ({i,l} : Finset α) ∉ square i j k := by
    intro h
    exact hlout ((square_members h).2 (by simp))
  have hsub : insert ({i,l} : Finset α) (square i j k) ⊆ upper i := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · simp [upper]
    · simp [upper, (square_members hy).1]
  have hh := sum_le_sum_of_subset (f := fun y => chip y * w y) hsub
  change _ ≤ charge w i at hh
  rw [sum_insert hout] at hh
  have hbase := square_lower w ha hj hk hkj hw
  have he : ({i,l} : Finset α).card = 2 := by simp [Ne.symm hli, card_insert_of_notMem]
  have hchip : chip ({i,l} : Finset α) = 3 := by simp [chip, he]
  rw [hchip] at hh
  omega

lemma charge_total (w : Weight α) :
    ∑ i, charge w i = ∑ x, x.card * (chip x * w x) := by
  classical
  simp only [charge, upper, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter]
  have he : (univ : Finset α).filter (fun i => i ∈ x) = x := by ext; simp
  rw [he]
  simp

lemma chip_bound (w : Weight α) (x : Finset α) : x.card * (chip x * w x) ≤ 6 * w x := by
  by_cases h₁ : x.card = 1
  · simp [chip, h₁]
  by_cases h₂ : x.card = 2
  · simp [chip, h₁, h₂] <;> omega
  by_cases h₃ : x.card = 3
  · simp [chip, h₁, h₂, h₃] <;> omega
  simp [chip, h₁, h₂, h₃]

lemma charge_mass (w : Weight α) :
    (∑ i, charge w i) + 6 * w ∅ ≤ 6 * mass w := by
  classical
  rw [charge_total]
  unfold mass
  rw [← sum_erase_add univ (fun x : Finset α => x.card * (chip x * w x)) (mem_univ ∅),
    ← sum_erase_add univ w (mem_univ ∅)]
  simp only [card_empty, Nat.zero_mul, Nat.add_zero, Nat.mul_add, Finset.mul_sum]
  exact Nat.add_le_add_right (sum_le_sum (fun x _ => chip_bound w x)) _

lemma charge_mass_exact (w : Weight α) (hs : ∀ x, 0 < w x → x.card ≤ 3) :
    (∑ i, charge w i) + 6 * w ∅ = 6 * mass w := by
  classical
  rw [charge_total]
  unfold mass
  rw [← sum_erase_add univ (fun x : Finset α => x.card * (chip x * w x)) (mem_univ ∅),
    ← sum_erase_add univ w (mem_univ ∅)]
  simp only [card_empty, Nat.zero_mul, Nat.add_zero, Nat.mul_add, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro x hx
  by_cases h : w x = 0
  · simp [h]
  · have hl := hs x (by omega)
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hx).1)
    interval_cases he : x.card <;> simp [chip, he] <;> omega

lemma mass_eight (w : Weight α) (i : α) (hd : 4 ≤ edgeMass w i) : 8 ≤ mass w := by
  unfold mass
  rw [split_all i]
  have hh : 2 * edgeMass w i ≤
      ∑ x ∈ (univ : Finset (Finset α)) with i ∉ x, (w x + w (insert i x)) := by
    unfold edgeMass
    rw [Finset.mul_sum]
    exact sum_le_sum fun x _ => by omega
  omega

lemma near_impossible {n : Nat} (w : Weight (Fin n))
    (hn : 0 < n) (ha : ∀ x y, y ⊆ x → w x ≤ w y)
    (hd : ∀ i, 4 ≤ degree w i) (hm : 6 * mass w = 14 * n + 8) : False := by
  classical
  have hmin : ∀ i, 14 ≤ charge w i := fun i => charge_min w ha (hd i)
  have hsum : 14 * n ≤ ∑ i, charge w i := by
    calc
      14 * n = ∑ _i : Fin n, 14 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun i _ => hmin i
  have hp := singleton_positive w ha (hd (⟨0, hn⟩ : Fin n))
  have hpos : 0 < w ∅ := hp.trans_le (ha _ _ (empty_subset _))
  have hc := charge_mass w
  have he : w ∅ = 1 := by omega
  have hunit (x : Finset (Fin n)) : w x ≤ 1 := (ha _ _ (empty_subset _)).trans_eq he
  have hcap (i : Fin n) : charge w i ≤ 16 := by
    have hh : ∑ j ∈ (univ : Finset (Fin n)).erase i, 14 ≤
        ∑ j ∈ (univ : Finset (Fin n)).erase i, charge w j :=
      sum_le_sum fun j _ => hmin j
    have hx := sum_erase_add (univ : Finset (Fin n)) (charge w) (mem_univ i)
    simp [card_erase_of_mem (mem_univ i), Nat.mul_comm] at hh
    omega
  have hrank (x : Finset (Fin n)) (hx : 0 < w x) : x.card ≤ 3 := by
    by_contra h
    have hne : x.Nonempty := card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    obtain ⟨j,k,hj,hk,hkj,hw⟩ := triangle_large w ha hi (by omega) hx
    have hsub := (square_members (confined_square w ha hj hk hkj hw (hcap i) x hi hx)).2
    have hle := card_le_card hsub
    have hthree : ({i,j,k} : Finset (Fin n)).card = 3 := by
      simp [Ne.symm hj, Ne.symm hk, Ne.symm hkj, card_insert_of_notMem]
    omega
  have hx := charge_mass_exact w hrank
  let stars : Finset (Fin n) := univ.filter fun i => ¬ Triangle w i
  have hform (i : Fin n) : charge w i = 14 + (if i ∈ stars then 1 else 0) := by
    by_cases h : Triangle w i
    · obtain ⟨j,k,hj,hk,hkj,hw⟩ := h
      have htri : Triangle w i := ⟨j,k,hj,hk,hkj,hw⟩
      have hc₁ := ha {i,j,k} {i} (by simp)
      have hc₂ := ha {i,j,k} {i,j} (by simp [insert_subset_iff])
      have hc₃ := ha {i,j,k} {i,k} (by simp [insert_subset_iff])
      have h₁ : w {i} = 1 := by have := hunit {i}; omega
      have h₂ : w {i,j} = 1 := by have := hunit {i,j}; omega
      have h₃ : w {i,k} = 1 := by have := hunit {i,k}; omega
      have h₄ : w {i,j,k} = 1 := by have := hunit {i,j,k}; omega
      unfold charge
      rw [← sum_subset (s₁ := square i j k) (fun y hy => by simp [upper, (square_members hy).1])
        (fun y hy hn => by
          have hz : w y = 0 := by
            by_contra hz
            exact hn (confined_square w ha hj hk hkj hw (hcap i) y (mem_filter.mp hy).2 (by omega))
          simp [hz])]
      simp [square_sum w hj hk hkj, h₁, h₂, h₃, h₄, stars, htri]
    · have hs := singleton_positive w ha (hd i)
      have ht : w {i} = 1 := by have := hunit {i}; omega
      rw [no_triangle_charge w ha i h, ht]
      have hlow := hd i
      have hhigh := hcap i
      rw [no_triangle_charge w ha i h, ht] at hhigh
      simp [stars, h]
      omega
  have hsc : stars.card = 2 := by
    have hh : ∑ i, charge w i = 14 * n + stars.card := by
      simp_rw [hform]
      rw [sum_add_distrib, sum_boole]
      have ee : (univ : Finset (Fin n)).filter (fun i => i ∈ stars) = stars := by ext; simp
      rw [ee]
      simp [Nat.mul_comm]
    omega
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < stars.card by omega)
  have hti : ¬ Triangle w i := (mem_filter.mp hi).2
  let support := (upper i).filter (fun x => 0 < w x)
  have hsupp : degree w i = support.card := by
    unfold degree
    rw [← sum_subset (s₁ := support) (filter_subset _ _)
      (fun x hx hn => by
        have hh : ¬ 0 < w x := fun h => hn (mem_filter.mpr ⟨hx, h⟩)
        omega)]
    calc
      ∑ x ∈ support, w x = ∑ _x ∈ support, 1 := by
        apply sum_congr rfl
        intro x hx
        have hp := (mem_filter.mp hx).2
        have h := hunit x
        omega
      _ = _ := by simp
  have hsub : support ⊆ stars.image (fun j => ({i,j} : Finset (Fin n))) := by
    intro x hx
    have hix := (mem_filter.mp (mem_filter.mp hx).1).2
    have hpx := (mem_filter.mp hx).2
    have hsmall : x.card ≤ 2 := by
      by_contra h
      exact hti (triangle_large w ha hix (by omega) hpx)
    by_cases hxi : x = {i}
    · exact mem_image.mpr ⟨i, hi, by simp [hxi]⟩
    · have hh : 1 < x.card := by
        have hs : ({i} : Finset (Fin n)) ⊂ x :=
          Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hix, Ne.symm hxi⟩
        simpa using card_lt_card hs
      have he : (x.erase i).card = 1 := by rw [card_erase_of_mem hix]; omega
      obtain ⟨j, hj⟩ := card_eq_one.mp he
      have ex : x = {i,j} := by rw [← insert_erase hix, hj]
      have hji : j ≠ i := (mem_erase.mp (by rw [hj]; simp)).1
      refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, ex.symm⟩
      intro ht
      obtain ⟨a,b,ha',hb',hab',hw⟩ := ht
      have ep : ({j,i} : Finset (Fin n)) = {i,j} := by ext t; simp [or_comm]
      have hpj : 0 < w {j,i} := by rwa [ep, ← ex]
      have hh' := (square_members (confined_square w ha ha' hb' hab' hw (hcap j)
        {j,i} (by simp) hpj)).2 (show i ∈ ({j,i} : Finset (Fin n)) by simp)
      rcases (show i = j ∨ i = a ∨ i = b by simpa using hh') with hij | rfl | rfl
      · exact hji hij.symm
      · exact hti ⟨j,b,Ne.symm ha',hab',hb',by rwa [insert_comm j i] at hw⟩
      · exact hti ⟨j,a,Ne.symm hb',Ne.symm hab',ha',by
          have eq : ({j,a,i} : Finset (Fin n)) = {i,j,a} := by ext; simp; tauto
          rwa [eq] at hw⟩
  have zz := (card_le_card hsub).trans (card_image_le (s := stars) (f := fun j => ({i,j} : Finset (Fin n))))
  have hh := hd i
  omega

lemma lower_bound {n m : Nat} (hn : 0 < n) (row : Fin m → Finset (Fin n)) (h : Survives row) :
    max 8 (1 + 7 * (n / 3) + 3 * (n % 3)) ≤ m := by
  have he := (survives_iff_edges row).mp h
  have h8 := mass_eight (countRows row) (⟨0, hn⟩ : Fin n) (he _)
  rw [row_mass] at h8
  obtain ⟨w, hw, hed, ha⟩ := compress_exists (countRows row)
  rw [row_mass] at hw
  have hd (i : Fin n) : 4 ≤ degree w i := by
    rw [← edge_degree w ha]
    exact (he i).trans (hed i)
  have hlow : 14 * n ≤ ∑ i, charge w i := by
    calc
      14 * n = ∑ _i : Fin n, 14 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun i _ => charge_min w ha (hd i)
  have hp := singleton_positive w ha (hd (⟨0, hn⟩ : Fin n))
  have he : 0 < w ∅ := hp.trans_le (ha _ _ (empty_subset _))
  have hc := charge_mass w
  apply max_le h8
  by_contra h'
  have heq : 6 * mass w = 14 * n + 8 := by
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with hmod | hmod | hmod <;> omega
  exact near_impossible w hn ha hd heq

end Lower


section Upper

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma realize_weight (w : Weight α) :
    ∃ row : Fin (mass w) → Finset α, countRows row = w := by
  classical
  let slots := (univ : Finset (Finset α)).sigma (fun x => range (w x))
  have hs : slots.card = mass w := by simp [slots, mass, card_sigma]
  let e : Fin (mass w) ≃ ↥slots := (finCongr hs.symm).trans slots.equivFin.symm
  let row := fun k : Fin (mass w) => (e k).val.1
  refine ⟨row, ?_⟩
  funext x
  unfold countRows
  rw [← card_range (w x)]
  apply card_bij (fun k _ => (e k).val.2)
  · intro k hk
    have he : (e k).val.2 ∈ range (w ((e k).val.1)) := (mem_sigma.mp (e k).property).2
    have hx : (e k).val.1 = x := (mem_filter.mp hk).2
    rwa [hx] at he
  · intro p hp q hq h
    apply e.injective
    apply Subtype.ext
    have ep : (e p).val.1 = x := (mem_filter.mp hp).2
    have eq : (e q).val.1 = x := (mem_filter.mp hq).2
    exact Sigma.ext (ep.trans eq.symm) (heq_of_eq h)
  · intro k hk
    let q : ↥slots := ⟨⟨x, k⟩, mem_sigma.mpr ⟨mem_univ _, hk⟩⟩
    have he : e (e.symm q) = q := e.apply_symm_apply q
    exact ⟨e.symm q, by simp [row, he, q], by simp [he, q]⟩

abbrev Family (α : Type*) := Finset (Finset α)

def FamilyDown (A : Family α) : Prop := ∀ x ∈ A, ∀ y ⊆ x, y ∈ A

def fourFaces (A : Family α) : Prop := ∀ i, 4 ≤ (A.filter (fun x => i ∈ x)).card

def fromFamily (A : Family α) : Weight α := fun x => if x ∈ A then 1 else 0

lemma family_bound (A : Family α) (hA : FamilyDown A) (hF : fourFaces A) :
    mass (fromFamily A) = A.card ∧ ∀ i, 4 ≤ edgeMass (fromFamily A) i := by
  classical
  have ha : ∀ x y, y ⊆ x → fromFamily A x ≤ fromFamily A y := by
    intro x y h
    by_cases hx : x ∈ A
    · simp [fromFamily, hx, hA x hx y h]
    · simp [fromFamily, hx]
  have h₁ : (univ : Finset (Finset α)).filter (fun x => x ∈ A) = A := by ext; simp
  refine ⟨by simp [mass, fromFamily, sum_boole, h₁], fun i => ?_⟩
  rw [edge_degree _ ha]
  simp only [degree, fromFamily, sum_boole]
  have h₂ : (upper i).filter (fun x => x ∈ A) = A.filter (fun x => i ∈ x) := by
    ext x; simp [upper, and_comm]
  rw [h₂]
  exact hF i

lemma family_union_down (A B : Family α) (ha : FamilyDown A) (hb : FamilyDown B) :
    FamilyDown (A ∪ B) := by
  intro x hx y hy
  rcases mem_union.mp hx with h | h
  · exact mem_union_left _ (ha x h y hy)
  · exact mem_union_right _ (hb x h y hy)

lemma map_family_down {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) (A : Family α) (hA : FamilyDown A) :
    FamilyDown (A.map (mapEmbedding e).toEmbedding) := by
  intro x hx y hy
  obtain ⟨s, hs, rfl⟩ := mem_map.mp hx
  obtain ⟨t, ht, e'⟩ := subset_map_iff.mp hy
  exact mem_map.mpr ⟨t, hA s hs t ht, e'.symm⟩

lemma map_family_four {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) (A : Family α) (hA : fourFaces A) (i : α) (B : Family β)
    (hB : A.map (mapEmbedding e).toEmbedding ⊆ B) :
    4 ≤ (B.filter (fun x => e i ∈ x)).card := by
  have hh : (A.filter (fun x => i ∈ x)).map (mapEmbedding e).toEmbedding ⊆ B.filter (fun x => e i ∈ x) := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_map.mp hx
    obtain ⟨hs, hi⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨hB (mem_map.mpr ⟨s, hs, rfl⟩), ?_⟩
    exact mem_map.mpr ⟨i, hi, rfl⟩
  have h := card_le_card hh
  rw [card_map] at h
  exact (hA i).trans h

def tile3 : Family (Fin 3) := (univ : Finset (Fin 3)).powerset

def tile4 : Family (Fin 4) := univ.filter (fun x => x.card ≤ 2)

def tile5 : Family (Fin 5) :=
  ({0, 1, 2} : Finset (Fin 5)).powerset ∪ ({0, 3, 4} : Finset (Fin 5)).powerset

lemma tile3_down : FamilyDown tile3 := by
  intro x hx y hy
  exact mem_powerset.mpr (hy.trans (mem_powerset.mp hx))

lemma tile4_down : FamilyDown tile4 := by
  intro x hx y hy
  exact mem_filter.mpr ⟨mem_univ _, (card_le_card hy).trans (mem_filter.mp hx).2⟩

lemma tile5_down : FamilyDown tile5 := by
  apply family_union_down
  all_goals
    intro x hx y hy
    exact mem_powerset.mpr (hy.trans (mem_powerset.mp hx))

lemma tile3_four : fourFaces tile3 := by unfold fourFaces; decide +kernel

lemma tile4_four : fourFaces tile4 := by unfold fourFaces; decide +kernel

lemma tile5_four : fourFaces tile5 := by unfold fourFaces; decide +kernel

lemma tile3_size : tile3.card = 8 := by decide +kernel

lemma tile4_size : tile4.card = 11 := by decide +kernel

lemma tile5_size : tile5.card = 14 := by decide +kernel

lemma tile_family (n : Nat) (hn : 3 ≤ n) :
    ∃ A : Family (Fin n), ∅ ∈ A ∧ FamilyDown A ∧ fourFaces A ∧
      A.card ≤ 1 + 7 * (n / 3) + 3 * (n % 3) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn' : n ≤ 5
    · interval_cases n
      · exact ⟨tile3, by simp [tile3], tile3_down, tile3_four, by rw [tile3_size]⟩
      · exact ⟨tile4, by simp [tile4], tile4_down, tile4_four, by rw [tile4_size]⟩
      · exact ⟨tile5, by simp [tile5], tile5_down, tile5_four, by rw [tile5_size]⟩
    · let k := n - 3
      have hkn : k + 3 = n := by dsimp [k]; omega
      let e : Fin k ↪ Fin n := ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩,
        fun i j h => Fin.ext (by exact congrArg (fun t : Fin n => t.val) h)⟩
      let f : Fin 3 ↪ Fin n := ⟨fun i => ⟨k + i.val, by have := i.isLt; omega⟩,
        fun i j h => Fin.ext (by have h' := congrArg (fun t : Fin n => t.val) h; change k + i.val = k + j.val at h'; omega)⟩
      obtain ⟨A, h0, hd, hf, hs⟩ := ih k (by omega) (by omega)
      let X := A.map (mapEmbedding e).toEmbedding
      let Y := tile3.map (mapEmbedding f).toEmbedding
      have hX : ∅ ∈ X := mem_map.mpr ⟨∅, h0, by simp⟩
      have hY : ∅ ∈ Y := mem_map.mpr ⟨∅, by simp [tile3], by simp⟩
      refine ⟨X ∪ Y, mem_union_left _ hX,
        family_union_down _ _ (map_family_down e A hd) (map_family_down f tile3 tile3_down), ?_, ?_⟩
      · intro i
        by_cases hi : i.val < k
        · let j : Fin k := ⟨i.val, hi⟩
          have h : e j = i := rfl
          rw [← h]
          exact map_family_four e A hf j _ subset_union_left
        · let j : Fin 3 := ⟨i.val - k, by have := i.isLt; omega⟩
          have h : f j = i := Fin.ext (by change k + (i.val - k) = i.val; omega)
          rw [← h]
          exact map_family_four f tile3 tile3_four j _ subset_union_right
      · have he := card_union_add_card_inter X Y
        have hp : 1 ≤ (X ∩ Y).card := one_le_card.mpr ⟨∅, mem_inter.mpr ⟨hX, hY⟩⟩
        have hxx : X.card = A.card := card_map _
        have hyy : Y.card = 8 := by simp [Y, tile3_size]
        omega

def tinyTile (n : Nat) (k : Fin 8) : Finset (Fin n) :=
  univ.filter (fun i => k.val.testBit i.val)

lemma tiny1_edges : ∀ i : Fin 1, 4 ≤ edgeMass (countRows (tinyTile 1)) i := by decide +kernel

lemma tiny2_edges : ∀ i : Fin 2, 4 ≤ edgeMass (countRows (tinyTile 2)) i := by decide +kernel

lemma upper_bound (n : Nat) (hn : 0 < n) :
    ∃ m ≤ max 8 (1 + 7 * (n / 3) + 3 * (n % 3)), ∃ row : Fin m → Finset (Fin n), Survives row := by
  by_cases h : n ≤ 2
  · interval_cases n
    · exact ⟨8, le_max_left _ _, tinyTile 1, (survives_iff_edges _).mpr tiny1_edges⟩
    · exact ⟨8, le_max_left _ _, tinyTile 2, (survives_iff_edges _).mpr tiny2_edges⟩
  · obtain ⟨A, _, hd, hf, hs⟩ := tile_family n (by omega)
    obtain ⟨hm, he⟩ := family_bound A hd hf
    obtain ⟨row, hr⟩ := realize_weight (fromFamily A)
    exact ⟨_, hm.le.trans (hs.trans (le_max_right _ _)), row,
      (survives_iff_edges row).mpr (by rwa [hr])⟩

end Upper

end

end PEqualNP.Outside.L_lib_1551

theorem PEqualNP.Outside.L_lib_1551 : ∀ (n b : Nat), 0 < n →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let keeps := fun (s m : Nat) (row : Fin m → Finset (Fin s)) =>
    ∀ (lost : Finset (Fin m)), lost.card ≤ 3 → ∀ (S : Finset (Fin s)) (p : Nat),
      let bit := fun (i : Fin s) (x : Finset (Fin s)) => decide (i ∈ x)
      let neg := fun (i : Fin s) (x : Finset (Fin s)) => !(bit i x)
      let raw : Finset (Finset (Fin s) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin s, ∃ j < L.length+C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ
  (∃ m ≤ b, ∃ row : Fin m → Finset (Fin n), keeps n m row) ↔
    max 8 (1 + 7 * (n / 3) + 3 * (n % 3)) ≤ b := by
  intro n b hn
  dsimp only
  change (∃ m ≤ b, ∃ row : Fin m → Finset (Fin n), PEqualNP.Outside.L_lib_1551.Keeps row) ↔ _
  constructor
  · rintro ⟨m, hm, row, h⟩
    exact (PEqualNP.Outside.L_lib_1551.lower_bound hn row
      (PEqualNP.Outside.L_lib_1551.survives_of_keeps h)).trans hm
  · intro h
    obtain ⟨m, hm, row, hr⟩ := PEqualNP.Outside.L_lib_1551.upper_bound n hn
    exact ⟨m, hm.trans h, row, PEqualNP.Outside.L_lib_1551.keeps_of_survives hr⟩

