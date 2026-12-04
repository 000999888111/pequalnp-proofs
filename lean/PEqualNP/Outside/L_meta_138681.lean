import PEqualNP.Defs

-- The circuit-semantics lemmas stable, step, side_false, eval_false, false_of_side, admission, union_gate,
-- union_eval and monotone, and the shape of distinct_choices, are adapted from the public proof of
-- PEqualNP.Outside.L_meta_137093 by RoryGudka (pull request 163613).  The cover claim, the uniqueness of admitted
-- choice vectors and the power-of-two count are new.
namespace PEqualNP.Outside.L_meta_138681_aux

open PEqualNP.AndCount

abbrev V := Fin 8
abbrev GraphCircuit := AndCountCircuit 8
abbrev ChoiceVector (C : GraphCircuit) := Fin C.size → Bool

theorem stable (C : GraphCircuit) (U : Finset V) :
    ∀ (d e : ℕ) (i : Fin C.size), i.val < d → i.val < e →
      C.gateValFuel U d i = C.gateValFuel U e i := by
  intro d
  induction d with
  | zero => intro e i hi; omega
  | succ d ih =>
    intro e i hd he
    cases e with
    | zero => omega
    | succ e =>
      simp only [AndCountCircuit.gateValFuel, AndCountCircuit.sideTrue]
      congr 1 <;> (
        simp only [decide_eq_decide]
        refine or_congr Iff.rfl (exists_congr fun j => and_congr Iff.rfl ?_)
        refine ⟨?_, ?_⟩
        · rintro ⟨hj, hv⟩
          exact ⟨hj, by rw [← ih e j (by omega) (by omega)]; exact hv⟩
        · rintro ⟨hj, hv⟩
          exact ⟨hj, by rw [ih e j (by omega) (by omega)]; exact hv⟩)

def vars (C : GraphCircuit) (i : Fin C.size) (b : Bool) : Finset V :=
  if b then C.leftVars i else C.rightVars i

def gates (C : GraphCircuit) (i : Fin C.size) (b : Bool) : Finset (Fin C.size) :=
  if b then C.leftGates i else C.rightGates i

def side (C : GraphCircuit) (U : Finset V) (i : Fin C.size) (b : Bool) : Bool :=
  AndCountCircuit.sideTrue U (vars C i b) (gates C i b) i (C.gateVal U)

theorem step (C : GraphCircuit) (U : Finset V) (i : Fin C.size) :
    C.gateVal U i = (side C U i true && side C U i false) := by
  have h : C.gateVal U i = C.gateValFuel U (i.val+1) i :=
    stable C U C.size _ i i.isLt (by omega)
  rw [h]
  simp only [side, vars, gates, ite_true, Bool.false_eq_true, ite_false,
    AndCountCircuit.gateValFuel, AndCountCircuit.sideTrue, AndCountCircuit.gateVal]
  congr 1 <;> (
    simp only [decide_eq_decide]
    refine or_congr Iff.rfl (exists_congr fun j => and_congr Iff.rfl ?_)
    refine ⟨?_, ?_⟩
    · rintro ⟨hj, hv⟩
      exact ⟨hj, by rw [← stable C U i.val C.size j (by omega) j.isLt]; exact hv⟩
    · rintro ⟨hj, hv⟩
      exact ⟨hj, by rw [stable C U i.val C.size j (by omega) j.isLt]; exact hv⟩)

theorem side_false (C : GraphCircuit) (U : Finset V) (i : Fin C.size) (b : Bool) :
    side C U i b = false ↔
      (∀ v ∈ vars C i b, v ∉ U) ∧
      (∀ j ∈ gates C i b, j < i → C.gateVal U j = false) := by
  simp [side, AndCountCircuit.sideTrue]

theorem eval_false (C : GraphCircuit) (U : Finset V) :
    C.eval U = false ↔ (∀ v ∈ C.outVars, v ∉ U) ∧
      (∀ i ∈ C.outGates, C.gateVal U i = false) := by
  simp [AndCountCircuit.eval]

theorem false_of_side {C : GraphCircuit} {U : Finset V} {i : Fin C.size} {b : Bool}
    (h : side C U i b = false) : C.gateVal U i = false := by
  rw [step]
  cases b <;> simp_all

def Admits (C : GraphCircuit) (U : Finset V) (q : ChoiceVector C) : Prop :=
  ∀ i, C.gateVal U i = false → side C U i (q i) = false

theorem admission (C : GraphCircuit) (U : Finset V) : ∃ q, Admits C U q := by
  refine ⟨fun i => !(side C U i true), ?_⟩
  intro i hi
  rw [step] at hi
  cases h : side C U i true <;> simp_all

theorem union_gate {C : GraphCircuit} {U W : Finset V} {q : ChoiceVector C}
    (hu : Admits C U q) (hw : Admits C W q) : ∀ i,
    C.gateVal U i = false → C.gateVal W i = false → C.gateVal (U ∪ W) i = false := by
  refine Fin.strong_induction_on ?_
  intro i ih hu0 hw0
  obtain ⟨vu, gu⟩ := (side_false C U i (q i)).mp (hu i hu0)
  obtain ⟨vw, gw⟩ := (side_false C W i (q i)).mp (hw i hw0)
  apply false_of_side (b := q i)
  apply (side_false C (U ∪ W) i (q i)).mpr
  exact ⟨fun v hv h => (Finset.mem_union.mp h).elim (vu v hv) (vw v hv),
    fun j hj lt => ih j lt (gu j hj lt) (gw j hj lt)⟩

theorem union_eval {C : GraphCircuit} {U W : Finset V} {q : ChoiceVector C}
    (hu : Admits C U q) (hw : Admits C W q) (eu : C.eval U = false)
    (ew : C.eval W = false) : C.eval (U ∪ W) = false := by
  obtain ⟨vu, gu⟩ := (eval_false C U).mp eu
  obtain ⟨vw, gw⟩ := (eval_false C W).mp ew
  apply (eval_false C (U ∪ W)).mpr
  exact ⟨fun v hv h => (Finset.mem_union.mp h).elim (vu v hv) (vw v hv),
    fun i hi => union_gate hu hw i (gu i hi) (gw i hi)⟩

theorem monotone (C : GraphCircuit) {U W : Finset V} (h : U ⊆ W) :
    C.eval W = false → C.eval U = false := by
  have gd : ∀ i, C.gateVal W i = false → C.gateVal U i = false := by
    refine Fin.strong_induction_on ?_
    intro i ih hW
    obtain ⟨q, hq⟩ := admission C W
    obtain ⟨vs, gs⟩ := (side_false C W i (q i)).mp (hq i hW)
    apply false_of_side (b := q i)
    apply (side_false C U i (q i)).mpr
    exact ⟨fun v hv hu => vs v hv (h hu), fun j hj lt => ih j lt (gs j hj lt)⟩
  intro e
  obtain ⟨vs, gs⟩ := (eval_false C W).mp e
  exact (eval_false C U).mpr ⟨fun v hv hu => vs v hv (h hu), fun i hi => gd i (gs i hi)⟩

theorem distinct_choices {m : ℕ} (rows : Fin m → Finset V) (hinj : Function.Injective rows) (C : GraphCircuit)
    (he : ∀ a, C.eval (rows a) = false ∧ ∀ u ∉ rows a, C.eval (insert u (rows a)) = true)
    {a b : Fin m} {q : ChoiceVector C} (ha : Admits C (rows a) q)
    (hb : Admits C (rows b) q) : a = b := by
  apply hinj
  have h := union_eval ha hb (he a).1 (he b).1
  apply Finset.Subset.antisymm
  · intro v hv
    by_contra miss
    have sub : insert v (rows b) ⊆ rows a ∪ rows b := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ hw
    have := monotone C sub h
    rw [(he b).2 v miss] at this
    contradiction
  · intro v hv
    by_contra miss
    have sub : insert v (rows a) ⊆ rows a ∪ rows b := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_union_right _ hv
      · exact Finset.mem_union_left _ hw
    have := monotone C sub h
    rw [(he a).2 v miss] at this
    contradiction

def flipAt (C : GraphCircuit) (i : Fin C.size) (q : ChoiceVector C) : ChoiceVector C :=
  fun j => if j = i then !q j else q j

/-- with eight rows and at most eight choice vectors the admitted vector of a row is its only one -/
theorem admits_unique (rows : Fin 8 → Finset V) (hinj : Function.Injective rows) (C : GraphCircuit)
    (he : ∀ a, C.eval (rows a) = false ∧ ∀ u ∉ rows a, C.eval (insert u (rows a)) = true)
    (q : Fin 8 → ChoiceVector C) (hq : ∀ a, Admits C (rows a) (q a)) (full : Function.Surjective q)
    {a : Fin 8} {q' : ChoiceVector C} (h : Admits C (rows a) q') : q' = q a := by
  obtain ⟨b, hb⟩ := full q'
  have hb' : Admits C (rows b) q' := hb ▸ hq b
  have hab : a = b := distinct_choices rows hinj C he h hb'
  subst hab
  exact hb.symm

theorem cover_claim (rows : Fin 8 → Finset V) (hcov : ∀ v : V, ∃ a, v ∈ rows a) (C : GraphCircuit)
    (he : ∀ a, C.eval (rows a) = false ∧ ∀ u ∉ rows a, C.eval (insert u (rows a)) = true)
    (a : Fin 8) (hforced : ∀ i, C.gateVal (rows a) i = false) (u : V) (hu : u ∉ rows a) :
    ∃ k b, u ∈ vars C k b ∧ side C (rows a) k b = false := by
  by_contra hno
  push_neg at hno
  have all_false : ∀ k, C.gateVal (insert u (rows a)) k = false := by
    refine Fin.strong_induction_on ?_
    intro k ih
    have hk := hforced k
    rw [step] at hk
    obtain ⟨b, hb⟩ : ∃ b, side C (rows a) k b = false := by
      cases h1 : side C (rows a) k true
      · exact ⟨true, h1⟩
      · rw [h1] at hk
        exact ⟨false, by simpa using hk⟩
    apply false_of_side (b := b)
    apply (side_false C _ k b).mpr
    obtain ⟨vs, gs⟩ := (side_false C (rows a) k b).mp hb
    refine ⟨?_, fun j _ lt => ih j lt⟩
    intro v hv hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact absurd hb (hno k b hv)
    · exact vs v hv hm
  have hev : C.eval (insert u (rows a)) = false := by
    apply (eval_false C _).mpr
    refine ⟨?_, fun i _ => all_false i⟩
    intro v hv hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · obtain ⟨a', ha'⟩ := hcov v
      exact ((eval_false C (rows a')).mp (he a').1).1 v hv ha'
    · exact ((eval_false C (rows a)).mp (he a).1).1 v hv hm
  rw [(he a).2 u hu] at hev
  contradiction

theorem card_forbid (s : ℕ) (P : Finset (Fin s × Bool)) :
    (Finset.univ.filter (fun v : Fin s → Bool => ∀ p ∈ P, v p.1 ≠ p.2)).card = 0 ∨
    ∃ j, (Finset.univ.filter (fun v : Fin s → Bool => ∀ p ∈ P, v p.1 ≠ p.2)).card = 2 ^ j := by
  have hset : (Finset.univ.filter (fun v : Fin s → Bool => ∀ p ∈ P, v p.1 ≠ p.2)) =
      Fintype.piFinset (fun i : Fin s => Finset.univ.filter (fun b : Bool => (i, b) ∉ P)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i hmem
      exact h (i, v i) hmem rfl
    · intro h p hp heq
      exact h p.1 (by rw [heq]; exact hp)
  rw [hset, Fintype.card_piFinset]
  refine Finset.prod_induction _ (fun x => x = 0 ∨ ∃ j, x = 2 ^ j) ?_ ?_ ?_
  · rintro x y (hx | ⟨j, hj⟩) (hy | ⟨l, hl⟩)
    · left; simp [hx]
    · left; simp [hx]
    · left; simp [hy]
    · right; exact ⟨j + l, by rw [hj, hl, pow_add]⟩
  · right; exact ⟨0, rfl⟩
  · intro i _
    have hle : (Finset.univ.filter (fun b : Bool => (i, b) ∉ P)).card ≤ 2 := by
      calc _ ≤ (Finset.univ : Finset Bool).card := Finset.card_filter_le _ _
        _ = 2 := by simp
    rcases Nat.lt_or_ge (Finset.univ.filter (fun b : Bool => (i, b) ∉ P)).card 1 with h | h
    · left; omega
    · rcases Nat.lt_or_ge (Finset.univ.filter (fun b : Bool => (i, b) ∉ P)).card 2 with h2 | h2
      · right; exact ⟨0, by omega⟩
      · right; exact ⟨1, by omega⟩

theorem impossible (rows : Fin 8 → Finset V) (hinj : Function.Injective rows)
    (hcov : ∀ v : V, ∃ a, v ∈ rows a) (u0 : V)
    (hT : (Finset.univ.filter (fun a : Fin 8 => u0 ∈ rows a)).card = 3 ∨
      (Finset.univ.filter (fun a : Fin 8 => u0 ∈ rows a)).card = 5 ∨
      (Finset.univ.filter (fun a : Fin 8 => u0 ∈ rows a)).card = 6 ∨
      (Finset.univ.filter (fun a : Fin 8 => u0 ∈ rows a)).card = 7)
    (C : GraphCircuit) (size : C.size ≤ 3)
    (he : ∀ a, C.eval (rows a) = false ∧ ∀ u ∉ rows a, C.eval (insert u (rows a)) = true) :
    False := by
  choose q hq using fun a => admission C (rows a)
  have cap : Fintype.card (ChoiceVector C) ≤ 8 := by
    simp only [ChoiceVector, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) size
  have inj : Function.Injective q := by
    intro a b eq
    exact distinct_choices rows hinj C he (hq a) (by simpa only [eq] using hq b)
  have full : Function.Surjective q := by
    apply ((Fintype.bijective_iff_injective_and_card q).mpr ⟨inj, ?_⟩).2
    have lower := Fintype.card_le_of_injective q inj
    simp only [Fintype.card_fin] at lower ⊢
    omega
  have uniq : ∀ a i b, side C (rows a) i b = false → b = q a i := by
    intro a i b hb
    by_contra hne
    have adm : Admits C (rows a) (flipAt C i (q a)) := by
      intro j hj
      by_cases hji : j = i
      · subst hji
        have hb' : b = !(q a j) := by
          cases hq' : q a j <;> cases b <;> simp_all
        simp only [flipAt, if_true, ← hb']
        exact hb
      · simpa [flipAt, hji] using hq a j hj
    have := admits_unique rows hinj C he q hq full adm
    have h2 := congrFun this i
    cases h : q a i <;> simp [flipAt, h] at h2
  have forced : ∀ a i, C.gateVal (rows a) i = false := by
    intro a i
    by_contra hf
    have adm : Admits C (rows a) (flipAt C i (q a)) := by
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact hf hj
      simpa [flipAt, ne] using hq a j hj
    have := admits_unique rows hinj C he q hq full adm
    have h2 := congrFun this i
    cases h : q a i <;> simp [flipAt, h] at h2
  let P : Finset (Fin C.size × Bool) := Finset.univ.filter (fun p => u0 ∈ vars C p.1 p.2)
  have key : ∀ a, u0 ∈ rows a ↔ ∀ p ∈ P, q a p.1 ≠ p.2 := by
    intro a
    constructor
    · intro hu p hp heq
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hs := ((side_false C (rows a) p.1 (q a p.1)).mp (hq a p.1 (forced a p.1))).1
      rw [heq] at hs
      exact hs u0 hp hu
    · intro h
      by_contra hu
      obtain ⟨k, b, hk, hb⟩ := cover_claim rows hcov C he a (forced a) u0 hu
      have hbq := uniq a k b hb
      exact h (k, b) (by simp [P, hk]) hbq.symm
  have himg : (Finset.univ.filter (fun v : ChoiceVector C => ∀ p ∈ P, v p.1 ≠ p.2)) =
      (Finset.univ.filter (fun a : Fin 8 => u0 ∈ rows a)).image q := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv
      obtain ⟨a, rfl⟩ := full v
      exact ⟨a, (key a).mpr hv, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact (key a).mp ha
  have hcard := Finset.card_image_of_injective (Finset.univ.filter (fun a : Fin 8 => u0 ∈ rows a)) inj
  rw [← himg] at hcard
  have hle : (Finset.univ.filter (fun a : Fin 8 => u0 ∈ rows a)).card ≤ 8 := by
    calc _ ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_filter_le _ _
      _ = 8 := by simp
  rcases card_forbid C.size P with h0 | ⟨j, hj⟩
  · have h0' : (Finset.univ.filter (fun a : Fin 8 => u0 ∈ rows a)).card = 0 := by
      rw [← hcard]; exact h0
    omega
  · have hj' : (Finset.univ.filter (fun a : Fin 8 => u0 ∈ rows a)).card = 2 ^ j := by
      rw [← hcard]; exact hj
    have hj3 : j ≤ 3 := by
      by_contra hgt
      have : 2 ^ 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    interval_cases j <;> omega

/-- more than eight maximal independent sets: their admitted choice vectors are pairwise distinct, but there are at most eight -/
theorem impossible_big {m : ℕ} (rows : Fin m → Finset V) (hinj : Function.Injective rows) (hm : 8 < m)
    (C : GraphCircuit) (size : C.size ≤ 3)
    (he : ∀ a, C.eval (rows a) = false ∧ ∀ u ∉ rows a, C.eval (insert u (rows a)) = true) : False := by
  choose q hq using fun a => admission C (rows a)
  have inj : Function.Injective q := by
    intro a b eq
    exact distinct_choices rows hinj C he (hq a) (by simpa only [eq] using hq b)
  have cap : Fintype.card (ChoiceVector C) ≤ 8 := by
    simp only [ChoiceVector, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) size
  have lower := Fintype.card_le_of_injective q inj
  simp only [Fintype.card_fin] at lower
  omega



def rows (k : Fin 8) : Finset V :=
  ([{0, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 2, 5}, {1, 6}, {3, 6}, {1, 7}, {4, 7}] : List (Finset V)).get ⟨k.val, k.isLt⟩

theorem rows_inj : Function.Injective rows := by decide +kernel

theorem rows_cov : ∀ v : V, ∃ a, v ∈ rows a := by decide +kernel

theorem rows_count : (Finset.univ.filter (fun a : Fin 8 => (1 : V) ∈ rows a)).card = 3 ∨
    (Finset.univ.filter (fun a : Fin 8 => (1 : V) ∈ rows a)).card = 5 ∨
    (Finset.univ.filter (fun a : Fin 8 => (1 : V) ∈ rows a)).card = 6 ∨
    (Finset.univ.filter (fun a : Fin 8 => (1 : V) ∈ rows a)).card = 7 := by decide +kernel

end PEqualNP.Outside.L_meta_138681_aux

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_138681 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  dsimp only
  rintro ⟨C, _, hsize, hC⟩
  refine PEqualNP.Outside.L_meta_138681_aux.impossible PEqualNP.Outside.L_meta_138681_aux.rows PEqualNP.Outside.L_meta_138681_aux.rows_inj PEqualNP.Outside.L_meta_138681_aux.rows_cov 1 PEqualNP.Outside.L_meta_138681_aux.rows_count C hsize (fun a => hC _ ?_)
  revert a
  decide +kernel
