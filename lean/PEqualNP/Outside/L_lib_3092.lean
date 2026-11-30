import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3092_aux

def free (X : Type) : Set (Set (X × X)) :=
  {u | (∃ P : Set X, u = {p | p.1 ∈ P}) ∨ (∃ P : Set X, u = {p | p.2 ∈ P})}

def step {X : Type} (K : Set (Set (X × X))) (g : Set (X × X) × Set (X × X) × Bool) :
    Set (Set (X × X)) :=
  K ∪ {u | g.1 ∈ K ∧ g.2.1 ∈ K ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

def C {X : Type} (s : ℕ) (U : Set (X × X)) : Prop :=
  ∃ gs : List (Set (X × X) × Set (X × X) × Bool), gs.length ≤ s ∧ U ∈ gs.foldl step (free X)

lemma sub_foldl {X : Type} (gs : List (Set (X × X) × Set (X × X) × Bool)) :
    ∀ K, K ⊆ gs.foldl step K := by
  induction gs with
  | nil => intro K; exact subset_rfl
  | cons g gs ih =>
    intro K
    exact Set.Subset.trans (Set.subset_union_left) (ih (step K g))

lemma foldl_mono {X : Type} (gs : List (Set (X × X) × Set (X × X) × Bool)) :
    ∀ K L, K ⊆ L → gs.foldl step K ⊆ gs.foldl step L := by
  induction gs with
  | nil => intro K L h; exact h
  | cons g gs ih =>
    intro K L h
    apply ih
    rintro u (hu | ⟨h1, h2, h3⟩)
    · exact Or.inl (h hu)
    · exact Or.inr ⟨h h1, h h2, h3⟩

lemma C_free {X : Type} {U : Set (X × X)} (h : U ∈ free X) : C 0 U :=
  ⟨[], le_rfl, h⟩

lemma C_row {X : Type} (P : Set X) : C 0 {p : X × X | p.1 ∈ P} :=
  C_free (Or.inl ⟨P, rfl⟩)

lemma C_col {X : Type} (P : Set X) : C 0 {p : X × X | p.2 ∈ P} :=
  C_free (Or.inr ⟨P, rfl⟩)

lemma C_gate {X : Type} {s t : ℕ} {U V : Set (X × X)} (b : Bool) (hU : C s U) (hV : C t V) :
    C (s + t + 1) (if b then U ∩ V else U ∪ V) := by
  obtain ⟨g1, l1, m1⟩ := hU
  obtain ⟨g2, l2, m2⟩ := hV
  refine ⟨g1 ++ g2 ++ [(U, V, b)], ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine Or.inr ⟨?_, ?_, rfl⟩
    · exact sub_foldl g2 _ m1
    · exact foldl_mono g2 _ _ (sub_foldl g1 _) m2

lemma C_and {X : Type} {s t : ℕ} {U V : Set (X × X)} (hU : C s U) (hV : C t V) :
    C (s + t + 1) (U ∩ V) := by
  simpa using C_gate true hU hV

lemma C_or {X : Type} {s t : ℕ} {U V : Set (X × X)} (hU : C s U) (hV : C t V) :
    C (s + t + 1) (U ∪ V) := by
  simpa using C_gate false hU hV

lemma C_map {X Y : Type} (h : Set (X × X) → Set (Y × Y)) (d : Bool → Bool)
    (hfree : ∀ u ∈ free X, h u ∈ free Y)
    (hop : ∀ (u v : Set (X × X)) (b : Bool), h (if b then u ∩ v else u ∪ v)
      = if d b then h u ∩ h v else h u ∪ h v)
    {s : ℕ} {U : Set (X × X)} (hU : C s U) : C s (h U) := by
  obtain ⟨gs, l, m⟩ := hU
  refine ⟨gs.map (fun g => (h g.1, h g.2.1, d g.2.2)), by simpa using l, ?_⟩
  have key : ∀ (gs : List (Set (X × X) × Set (X × X) × Bool)) K L,
      (∀ u ∈ K, h u ∈ L) → ∀ u ∈ gs.foldl step K,
      h u ∈ (gs.map (fun g => (h g.1, h g.2.1, d g.2.2))).foldl step L := by
    intro gs
    induction gs with
    | nil => intro K L hKL u hu; exact hKL u hu
    | cons g gs ih =>
      intro K L hKL u hu
      simp only [List.map_cons, List.foldl_cons] at hu ⊢
      refine ih (step K g) _ ?_ u hu
      rintro w (hw | ⟨h1, h2, h3⟩)
      · exact Or.inl (hKL w hw)
      · refine Or.inr ⟨hKL _ h1, hKL _ h2, ?_⟩
        rw [h3]
        exact hop _ _ _
  exact key gs _ _ hfree U m

lemma C_pull {X Y : Type} (f g : Y → X) {s : ℕ} {U : Set (X × X)} (hU : C s U) :
    C s {p : Y × Y | (f p.1, g p.2) ∈ U} := by
  refine C_map (fun U => {p : Y × Y | (f p.1, g p.2) ∈ U}) id ?_ ?_ hU
  · rintro u (⟨P, rfl⟩ | ⟨P, rfl⟩)
    · exact Or.inl ⟨{y | f y ∈ P}, rfl⟩
    · exact Or.inr ⟨{y | g y ∈ P}, rfl⟩
  · intro u v b
    cases b <;> rfl

lemma C_swap {X Y : Type} (f g : Y → X) {s : ℕ} {U : Set (X × X)} (hU : C s U) :
    C s {p : Y × Y | (f p.2, g p.1) ∈ U} := by
  refine C_map (fun U => {p : Y × Y | (f p.2, g p.1) ∈ U}) id ?_ ?_ hU
  · rintro u (⟨P, rfl⟩ | ⟨P, rfl⟩)
    · exact Or.inr ⟨{y | f y ∈ P}, rfl⟩
    · exact Or.inl ⟨{y | g y ∈ P}, rfl⟩
  · intro u v b
    cases b <;> rfl

lemma C_compl {X : Type} {s : ℕ} {U : Set (X × X)} (hU : C s U) : C s Uᶜ := by
  refine C_map (fun U => Uᶜ) not ?_ ?_ hU
  · rintro u (⟨P, rfl⟩ | ⟨P, rfl⟩)
    · exact Or.inl ⟨Pᶜ, rfl⟩
    · exact Or.inr ⟨Pᶜ, rfl⟩
  · intro u v b
    cases b
    · simp [Set.compl_union]
    · simp [Set.compl_inter]

lemma C_cmp {X : Type} (f : X → ℕ) :
    ∀ m : ℕ, C (4 * m) {p : X × X | f p.1 % 2 ^ m ≤ f p.2 % 2 ^ m} := by
  intro m
  induction m with
  | zero =>
    have e : {p : X × X | f p.1 % 2 ^ 0 ≤ f p.2 % 2 ^ 0}
        = {p : X × X | p.1 ∈ (Set.univ : Set X)} := by
      ext p; simp [Nat.mod_one]
    rw [e]
    exact C_row _
  | succ m ih =>
    have hx := C_row {x : X | f x / 2 ^ m % 2 = 0}
    have hy := C_col {x : X | f x / 2 ^ m % 2 = 1}
    have h := C_or (C_and hx hy) (C_and (C_or hx hy) ih)
    have e : {p : X × X | f p.1 % 2 ^ (m+1) ≤ f p.2 % 2 ^ (m+1)} =
        ({p : X × X | p.1 ∈ {x : X | f x / 2 ^ m % 2 = 0}} ∩
          {p : X × X | p.2 ∈ {x : X | f x / 2 ^ m % 2 = 1}}) ∪
        (({p : X × X | p.1 ∈ {x : X | f x / 2 ^ m % 2 = 0}} ∪
          {p : X × X | p.2 ∈ {x : X | f x / 2 ^ m % 2 = 1}}) ∩
          {p : X × X | f p.1 % 2 ^ m ≤ f p.2 % 2 ^ m}) := by
      ext p
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
      have h1 : f p.1 % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
      have h2 : f p.2 % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
      rcases Nat.mod_two_eq_zero_or_one (f p.1 / 2 ^ m) with a | a <;>
        rcases Nat.mod_two_eq_zero_or_one (f p.2 / 2 ^ m) with b | b <;>
        rw [a, b] <;> simp <;> omega
    rw [e]
    have hc : 0 + 0 + 1 + (0 + 0 + 1 + 4 * m + 1) + 1 = 4 * (m + 1) := by omega
    rw [hc] at h
    exact h

lemma mux {Z : Type} (tag : Z → Bool) (H : Set (Z × Z)) (p : Z × Z) :
    p ∈ (((({p : Z × Z | p.1 ∈ {z : Z | tag z = true}} ∩ {p : Z × Z | p.2 ∈ {z : Z | tag z = true}}) ∪
          ({p : Z × Z | p.1 ∈ {z : Z | tag z = false}} ∩ {p : Z × Z | p.2 ∈ {z : Z | tag z = false}})) ∩ H) ∪
        ((({p : Z × Z | p.1 ∈ {z : Z | tag z = true}} ∩ {p : Z × Z | p.2 ∈ {z : Z | tag z = false}}) ∪
          ({p : Z × Z | p.1 ∈ {z : Z | tag z = false}} ∩ {p : Z × Z | p.2 ∈ {z : Z | tag z = true}})) ∩ Hᶜ))
      ↔ (tag p.1 = tag p.2 ↔ p ∈ H) := by
  have m : ∀ (a b : Bool), p ∈ ({p : Z × Z | p.1 ∈ {z : Z | tag z = a}} ∩
      {p : Z × Z | p.2 ∈ {z : Z | tag z = b}}) ↔ (tag p.1 = a ∧ tag p.2 = b) := fun _ _ => Iff.rfl
  simp only [Set.mem_union, Set.mem_inter_iff _ (_ ∪ _), Set.mem_compl_iff, m]
  cases tag p.1 <;> cases tag p.2 <;> simp

lemma memH {Z : Type} (r : Z → Bool) (Cm M N : Set (Z × Z)) (p : Z × Z) :
    p ∈ (((((({p : Z × Z | p.1 ∈ {z : Z | r z = false}} ∩ {p : Z × Z | p.2 ∈ {z : Z | r z = false}}) ∪
            ({p : Z × Z | p.1 ∈ {z : Z | r z = true}} ∩ {p : Z × Z | p.2 ∈ {z : Z | r z = true}})) ∩ Cm) ∪
          (({p : Z × Z | p.1 ∈ {z : Z | r z = false}} ∩ {p : Z × Z | p.2 ∈ {z : Z | r z = true}}) ∩ M)) ∪
        (({p : Z × Z | p.1 ∈ {z : Z | r z = true}} ∩ {p : Z × Z | p.2 ∈ {z : Z | r z = false}}) ∩ N)))
      ↔ ((((r p.1 = false ∧ r p.2 = false) ∨ (r p.1 = true ∧ r p.2 = true)) ∧ p ∈ Cm) ∨
          ((r p.1 = false ∧ r p.2 = true) ∧ p ∈ M)) ∨ ((r p.1 = true ∧ r p.2 = false) ∧ p ∈ N) :=
  Iff.rfl

end PEqualNP.Outside.L_lib_3092_aux

open PEqualNP.Outside.L_lib_3092_aux in
theorem PEqualNP.Outside.L_lib_3092 :
(
let can := fun (X : Type) (R : Set (X × X)) (s e : ℕ) =>
  let T := Set (X × X)
  let free : Set T := {u | (∃ P : Set X, u = {p | p.1 ∈ P}) ∨
                            (∃ P : Set X, u = {p | p.2 ∈ P})}
  let step := fun (K : Set T) (g : T × T × Bool) => K ∪ {u |
    g.1 ∈ K ∧ g.2.1 ∈ K ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
  ∃ gs : List (T × T × Bool), gs.length ≤ s ∧
    ∃ U ∈ gs.foldl step free, Nat.card {p : X × X // (p ∈ U ∧ p ∉ R) ∨ (p ∉ U ∧ p ∈ R)} ≤ e
∀ n k : ℕ, 0 < n → n ≤ 2^k → ∀ A : Set (Fin n × Fin n),
  let W := Bool × Fin n
  let Z := W × Bool
  let B := fun (u v : W) =>
    if u.1 = v.1 then u.2 ≤ v.2 else
    if u.1 = false then (u.2, v.2) ∈ A else (v.2, u.2) ∉ A
  let D : Set (Z × Z) := {p | (p.1.2 = p.2.2 ↔ B p.1.1 p.2.1)}
  ∀ s e : ℕ,
    (can (Fin n) A s e → can Z D (4*s+8*k+29) (8*e)) ∧
    (can Z D s e → can (Fin n) A s (e/8))) := by
  intro can n k _ hnk A W Z B D s e
  have hcan : ∀ (X : Type) (R : Set (X × X)) (s e : ℕ), can X R s e ↔
      ∃ U, C s U ∧ Nat.card {p : X × X // (p ∈ U ∧ p ∉ R) ∨ (p ∉ U ∧ p ∈ R)} ≤ e := by
    intro X R s e
    constructor
    · rintro ⟨gs, l, U, m, h⟩
      exact ⟨U, ⟨gs, l, m⟩, h⟩
    · rintro ⟨U, ⟨gs, l, m⟩, h⟩
      exact ⟨gs, l, U, m, h⟩
  rw [hcan, hcan]
  constructor
  · rintro ⟨U, hU, herr⟩
    let idx : Z → Fin n := fun z => z.1.2
    let M : Set (Z × Z) := {p | (idx p.1, idx p.2) ∈ U}
    let N : Set (Z × Z) := {p | (idx p.2, idx p.1) ∈ U}ᶜ
    let Cm : Set (Z × Z) := {p | (idx p.1).val % 2^k ≤ (idx p.2).val % 2^k}
    have hM : C s M := C_pull idx idx hU
    have hN : C s N := C_compl (C_swap idx idx hU)
    have hCm : C (4*k) Cm := C_cmp (fun z : Z => (idx z).val) k
    let rF : Set (Z × Z) := {p | p.1 ∈ {z : Z | z.1.1 = false}}
    let rT : Set (Z × Z) := {p | p.1 ∈ {z : Z | z.1.1 = true}}
    let cF : Set (Z × Z) := {p | p.2 ∈ {z : Z | z.1.1 = false}}
    let cT : Set (Z × Z) := {p | p.2 ∈ {z : Z | z.1.1 = true}}
    have hrF : C 0 rF := C_row _
    have hrT : C 0 rT := C_row _
    have hcF : C 0 cF := C_col _
    have hcT : C 0 cT := C_col _
    let H : Set (Z × Z) :=
      ((((rF ∩ cF) ∪ (rT ∩ cT)) ∩ Cm) ∪ ((rF ∩ cT) ∩ M)) ∪ ((rT ∩ cF) ∩ N)
    have hH : C (2*s+4*k+10) H := by
      have h := C_or (C_or (C_and (C_or (C_and hrF hcF) (C_and hrT hcT)) hCm)
        (C_and (C_and hrF hcT) hM)) (C_and (C_and hrT hcF) hN)
      have hc : ∀ a b : ℕ, a = b → C a H → C b H := fun a b hab hh => hab ▸ hh
      exact hc _ _ (by omega) h
    let tT : Set (Z × Z) := {p | p.1 ∈ {z : Z | z.2 = true}}
    let tF : Set (Z × Z) := {p | p.1 ∈ {z : Z | z.2 = false}}
    let uT : Set (Z × Z) := {p | p.2 ∈ {z : Z | z.2 = true}}
    let uF : Set (Z × Z) := {p | p.2 ∈ {z : Z | z.2 = false}}
    have htT : C 0 tT := C_row _
    have htF : C 0 tF := C_row _
    have huT : C 0 uT := C_col _
    have huF : C 0 uF := C_col _
    let V : Set (Z × Z) :=
      (((tT ∩ uT) ∪ (tF ∩ uF)) ∩ H) ∪ (((tT ∩ uF) ∪ (tF ∩ uT)) ∩ Hᶜ)
    have hV : C (4*s+8*k+29) V := by
      have h := C_or (C_and (C_or (C_and htT huT) (C_and htF huF)) hH)
        (C_and (C_or (C_and htT huF) (C_and htF huT)) (C_compl hH))
      have hc : ∀ a b : ℕ, a = b → C a V → C b V := fun a b hab hh => hab ▸ hh
      exact hc _ _ (by omega) h
    refine ⟨V, hV, ?_⟩
    have hmod : ∀ i : Fin n, i.val % 2^k = i.val := fun i =>
      Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hnk)
    have hVm : ∀ p : Z × Z, p ∈ V ↔ (p.1.2 = p.2.2 ↔ p ∈ H) :=
      fun p => mux (fun z : Z => z.2) H p
    let key : Z × Z → Fin n × Fin n := fun p =>
      if p.1.1.1 = false then (idx p.1, idx p.2) else (idx p.2, idx p.1)
    have hbad : ∀ p : Z × Z, (p ∈ V ∧ p ∉ D) ∨ (p ∉ V ∧ p ∈ D) →
        p.1.1.1 ≠ p.2.1.1 ∧
        ((key p ∈ U ∧ key p ∉ A) ∨ (key p ∉ U ∧ key p ∈ A)) := by
      intro p hp
      have hD : p ∈ D ↔ (p.1.2 = p.2.2 ↔ B p.1.1 p.2.1) := Iff.rfl
      rw [hVm, hD] at hp
      have hne : ¬ (p ∈ H ↔ B p.1.1 p.2.1) := by
        intro h
        rw [h] at hp
        tauto
      clear hp hD
      have hHm : ∀ p : Z × Z, p ∈ H ↔
          ((((p.1.1.1 = false ∧ p.2.1.1 = false) ∨ (p.1.1.1 = true ∧ p.2.1.1 = true)) ∧ p ∈ Cm) ∨
          ((p.1.1.1 = false ∧ p.2.1.1 = true) ∧ p ∈ M)) ∨
          ((p.1.1.1 = true ∧ p.2.1.1 = false) ∧ p ∈ N) :=
        fun p => memH (fun z : Z => z.1.1) Cm M N p
      have Bsame : ∀ (c : Bool) (i j : Fin n), B (c, i) (c, j) ↔ i ≤ j :=
        fun c i j => iff_of_eq (if_pos rfl)
      have BFT : ∀ i j : Fin n, B (false, i) (true, j) ↔ (i, j) ∈ A := fun i j =>
        iff_of_eq ((if_neg Bool.false_ne_true).trans (if_pos rfl))
      have BTF : ∀ i j : Fin n, B (true, i) (false, j) ↔ (j, i) ∉ A := fun i j =>
        iff_of_eq ((if_neg (Ne.symm Bool.false_ne_true)).trans
          (if_neg (Ne.symm Bool.false_ne_true)))
      have hC : ∀ (c d : Bool) (i j : Fin n) (a b : Bool),
          ((((c, i), a), ((d, j), b)) : Z × Z) ∈ Cm ↔ i ≤ j := by
        intro c d i j a b
        show i.val % 2^k ≤ j.val % 2^k ↔ i ≤ j
        rw [hmod, hmod]
        exact Iff.rfl
      obtain ⟨⟨⟨r, i⟩, a⟩, ⟨⟨q, j⟩, b⟩⟩ := p
      cases r <;> cases q
      · exfalso
        apply hne
        refine (hHm _).trans ?_
        simp only [Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, false_and,
          true_and, or_false, false_or]
        rw [Bsame]
        exact hC _ _ _ _ _ _
      · refine ⟨Bool.false_ne_true, ?_⟩
        have h1 : ¬ ((i, j) ∈ U ↔ (i, j) ∈ A) := by
          intro h
          apply hne
          refine (hHm _).trans ?_
          simp only [Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, false_and,
            true_and, or_false, false_or]
          rw [BFT]
          exact h
        have hk : key (((false, i), a), ((true, j), b)) = (i, j) := if_pos rfl
        rw [hk]
        tauto
      · refine ⟨Ne.symm Bool.false_ne_true, ?_⟩
        have h1 : ¬ ((j, i) ∈ U ↔ (j, i) ∈ A) := by
          intro h
          apply hne
          refine (hHm _).trans ?_
          simp only [Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, false_and,
            true_and, or_false, false_or]
          rw [BTF]
          exact not_congr h
        have hk : key (((true, i), a), ((false, j), b)) = (j, i) :=
          if_neg (Ne.symm Bool.false_ne_true)
        rw [hk]
        tauto
      · exfalso
        apply hne
        refine (hHm _).trans ?_
        simp only [Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, false_and,
          true_and, or_false, false_or]
        rw [Bsame]
        exact hC _ _ _ _ _ _
    let f : {p : Z × Z // (p ∈ V ∧ p ∉ D) ∨ (p ∉ V ∧ p ∈ D)} →
        (Bool × Bool × Bool) ×
          {q : Fin n × Fin n // (q ∈ U ∧ q ∉ A) ∨ (q ∉ U ∧ q ∈ A)} :=
      fun p => ((p.1.1.1.1, p.1.1.2, p.1.2.2), ⟨key p.1, (hbad p.1 p.2).2⟩)
    have hf : Function.Injective f := by
      rintro ⟨p, hp⟩ ⟨p', hp'⟩ h
      have n1 := (hbad p hp).1
      have n2 := (hbad p' hp').1
      have h1 : p.1.1.1 = p'.1.1.1 := congrArg (fun x => x.1.1) h
      have h2 : p.1.2 = p'.1.2 := congrArg (fun x => x.1.2.1) h
      have h3 : p.2.2 = p'.2.2 := congrArg (fun x => x.1.2.2) h
      have h4 : key p = key p' := congrArg (fun x => x.2.1) h
      apply Subtype.ext
      show p = p'
      obtain ⟨⟨⟨r, i⟩, a⟩, ⟨⟨q, j⟩, b⟩⟩ := p
      obtain ⟨⟨⟨r', i'⟩, a'⟩, ⟨⟨q', j'⟩, b'⟩⟩ := p'
      change r = r' at h1
      change a = a' at h2
      change b = b' at h3
      change r ≠ q at n1
      change r' ≠ q' at n2
      subst h1 h2 h3
      have hq : q = q' := by
        revert n1 n2
        cases r <;> cases q <;> cases q' <;> decide
      subst hq
      cases r <;> cases q
      · exact absurd rfl n1
      · have hk : ∀ i j : Fin n, key (((false, i), a), ((true, j), b)) = (i, j) :=
          fun i j => if_pos rfl
        rw [hk, hk] at h4
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
        rfl
      · have hk : ∀ i j : Fin n, key (((true, i), a), ((false, j), b)) = (j, i) :=
          fun i j => if_neg (Ne.symm Bool.false_ne_true)
        rw [hk, hk] at h4
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
        rfl
      · exact absurd rfl n1
    have h := Nat.card_le_card_of_injective f hf
    rw [Nat.card_prod] at h
    have h8 : Nat.card (Bool × Bool × Bool) = 8 := by simp [Nat.card_eq_fintype_card]
    rw [h8] at h
    exact le_trans h (Nat.mul_le_mul_left 8 herr)
  · intro hZ
    obtain ⟨V, hV, herr⟩ := (hcan _ _ _ _).1 hZ
    refine (hcan _ _ _ _).2 ?_
    let φ : Bool × Bool × Bool → Fin n × Fin n → Z × Z := fun t q =>
      if t.1 = false then (((false, q.1), t.2.1), ((true, q.2), t.2.2))
      else (((true, q.2), t.2.1), ((false, q.1), t.2.2))
    have hpull : ∀ t, C s {q | φ t q ∈ V} := by
      rintro ⟨r, a, b⟩
      cases r
      · exact C_pull (fun i : Fin n => (((false, i), a) : Z))
          (fun j => (((true, j), b) : Z)) hV
      · exact C_swap (fun j : Fin n => (((true, j), a) : Z))
          (fun i => (((false, i), b) : Z)) hV
    have hblock : ∀ t, ∃ U : Set (Fin n × Fin n), C s U ∧
        ∀ q, (q ∈ U ∧ q ∉ A) ∨ (q ∉ U ∧ q ∈ A) →
          (φ t q ∈ V ∧ φ t q ∉ D) ∨ (φ t q ∉ V ∧ φ t q ∈ D) := by
      intro t
      have hD : (∀ q, φ t q ∈ D ↔ q ∈ A) ∨ (∀ q, φ t q ∈ D ↔ q ∉ A) := by
        obtain ⟨r, a, b⟩ := t
        by_cases hab : a = b
        · cases r
          · left; intro q
            show (a = b ↔ (q.1, q.2) ∈ A) ↔ q ∈ A
            simp [hab]
          · right; intro q
            show (a = b ↔ (q.1, q.2) ∉ A) ↔ q ∉ A
            simp [hab]
        · cases r
          · right; intro q
            show (a = b ↔ (q.1, q.2) ∈ A) ↔ q ∉ A
            simp [hab]
          · left; intro q
            show (a = b ↔ (q.1, q.2) ∉ A) ↔ q ∈ A
            simp [hab]
      rcases hD with hD | hD
      · refine ⟨_, hpull t, fun q hq => ?_⟩
        rw [hD]
        exact hq
      · refine ⟨_, C_compl (hpull t), fun q hq => ?_⟩
        rw [hD]
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hq
        tauto
    choose U hU hbad using hblock
    let E := fun t => {q : Fin n × Fin n // (q ∈ U t ∧ q ∉ A) ∨ (q ∉ U t ∧ q ∈ A)}
    let f : (Σ t, E t) → {p : Z × Z // (p ∈ V ∧ p ∉ D) ∨ (p ∉ V ∧ p ∈ D)} :=
      fun x => ⟨φ x.1 x.2.1, hbad x.1 x.2.1 x.2.2⟩
    have hf : Function.Injective f := by
      rintro ⟨⟨r, a, b⟩, ⟨q, hq⟩⟩ ⟨⟨r', a', b'⟩, ⟨q', hq'⟩⟩ h
      have h' : φ (r, a, b) q = φ (r', a', b') q' := congrArg Subtype.val h
      have hr : r = r' := by
        have := congrArg (fun p : Z × Z => p.1.1.1) h'
        cases r <;> cases r' <;> first | rfl | (simp [φ] at this)
      subst hr
      have key : a = a' ∧ b = b' ∧ q = q' := by
        have ha := congrArg (fun p : Z × Z => p.1.2) h'
        have hb := congrArg (fun p : Z × Z => p.2.2) h'
        have hx := congrArg (fun p : Z × Z => p.1.1.2) h'
        have hy := congrArg (fun p : Z × Z => p.2.1.2) h'
        cases r
        · exact ⟨ha, hb, Prod.ext hx hy⟩
        · exact ⟨ha, hb, Prod.ext hy hx⟩
      obtain ⟨rfl, rfl, rfl⟩ := key
      rfl
    have h := le_trans (Nat.card_le_card_of_injective f hf) herr
    rw [Nat.card_sigma] at h
    obtain ⟨t, _, ht⟩ := Finset.exists_min_image Finset.univ (fun t => Nat.card (E t))
      Finset.univ_nonempty
    refine ⟨U t, hU t, ?_⟩
    have h2 := Finset.card_nsmul_le_sum Finset.univ (fun t => Nat.card (E t))
      (Nat.card (E t)) ht
    have h8 : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
    rw [h8, smul_eq_mul] at h2
    change Nat.card (E t) ≤ e / 8
    omega
