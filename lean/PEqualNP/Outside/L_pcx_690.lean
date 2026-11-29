import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_690

abbrev Trit := Fin 3

def Proper {I : Type*} (f : (I → Trit) → Trit) :=
  ∀ x y, (∀ i, x i ≠ y i) → f x ≠ f y

def Normal {I : Type*} (f : (I → Trit) → Trit) :=
  ∀ c, f (fun _ => c) = c

private theorem grid (g : Trit → Trit → Trit)
    (hn : ∀ c, g c c = c)
    (hg : ∀ a b c d, a ≠ c → b ≠ d → g a b ≠ g c d) :
    (∀ a b, g a b = a) ∨ (∀ a b, g a b = b) := by
  have H (a b c d e f : Trit) :
      let q : Trit → Trit → Trit := ![![0,a,b], ![c,1,d], ![e,f,2]]
      (∀ i j k l, i ≠ k → j ≠ l → q i j ≠ q k l) →
        (∀ i j, q i j = i) ∨ (∀ i j, q i j = j) := by
    revert a b c d e f
    decide +kernel
  let q : Trit → Trit → Trit :=
    ![![0,g 0 1,g 0 2], ![g 1 0,1,g 1 2], ![g 2 0,g 2 1,2]]
  have eq : q = g := by
    funext a b
    fin_cases a <;> fin_cases b <;> simp [q, hn]
  have hh := H (g 0 1) (g 0 2) (g 1 0) (g 1 2) (g 2 0) (g 2 1)
  change (∀ i j k l, i ≠ k → j ≠ l → q i j ≠ q k l) →
    (∀ i j, q i j = i) ∨ (∀ i j, q i j = j) at hh
  rw [eq] at hh
  exact hh hg

section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (f : (I → Trit) → Trit)

def Chosen (S : Finset I) :=
  ∀ a b, f (fun i => if i ∈ S then a else b) = a

omit [Fintype I] in
private theorem choose_side (hp : Proper f) (hn : Normal f) (S : Finset I) :
    Chosen f S ∨ (∀ a b, f (fun i => if i ∈ S then a else b) = b) := by
  apply grid
  · intro c
    simpa using hn c
  · intro a b c d hac hbd
    apply hp
    intro i
    by_cases h : i ∈ S <;> simp [h, hac, hbd]

private theorem choose_fiber (hp : Proper f) (hn : Normal f) (x : I → Trit) :
    Chosen f (Finset.univ.filter (fun i => x i = f x)) := by
  let S := Finset.univ.filter (fun i => x i = f x)
  rcases choose_side f hp hn S with h | h
  · exact h
  · exfalso
    let d : Trit := f x + 1
    have hd : f x ≠ d := by simp [d]
    apply hp x (fun i => if i ∈ S then d else f x) _ (h d (f x)).symm
    intro i
    by_cases hi : x i = f x <;> simp [S, hi, hd]

omit [Fintype I] in
private theorem chosen_meet (hp : Proper f) {S T : Finset I}
    (hs : Chosen f S) (ht : Chosen f T) : ∃ i, i ∈ S ∧ i ∈ T := by
  by_contra! bad
  apply hp (fun i => if i ∈ S then 0 else 1) (fun i => if i ∈ T then 0 else 2) _
    ((hs 0 1).trans (ht 0 2).symm)
  intro i
  by_cases h : i ∈ S
  · simp [h, bad i h]
  · by_cases k : i ∈ T <;> simp [h, k]

private theorem choose_single (hp : Proper f) (hn : Normal f)
    (S : Finset I) (hs : Chosen f S) : ∃ i ∈ S, Chosen f {i} := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨_, hm, _⟩ := chosen_meet f hp hs hs
    simp at hm
  | @insert i S hi ih =>
    let x : I → Trit := fun j => if j = i then 0 else if j ∈ S then 1 else 2
    have hx := choose_fiber f hp hn x
    generalize hc : f x = c at hx
    fin_cases c
    · refine ⟨i, Finset.mem_insert_self .., ?_⟩
      convert hx using 1
      ext j
      by_cases h : j = i <;> by_cases k : j ∈ S <;> simp [x,h,k]
    · have hs' : Chosen f S := by
        convert hx using 1
        ext j
        by_cases h : j = i
        · subst j
          simp [x,hi]
        · by_cases k : j ∈ S <;> simp [x,h,k]
      obtain ⟨j, hj, hj'⟩ := ih hs'
      exact ⟨j, Finset.mem_insert_of_mem hj, hj'⟩
    · obtain ⟨j, hj, hj'⟩ := chosen_meet f hp hs hx
      simp only [Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · simp [x] at hj'
      · by_cases h : j = i <;> simp [x,h,hj] at hj'

theorem normalized_projection (hp : Proper f) (hn : Normal f) :
    ∃ i : I, ∀ x, f x = x i := by
  have hu : Chosen f (Finset.univ : Finset I) := by
    intro a b
    simpa using hn a
  obtain ⟨i, _, hi⟩ := choose_single f hp hn Finset.univ hu
  refine ⟨i, fun x => ?_⟩
  obtain ⟨j, hj, h⟩ := chosen_meet f hp hi (choose_fiber f hp hn x)
  simp only [Finset.mem_singleton] at hj
  simpa [hj, eq_comm] using h

end
end PEqualNP.Outside.L_pcx_690

namespace PEqualNP.Outside.L_pcx_690

abbrev K := ZMod 3

variable {t : ℕ}

def Loc (U : Submodule K (Fin t → K)) (S : Finset (Fin t)) : Submodule K U := by
  refine {carrier := {x | ∀ i ∉ S, (x : Fin t → K) i = 0}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_}
  · intro x y hx hy i hi
    exact add_eq_zero_iff_eq_neg.mpr (by simp [hx i hi, hy i hi])
  · simp
  · intro a x hx i hi
    change a * _ = 0
    rw [hx i hi,mul_zero]

variable (U : Submodule K (Fin t → K))

theorem loc_mono {A B : Finset (Fin t)} (h : A ⊆ B) : Loc U A ≤ Loc U B :=
  fun _ hh i hi => hh i (fun hA => hi (h hA))

theorem loc_disjoint {A B : Finset (Fin t)} (h : Disjoint A B) :
    Disjoint (Loc U A) (Loc U B) := by
  apply disjoint_iff_inf_le.mpr
  intro x hx
  apply (Submodule.mem_bot K).mpr
  ext i
  by_cases hi : i ∈ A
  · exact hx.2 i (Finset.disjoint_left.mp h hi)
  · exact hx.1 i hi

abbrev edgeK (S : Finset (Fin t)) := Loc U S ⊔ Loc U Sᶜ
abbrev forkK (A B : Finset (Fin t)) := (Loc U A ⊔ Loc U B) ⊔ Loc U (A ∪ B)ᶜ

theorem fork_le_parent (A B : Finset (Fin t)) : forkK U A B ≤ edgeK U (A ∪ B) :=
  sup_le_sup (sup_le (loc_mono U Finset.subset_union_left) (loc_mono U Finset.subset_union_right)) le_rfl

theorem fork_le_left {A B : Finset (Fin t)} (h : Disjoint A B) :
    forkK U A B ≤ edgeK U A := by
  apply sup_le
  · apply sup_le le_sup_left
    exact le_trans (loc_mono U (by simpa using h.le_compl_left)) le_sup_right
  · exact le_trans (loc_mono U (compl_le_compl Finset.subset_union_left)) le_sup_right

theorem fork_le_right {A B : Finset (Fin t)} (h : Disjoint A B) :
    forkK U A B ≤ edgeK U B := by
  apply sup_le
  · apply sup_le _ le_sup_left
    exact le_trans (loc_mono U (by simpa using h.le_compl_right)) le_sup_right
  · exact le_trans (loc_mono U (compl_le_compl Finset.subset_union_right)) le_sup_right

theorem loc_card (S : Finset (Fin t)) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ((Finset.univ.filter (fun x : Fin t → K => x ∈ U)).filter
      (fun x => ∀ i ∉ S, x i = 0)).card = 3 ^ Module.finrank K (Loc U S) := by
  classical
  let _ : ∀ p : Prop, Decidable p := Classical.propDecidable
  let Q := (Finset.univ.filter (fun x : Fin t → K => x ∈ U)).filter (fun x => ∀ i ∉ S, x i = 0)
  let e : ↥Q ≃ Loc U S :=
    { toFun := fun x => ⟨⟨x.val, (Finset.mem_filter.mp (Finset.mem_filter.mp x.prop).1).2⟩,
                          (Finset.mem_filter.mp x.prop).2⟩
      invFun := fun x => ⟨x.val.val, by exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.val.prop⟩, x.prop⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Q.card = _
  rw [← Fintype.card_coe, Fintype.card_congr e, Module.card_eq_pow_finrank (K := K), ZMod.card]

theorem words_card :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    (Finset.univ.filter (fun x : Fin t → K => x ∈ U)).card = 3 ^ Module.finrank K U := by
  classical
  let _ : ∀ p : Prop, Decidable p := Classical.propDecidable
  have h := loc_card U (Finset.univ : Finset (Fin t))
  have e : Loc U Finset.univ = ⊤ := by ext x; simp [Loc]
  rw [e, finrank_top] at h
  simpa using h

theorem fork_rank {p : ℕ} {A B : Finset (Fin t)} (hd : Disjoint A B)
    (hc : 3 ^ Module.finrank K U ≤ 3 ^ p *
      (3 ^ Module.finrank K (Loc U A) * 3 ^ Module.finrank K (Loc U B) *
        3 ^ Module.finrank K (Loc U (A ∪ B)ᶜ))) :
    Module.finrank K (U ⧸ forkK U A B) ≤ p := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Loc U A) (Loc U B)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Loc U A ⊔ Loc U B) (Loc U (A ∪ B)ᶜ)
  have hd2 : Disjoint (Loc U A ⊔ Loc U B) (Loc U (A ∪ B)ᶜ) := by
    apply (loc_disjoint U (disjoint_compl_right (a := A ∪ B))).mono_left
    exact sup_le (loc_mono U Finset.subset_union_left) (loc_mono U Finset.subset_union_right)
  rw [(loc_disjoint U hd).eq_bot] at h1
  rw [hd2.eq_bot] at h2
  simp only [finrank_bot, add_zero] at h1 h2
  rw [← pow_add, ← pow_add, ← pow_add] at hc
  have hr := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hc
  have hn := (forkK U A B).finrank_quotient_add_finrank
  change Module.finrank K (forkK U A B) = _ at h2
  omega

end PEqualNP.Outside.L_pcx_690
namespace PEqualNP.Outside.L_pcx_690

variable {t : ℕ} {U : Submodule K (Fin t → K)}

abbrev agrees (u x : Fin t → K) (S : Finset (Fin t)) := ∀ i ∈ S, u i = x i

def reflects (P : Submodule K U) (q : U ⧸ P) (x : Fin t → K) (S : Finset (Fin t)) :=
  ∃ u : U, P.mkQ u = q ∧ agrees u.val x S

theorem correction {S : Finset (Fin t)} {u v : U}
    (h : (edgeK U S).mkQ u = (edgeK U S).mkQ v) :
    ∃ a ∈ Loc U S, ∀ i ∈ S, (a : Fin t → K) i = u.val i - v.val i := by
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp ((Submodule.Quotient.eq _).mp h)
  refine ⟨a,ha,fun i hi => ?_⟩
  have hh := congrArg (fun w : U => w.val i) he
  change a.val i + b.val i = u.val i - v.val i at hh
  rw [hb i (by simpa using hi), add_zero] at hh
  exact hh

theorem fork_reflects_iff {A B : Finset (Fin t)} (hd : Disjoint A B)
    (q : U ⧸ forkK U A B) (x : Fin t → K) :
    reflects (forkK U A B) q x (A ∪ B) ↔
      reflects (edgeK U A) (Submodule.factor (fork_le_left U hd) q) x A ∧
      reflects (edgeK U B) (Submodule.factor (fork_le_right U hd) q) x B := by
  constructor
  · rintro ⟨v,rfl,hv⟩
    exact ⟨⟨v,rfl,fun i h => hv i (Finset.mem_union_left _ h)⟩,
      ⟨v,rfl,fun i h => hv i (Finset.mem_union_right _ h)⟩⟩
  · obtain ⟨w,rfl⟩ := (forkK U A B).mkQ_surjective q
    rintro ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩
    obtain ⟨a,ha,ha'⟩ := correction (u := u) (v := w) hu
    obtain ⟨b,hb,hb'⟩ := correction (u := v) (v := w) hv
    refine ⟨w + (a+b), ?_, ?_⟩
    · apply (Submodule.Quotient.eq _).mpr
      rw [add_sub_cancel_left]
      exact (le_sup_left : (Loc U A ⊔ Loc U B) ≤ forkK U A B) (Submodule.add_mem_sup ha hb)
    · intro i hi
      change w.val i + (a.val i + b.val i) = x i
      rcases Finset.mem_union.mp hi with h | h
      · rw [hb i (Finset.disjoint_left.mp hd h), add_zero, ha' i h, ← hu' i h]
        abel
      · rw [ha i (Finset.disjoint_right.mp hd h), zero_add, hb' i h, ← hv' i h]
        abel

end PEqualNP.Outside.L_pcx_690
namespace PEqualNP.Outside.L_pcx_690

variable {t : ℕ} (U : Submodule K (Fin t → K)) (p : ℕ)

inductive Hierarchy : Finset (Fin t) → Type
  | empty : Hierarchy ∅
  | leaf (i : Fin t) : Hierarchy {i}
  | fork {A B} (apart : Disjoint A B) (width : Module.finrank K (U ⧸ forkK U A B) ≤ p)
      (left : Hierarchy A) (right : Hierarchy B) : Hierarchy (A ∪ B)

end PEqualNP.Outside.L_pcx_690

namespace PEqualNP.Outside.L_pcx_690

abbrev Digit := ZMod 3
abbrev Row := Digit × Digit
abbrev Cell := Row → Digit
abbrev Site (m : ℕ) := Fin (m+1)
abbrev Reg (m : ℕ) := Site m × Cell
abbrev Port (m : ℕ) := Digit ⊕ Reg m
abbrev Vertex (t m : ℕ) := Fin t ⊕ Port m

def col (b : Bool) : Cell := if b then Prod.snd else Prod.fst

structure Network (t m : ℕ) where
  parent : Site m → Site m
  below : ∀ j, j ≠ 0 → parent j < j
  live : Site m → Finset (Reg m)
  older : ∀ j v, v ∈ live j → v.1 < j
  inheritReg : ∀ j v, v ∈ live j → v.1 = parent j ∨ v ∈ live (parent j)
  input : Site m → Bool → Option (Port m)
  input_live : ∀ j b v, input j b = some (.inr v) → v ∈ live j
  mark : Fin t → Site m
  distinct : Function.Injective mark
  output : Fin t → Cell

variable {t m : ℕ}

abbrev slot (j : Site m) (g : Cell) : Vertex t m := .inr (.inr (j,g))
abbrev pal (c : Digit) : Vertex t m := .inr (.inl c)

inductive Bound (N : Network t m) : Site m → Vertex t m → Cell → Prop
  | palette (j c) : Bound N j (pal c) (fun _ => c)
  | input (j b v) (h : N.input j b = some v) : Bound N j (.inr v) (col b)
  | terminal (i) : Bound N (N.mark i) (.inl i) (N.output i)

def shift (g : Cell) (k : Digit) : Cell := fun z => g z + k

inductive Arc (N : Network t m) : Site m → Vertex t m → Vertex t m → Prop
  | internal (j g h) (apart : ∀ z, g z ≠ h z) : Arc N j (slot j g) (slot j h)
  | port {j v g} (binding : Bound N j v g) (k : Digit) (hk : k ≠ 0) :
      Arc N j v (slot j (shift g k))

theorem Bound.ne_slot {N : Network t m} {j v g} (h : Bound N j v g) (z : Cell) :
    v ≠ slot j z := by
  cases h with
  | palette => simp [pal,slot]
  | terminal => simp [slot]
  | input j b v hv =>
    cases v with
    | inl => simp [slot]
    | inr a =>
      have hlt := N.older j a (N.input_live j b a hv)
      intro h
      have e : a = (j,z) := Sum.inr.inj (Sum.inr.inj h)
      exact (ne_of_lt hlt) (congrArg Prod.fst e)

theorem Arc.ne {N : Network t m} {j v w} (h : Arc N j v w) : v ≠ w := by
  cases h with
  | internal g h ha =>
    intro eq
    have eq' : (j,g) = (j,h) := Sum.inr.inj (Sum.inr.inj eq)
    exact ha (0,0) (congrFun (congrArg Prod.snd eq') _)
  | port h k _ => exact h.ne_slot _

def Network.graph (N : Network t m) : SimpleGraph (Vertex t m) where
  Adj v w := ∃ j, Arc N j v w ∨ Arc N j w v
  symm := ⟨fun _ _ ⟨j,h⟩ => ⟨j,h.symm⟩⟩
  loopless := ⟨fun _ ⟨_,h⟩ => (h.elim id id).ne rfl⟩

noncomputable def Network.bag (N : Network t m) (j : Site m) : Finset (Vertex t m) := by
  classical
  exact (Finset.univ.filter (fun i => N.mark i = j)).image Sum.inl ∪
    Finset.univ.image pal ∪ (N.live j).image (fun v => Sum.inr (Sum.inr v)) ∪
    Finset.univ.image (slot j)

theorem Network.inl_mem (N : Network t m) (j : Site m) (i : Fin t) :
    Sum.inl i ∈ N.bag j ↔ N.mark i = j := by classical simp [bag,pal,slot]

theorem Network.pal_mem (N : Network t m) (j : Site m) (c : Digit) :
    pal c ∈ N.bag j := by classical simp [bag,pal,slot]

theorem Network.reg_mem (N : Network t m) (j : Site m) (a : Reg m) :
    Sum.inr (Sum.inr a) ∈ N.bag j ↔ a.1 = j ∨ a ∈ N.live j := by
  classical
  rcases a with ⟨k,f⟩
  simp [bag,pal,slot,or_comm,eq_comm]

theorem Network.rooted (N : Network t m) (v : Vertex t m) :
    ∃! j, v ∈ N.bag j ∧ (j = 0 ∨ v ∉ N.bag (N.parent j)) := by
  rcases v with i | (c | a)
  · refine ⟨N.mark i,⟨(N.inl_mem _ _).mpr rfl,?_⟩,?_⟩
    · by_cases h : N.mark i = 0
      · exact Or.inl h
      · exact Or.inr (fun e => (N.below _ h).ne ((N.inl_mem _ _).mp e).symm)
    · exact fun j h => ((N.inl_mem _ _).mp h.1).symm
  · refine ⟨0,⟨N.pal_mem ..,Or.inl rfl⟩,?_⟩
    rintro j ⟨_,h|h⟩
    · exact h
    · exact (h (N.pal_mem ..)).elim
  · refine ⟨a.1,⟨(N.reg_mem _ _).mpr (Or.inl rfl),?_⟩,?_⟩
    · by_cases h : a.1 = 0
      · exact Or.inl h
      · apply Or.inr
        intro hm
        rcases (N.reg_mem _ _).mp hm with he | hl
        · exact (N.below _ h).ne he.symm
        · exact (not_lt_of_ge (N.below _ h).le) (N.older _ _ hl)
    · rintro j ⟨hm,hn⟩
      rcases (N.reg_mem _ _).mp hm with e | h
      · exact e.symm
      · rcases hn with rfl | he
        · exact (Fin.not_lt_zero _ (N.older _ _ h)).elim
        · exact (he ((N.reg_mem _ _).mpr (N.inheritReg _ _ h))).elim

theorem Bound.mem_bag {N : Network t m} {j v g} (h : Bound N j v g) : v ∈ N.bag j := by
  cases h with
  | palette => exact N.pal_mem ..
  | terminal => exact (N.inl_mem _ _).mpr rfl
  | input j b v hv =>
    rcases v with c | a
    · exact N.pal_mem ..
    · exact (N.reg_mem _ _).mpr (Or.inr (N.input_live _ _ _ hv))

theorem Arc.covered {N : Network t m} {j v w} (h : Arc N j v w) :
    v ∈ N.bag j ∧ w ∈ N.bag j := by
  have hs (k : Site m) (g : Cell) : (slot k g : Vertex t m) ∈ N.bag k :=
    (N.reg_mem _ _).mpr (Or.inl rfl)
  cases h with
  | internal => exact ⟨hs ..,hs ..⟩
  | port h _ _ => exact ⟨h.mem_bag,hs ..⟩

theorem Network.terminal_card (N : Network t m) (j : Site m) :
    (Finset.univ.filter (fun i => N.mark i = j)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact N.distinct (ha.trans hb.symm)

theorem Network.width (N : Network t m) (j : Site m) :
    (N.bag j).card ≤ (N.live j).card + Fintype.card Cell + 4 := by
  classical
  unfold Network.bag
  grw [Finset.card_union_le, Finset.card_union_le, Finset.card_union_le,
    Finset.card_image_le, Finset.card_image_le, Finset.card_image_le, Finset.card_image_le,
    N.terminal_card]
  simp only [Finset.card_univ, Digit, ZMod.card]
  omega

end PEqualNP.Outside.L_pcx_690

namespace PEqualNP.Outside.L_pcx_690

variable {t m : ℕ}

noncomputable def Network.edgeBag (N : Network t m) (j : Site m) : Finset (Vertex t m) := by
  classical
  exact (Finset.univ.filter (fun i => N.mark i = j)).image Sum.inl ∪
    Finset.univ.image pal ∪
    Finset.univ.biUnion (fun b => ((N.input j b).map Sum.inr).toFinset) ∪
    Finset.univ.image (slot j)

theorem Network.edgeBag_bound (N : Network t m) (j : Site m) :
    (N.edgeBag j).card ≤ Fintype.card Cell + 6 := by
  classical
  have hb : (Finset.univ.biUnion (fun b => ((N.input j b).map (Sum.inr : _ → Vertex t m)).toFinset)).card ≤ 2 := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _ : Bool, 1 := by
        apply Finset.sum_le_sum
        intro b _
        cases N.input j b <;> simp
      _ = 2 := by simp
  unfold edgeBag
  grw [Finset.card_union_le,Finset.card_union_le,Finset.card_union_le,Finset.card_image_le,
    Finset.card_image_le,Finset.card_image_le,N.terminal_card,hb]
  simp only [Finset.card_univ,Digit,ZMod.card]
  omega

theorem Bound.mem_edgeBag {N : Network t m} {j v g} (h : Bound N j v g) :
    v ∈ N.edgeBag j := by
  classical
  cases h with
  | palette j c => simp [Network.edgeBag,pal,slot]
  | terminal i => simp [Network.edgeBag,pal,slot]
  | input j b v h =>
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    exact ⟨b,Finset.mem_univ _,by simp [h]⟩

theorem Arc.edgeBag {N : Network t m} {j v w} (h : Arc N j v w) :
    v ∈ N.edgeBag j ∧ w ∈ N.edgeBag j := by
  classical
  have internal (k : Site m) (c : Cell) : (slot k c : Vertex t m) ∈ N.edgeBag k :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩)
  cases h with
  | internal => exact ⟨internal ..,internal ..⟩
  | port b _ _ => exact ⟨b.mem_edgeBag,internal ..⟩

theorem edges_bound {V J : Type*} [Fintype J]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (bag : J → Finset V) (w : ℕ) (hw : ∀ j, (bag j).card ≤ w)
    (cover : ∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) :
    G.edgeFinset.card ≤ Fintype.card J * w^2 := by
  classical
  let pairs (j : J) := ((bag j) ×ˢ (bag j)).image (fun z => Sym2.mk z.1 z.2)
  have sub : G.edgeFinset ⊆ Finset.univ.biUnion pairs := by
    intro e
    induction e using Sym2.inductionOn with
    | _ v u =>
      intro he
      obtain ⟨j,hj⟩ := cover v u ((SimpleGraph.mem_edgeFinset ..).mp he)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr
        ⟨(v,u),Finset.mem_product.mpr hj,rfl⟩⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _ : J, w^2 := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.card_image_le.trans
      rw [Finset.card_product,pow_two]
      exact Nat.mul_le_mul (hw j) (hw j)
    _ = _ := by simp

theorem Network.edge_count (N : Network t m) [Fintype N.graph.edgeSet] :
    N.graph.edgeFinset.card ≤ (m+1) * (Fintype.card Cell + 6)^2 := by
  classical
  have h := edges_bound N.graph N.edgeBag _ N.edgeBag_bound (by
    rintro v w ⟨j,h|h⟩
    · exact ⟨j,h.edgeBag⟩
    · exact ⟨j,h.edgeBag.symm⟩)
  exact h.trans_eq (congrArg (fun n => n * (Fintype.card Cell + 6)^2) (Fintype.card_fin (m+1)))

def rowValue (s : Site m → Row) : Port m → Digit :=
  Sum.elim id (fun a => a.2 (s a.1))

def Network.validRows (N : Network t m) (x : Fin t → Digit) (s : Site m → Row) :=
  (∀ j b v, N.input j b = some v → col b (s j) = rowValue s v) ∧
  ∀ i, N.output i (s (N.mark i)) = x i

def ColoringOK (N : Network t m) (f : Vertex t m → Digit) :=
  ∀ v w, N.graph.Adj v w → f v ≠ f w

private theorem digit_forced :
    ∀ a b c d : Digit, c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d → a = b := by decide

theorem coloring_binds {N : Network t m} {f : Vertex t m → Digit} (hf : ColoringOK N f)
    {j v g} (h : Bound N j v g) : f v = f (slot j g) := by
  have hs (k : Digit) (hk : k ≠ 0) :=
    hf _ _ ⟨j,Or.inl (.port h k hk)⟩
  have hne : ∀ c : Digit, c + 1 ≠ c + 2 ∧ c ≠ c + 1 ∧ c ≠ c + 2 := by decide
  apply digit_forced _ _ (f (slot j (shift g 1))) (f (slot j (shift g 2)))
  · exact hf _ _ ⟨j,Or.inl (.internal _ _ _ (fun i => (hne (g i)).1))⟩
  · exact hs 1 (by decide)
  · exact hs 2 (by decide)
  · exact hf _ _ ⟨j,Or.inl (.internal _ _ _ (fun i => (hne (g i)).2.1))⟩
  · exact hf _ _ ⟨j,Or.inl (.internal _ _ _ (fun i => (hne (g i)).2.2))⟩

theorem coloring_palette {N : Network t m} {f : Vertex t m → Digit} (h : ColoringOK N f) :
    Function.Injective (fun c => f (pal c)) := by
  intro a b e
  by_contra hn
  have a' := coloring_binds h (.palette 0 a)
  have b' := coloring_binds h (.palette 0 b)
  exact h _ _ ⟨0,Or.inl (.internal _ _ _ (fun _ => hn))⟩ (a'.symm.trans (e.trans b'))

theorem coloring_rows {N : Network t m} {x : Fin t → Digit} {y : Port m → Digit}
    (hf : ColoringOK N (Sum.elim x y)) :
    ∃ (σ : Equiv.Perm Digit) (s : Site m → Row),
      y = σ ∘ rowValue s ∧ N.validRows (σ.symm ∘ x) s := by
  classical
  let f := Sum.elim x y
  let σ := Equiv.ofBijective (fun c => f (pal c)) (Finite.injective_iff_bijective.mp (coloring_palette hf))
  have hs (j : Site m) : ∃ r : Row, ∀ g : Cell, σ.symm (f (slot j g)) = g r := by
    apply normalized_projection
    · intro u v huv
      exact fun e => hf _ _ ⟨j,Or.inl (.internal _ _ _ huv)⟩ (σ.symm.injective e)
    · intro c
      change σ.symm (Sum.elim x y (slot j (fun _ => c))) = c
      rw [← coloring_binds hf (.palette j c)]
      exact σ.symm_apply_apply c
  choose s hs using hs
  have hy : y = σ ∘ rowValue s := by
    funext v
    rcases v with c | ⟨j,g⟩
    · rfl
    · exact (σ.symm_apply_eq.mp (hs j g))
  refine ⟨σ,s,hy,?_,?_⟩
  · intro j b v h
    have hh := congrArg σ.symm (coloring_binds hf (.input j b v h))
    rw [hs] at hh
    change σ.symm (y v) = _ at hh
    simpa [hy] using hh.symm
  · intro i
    have hh := congrArg σ.symm (coloring_binds hf (.terminal i))
    rw [hs] at hh
    exact hh.symm

theorem rows_coloring {N : Network t m} {x : Fin t → Digit}
    (σ : Equiv.Perm Digit) (s : Site m → Row) (hv : N.validRows (σ.symm ∘ x) s) :
    ColoringOK N (Sum.elim x (σ ∘ rowValue s)) := by
  let f := Sum.elim x (σ ∘ rowValue s)
  have bind {j v g} (b : Bound N j v g) : f v = σ (g (s j)) := by
    cases b with
    | palette => rfl
    | input j k u h => exact congrArg σ (hv.1 _ _ _ h).symm
    | terminal i => exact (σ.symm_apply_eq.mp (hv.2 i).symm)
  have good {j v w} (h : Arc N j v w) : f v ≠ f w := by
    cases h with
    | internal φ ψ ha => exact σ.injective.ne (ha _)
    | port b k hk =>
      rw [bind b]
      exact σ.injective.ne (fun e => hk (by simpa [shift,rowValue] using e.symm))
  rintro v w ⟨j,h|h⟩
  · exact good h
  · exact (good h).symm

theorem encode_injective (a b : Equiv.Perm Digit × (Site m → Row))
    (he : a.1 ∘ rowValue a.2 = b.1 ∘ rowValue b.2) : a = b := by
  have h : a.1 = b.1 := Equiv.ext (fun c => congrFun he (.inl c))
  apply Prod.ext h
  funext j
  apply Prod.ext
  · exact b.1.injective (h ▸ congrFun he (.inr (j,Prod.fst)))
  · exact b.1.injective (h ▸ congrFun he (.inr (j,Prod.snd)))

end PEqualNP.Outside.L_pcx_690

namespace PEqualNP.Outside.L_pcx_690

variable {t m : ℕ}

theorem perm_preserves (U : Submodule K (Fin t → K))
    (one : (fun _ => (1 : K)) ∈ U) (σ : Equiv.Perm Digit) (x : Fin t → K) :
    x ∈ U → σ ∘ x ∈ U := by
  intro hx
  have hc : ∀ a b c : K, a ≠ b → b ≠ c → a ≠ c → (b-a)*2+a = c := by decide
  have h (z : K) : σ z = (σ 1 - σ 0) * z + σ 0 := by
    have hz : z = 0 ∨ z = 1 ∨ z = 2 := by revert z; decide
    rcases hz with rfl|rfl|rfl
    · simp
    · ring
    · exact (hc _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide))).symm
  have e : σ ∘ x = (σ 1 - σ 0) • x + (σ 0) • (fun _ => (1 : K)) := by
    funext i
    simpa [Function.comp_def] using h (x i)
  exact e ▸ U.add_mem (U.smul_mem _ hx) (U.smul_mem _ one)

theorem perm_mem_iff (U : Submodule K (Fin t → K)) (one : (fun _ => (1 : K)) ∈ U)
    (σ : Equiv.Perm Digit) (x : Fin t → K) : σ ∘ x ∈ U ↔ x ∈ U := by
  refine ⟨fun h => ?_,perm_preserves U one σ x⟩
  simpa [Function.comp_def] using perm_preserves U one σ.symm (σ ∘ x) h

theorem Network.coloring_count (N : Network t m) (U : Submodule K (Fin t → K))
    (one : (fun _ => (1 : K)) ∈ U)
    (good : ∀ x ∈ U, ∃! s, N.validRows x s)
    (sound : ∀ x s, N.validRows x s → x ∈ U) (x : Fin t → K) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    (Finset.univ.filter (fun y : Port m → Digit => ColoringOK N (Sum.elim x y))).card =
      if x ∈ U then 6 else 0 := by
  classical
  let _ : ∀ p : Prop, Decidable p := Classical.propDecidable
  let F := Finset.univ.filter (fun y : Port m → Digit => ColoringOK N (Sum.elim x y))
  change F.card = _
  have mem (y) : y ∈ F ↔ ColoringOK N (Sum.elim x y) := by simp [F]
  by_cases hx : x ∈ U
  · rw [ite_eq_left hx]
    have rows (σ : Equiv.Perm Digit) := good (σ.symm ∘ x) (perm_preserves U one σ.symm x hx)
    choose s hs unique using rows
    let enc (σ : Equiv.Perm Digit) : Port m → Digit := σ ∘ rowValue (s σ)
    have inj : Function.Injective enc := by
      intro a b h
      exact congrArg Prod.fst (encode_injective (a,s a) (b,s b) h)
    have img : F = Finset.univ.image enc := by
      ext y
      rw [mem, Finset.mem_image]
      constructor
      · intro h
        obtain ⟨σ,u,he,hu⟩ := coloring_rows h
        exact ⟨σ,Finset.mem_univ _, by rw [he,unique σ _ hu]⟩
      · rintro ⟨σ,_,rfl⟩
        exact rows_coloring σ _ (hs σ)
    rw [img, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_perm]
    norm_num [Digit,ZMod.card,Nat.factorial]
  · rw [ite_eq_right hx, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨σ,s,_,hs⟩ := coloring_rows ((mem _).mp hy)
    exact hx ((perm_mem_iff U one σ.symm x).mp (sound _ _ hs))

end PEqualNP.Outside.L_pcx_690

namespace PEqualNP.Outside.L_pcx_690

abbrev Source (I : Type) := Digit ⊕ I
abbrev Sources (I : Type) := Bool → Option (Source I)

def sourceValue {I : Type} (z : I → Digit) : Source I → Digit := Sum.elim id z
def pinMatch {I : Type} (src : Sources I) (z : I → Digit) (r : Row) :=
  ∀ b v, src b = some v → col b r = sourceValue z v
def pass {I J : Type} (f : J → I ⊕ Cell) (z : I → Digit) (r : Row) : J → Digit :=
  fun j => (f j).elim z (fun c => c r)

inductive Script (t : ℕ) : Type → Type 1
  | halt {I} : Script t I
  | readAt {I} (i : Fin t) (v : Source I) : Script t I
  | fork {I} (a b : Script t I) : Script t I
  | gate {I J} (fj : Fintype J) (src : Sources I) (send : J → I ⊕ Cell) (next : Script t J) : Script t I

variable {t : ℕ} {I : Type}

def Script.steps : {I : Type} → Script t I → ℕ
  | _,.halt | _,.readAt .. => 1
  | _,.fork l r => 1 + l.steps + r.steps
  | _,.gate _ _ _ c => 1 + c.steps

def Script.Within {I : Type} [Fintype I] (C : Script t I) (d : ℕ) : Prop :=
  Fintype.card I ≤ d ∧
  match C with
  | .halt | .readAt .. => True
  | .fork l r => l.Within d ∧ r.Within d
  | .gate fj _ _ c => letI := fj; c.Within d

def Script.uses (i : Fin t) : {I : Type} → Script t I → ℕ
  | _,.halt => 0
  | _,.readAt j _ => if i = j then 1 else 0
  | _,.fork l r => l.uses i + r.uses i
  | _,.gate _ _ _ c => c.uses i

def Script.Run {I : Type} (C : Script t I) (x : Fin t → Digit) (z : I → Digit) : Type :=
  match C with
  | .halt => PUnit
  | .readAt i v => PLift (x i = sourceValue z v)
  | .fork l r => l.Run x z × r.Run x z
  | .gate _ src send c => (r : {r : Row // pinMatch src z r}) × c.Run x (pass send z r.val)

def zeros {I : Type} : Sources I := fun _ => some (.inl 0)

theorem pinMatch_iff {I : Type} {s : Sources I} {z : I → Digit} {r : Row} :
    pinMatch s z r ↔
      (∀ v, s false = some v → r.1 = sourceValue z v) ∧
      (∀ v, s true = some v → r.2 = sourceValue z v) := by
  constructor
  · intro h; exact ⟨h false,h true⟩
  · rintro ⟨h,k⟩ (_|_)
    · exact h
    · exact k

def opSrc {I : Type} (a b : Source I) : Sources I := fun k => some (if k then b else a)

theorem pinMatch_op (z : I → Digit) (a b : Source I) (r : Row) :
    pinMatch (opSrc a b) z r ↔ r = (sourceValue z a,sourceValue z b) := by
  rw [pinMatch_iff]
  simp [opSrc,Prod.ext_iff]

def Script.op {J} [Fintype J] (a b : Source I) (f : J → I ⊕ Cell) (c : Script t J) :=
  Script.gate inferInstance (opSrc a b) f c

def Script.opEquiv {J} [Fintype J] (a b : Source I) (f : J → I ⊕ Cell) (c : Script t J)
    (x : Fin t → Digit) (z : I → Digit) :
    (op a b f c).Run x z ≃ c.Run x (pass f z (sourceValue z a,sourceValue z b)) where
  toFun := fun ⟨r,y⟩ => (by
    obtain e := (pinMatch_op z a b r.val).mp r.prop
    exact e ▸ y)
  invFun y := ⟨⟨_,(pinMatch_op _ _ _ _).mpr rfl⟩,y⟩
  left_inv := by
    rintro ⟨⟨r,hr⟩,y⟩
    obtain rfl := (pinMatch_op z a b r).mp hr
    rfl
  right_inv _ := rfl

def Script.rewire {J} [Fintype J] (f : J → I) (c : Script t J) : Script t I :=
  op (.inl 0) (.inl 0) (fun j => .inl (f j)) c

def Script.rewireEquiv {J} [Fintype J] (f : J → I) (c : Script t J)
    (x : Fin t → Digit) (z : I → Digit) : (rewire f c).Run x z ≃ c.Run x (z ∘ f) :=
  opEquiv ..

def Script.fresh {J} [Fintype J] (f : J → I ⊕ Unit) (c : Script t J) : Script t I :=
  .gate inferInstance (fun b => if b then some (.inl 0) else none)
    (fun j => (f j).elim Sum.inl (fun _ => .inr Prod.fst)) c

def freshEnv {I J : Type} (f : J → I ⊕ Unit) (z : I → Digit) (d : Digit) : J → Digit :=
  fun j => (f j).elim z (fun _ => d)

def Script.freshEquiv {J} [Fintype J] (f : J → I ⊕ Unit) (c : Script t J)
    (x : Fin t → Digit) (z : I → Digit) :
    (fresh f c).Run x z ≃ (d : Digit) × c.Run x (freshEnv f z d) := by
  let src : Sources I := fun b => if b then some (.inl 0) else none
  let send : J → I ⊕ Cell := fun j => (f j).elim Sum.inl (fun _ => .inr Prod.fst)
  have env (r : Row) : pass send z r = freshEnv f z r.1 := by
    funext j
    cases h : f j <;> simp [pass,send,h,freshEnv]
  have ok (r : Row) : pinMatch src z r ↔ r.2 = 0 := by
    rw [pinMatch_iff]; simp [src,sourceValue]
  change ((r : {r : Row // pinMatch src z r}) × c.Run x (pass send z r.val)) ≃ _
  let e : {r : Row // pinMatch src z r} ≃ Digit :=
    { toFun := fun r => r.val.1
      invFun := fun d => ⟨(d,0),(ok _).mpr rfl⟩
      left_inv := fun r => Subtype.ext (Prod.ext rfl ((ok _).mp r.prop).symm)
      right_inv := fun _ => rfl }
  exact Equiv.sigmaCongr e (fun r => Equiv.cast (congrArg (c.Run x) (env r.val)))

end PEqualNP.Outside.L_pcx_690

namespace PEqualNP.Outside.L_pcx_690

variable {t : ℕ} {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

structure Prefix (C : Script t I) (D : Script t J) (cap fee : ℕ)
    (f : (I → Digit) → J → Digit) : Prop where
  steps : C.steps ≤ D.steps + fee
  space : D.Within cap → C.Within cap
  uses : ∀ i, C.uses i = D.uses i
  run : ∀ x z, Nonempty (C.Run x z ≃ D.Run x (f z))

theorem Prefix.join {C : Script t I} {D : Script t J} {E : Script t L}
    {cap a b f g} (h : Prefix C D cap a f) (k : Prefix D E cap b g) :
    Prefix C E cap (a+b) (g ∘ f) where
  steps := by have := h.steps; have := k.steps; omega
  space := h.space ∘ k.space
  uses i := (h.uses i).trans (k.uses i)
  run x z := ⟨(h.run x z).some.trans (k.run x _).some⟩

theorem Prefix.adjust {C : Script t I} {D : Script t J} {cap a b f g}
    (h : Prefix C D cap a f) (hk : a ≤ b) (he : ∀ z, f z = g z) :
    Prefix C D cap b g where
  steps := h.steps.trans (Nat.add_le_add_left hk _)
  space := h.space
  uses := h.uses
  run x z := he z ▸ h.run x z

theorem prefix_op {cap} (hi : Fintype.card I ≤ cap) (a b : Source I)
    (f : J → I ⊕ Cell) (D : Script t J) :
    Prefix (Script.op a b f D) D cap 1
      (fun z => pass f z (sourceValue z a,sourceValue z b)) where
  steps := by simp [Script.op,Script.steps,Nat.add_comm]
  space h := ⟨hi,h⟩
  uses _ := rfl
  run x z := ⟨Script.opEquiv a b f D x z⟩

theorem prefix_rewire {cap} (hi : Fintype.card I ≤ cap) (f : J → I) (D : Script t J) :
    Prefix (Script.rewire f D) D cap 1 (fun z => z ∘ f) :=
  prefix_op hi _ _ _ _

def accEnv (z : I → Digit) (a : Digit) : Option I → Digit := Option.elim' a z

theorem accumulate {cap} (hc : Fintype.card I + 1 ≤ cap) (c : I → K)
    (s : Finset I) (D : Script t (Option I)) :
    ∃ C : Script t (Option I), Prefix C D cap s.card
      (fun z => accEnv (fun i => z (some i)) (z none + ∑ i ∈ s, c i * z (some i))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨D,⟨by simp, id, fun _ => rfl, ?_⟩⟩
    intro x z
    have e : z = accEnv (fun i => z (some i)) (z none + ∑ i ∈ (∅ : Finset I), c i * z (some i)) := by
      funext i
      cases i <;> simp [accEnv]
    exact ⟨Equiv.cast (congrArg (D.Run x) e)⟩
  | @insert i s hi ih =>
    obtain ⟨C,h⟩ := ih
    let send : Option I → Option I ⊕ Cell :=
      fun o => o.elim (.inr (fun r => r.1 + c i * r.2)) (fun j => .inl (some j))
    let P := Script.op (.inr none) (.inr (some i)) send C
    have k := prefix_op (show Fintype.card (Option I) ≤ cap by simpa using hc)
      (.inr none) (.inr (some i)) send C
    refine ⟨P,(k.join h).adjust (by simp [hi,Nat.add_comm]) ?_⟩
    intro z
    funext o
    cases o with
    | none => simp [send,pass,accEnv,sourceValue,Finset.sum_insert hi,add_assoc]
    | some => rfl

theorem linear_step {cap} (hc : Fintype.card I + 1 ≤ cap) (c : I → K)
    (f : J → Option I) (D : Script t J) :
    ∃ C : Script t I, Prefix C D cap (Fintype.card I + 2)
      (fun z => accEnv z (∑ i, c i * z i) ∘ f) := by
  classical
  have hr := prefix_rewire (show Fintype.card (Option I) ≤ cap by simpa using hc) f D
  obtain ⟨A,ha⟩ := accumulate hc c Finset.univ (Script.rewire f D)
  let send : Option I → I ⊕ Cell := fun o => o.elim (.inr (fun _ => 0)) Sum.inl
  let C := Script.op (.inl 0) (.inl 0) send A
  have h0 := prefix_op (show Fintype.card I ≤ cap by omega) (.inl 0) (.inl 0) send A
  refine ⟨C,((h0.join ha).join hr).adjust (by simp; omega) ?_⟩
  intro z
  funext j
  show (accEnv _ _ (f j)) = (accEnv _ _ (f j))
  cases h : f j <;> simp [accEnv,pass,send,sourceValue]

end PEqualNP.Outside.L_pcx_690

namespace PEqualNP.Outside.L_pcx_690

open Submodule
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
abbrev Form (V : Type) [AddCommGroup V] [Module K V] := Module.Dual K V

def readForms (B : Finset (Form V)) (w : V) : B → Digit := fun i => i.val w

theorem exchange_one (W : Submodule K (Form V)) {B T : Finset (Form V)}
    (ht : LinearIndepOn K id (T : Set (Form V))) (s : ∀ v ∈ T, v ∈ span K (B : Set (Form V)))
    (bi : ∀ u ∈ B, u ∈ W) (hn : ¬ T ⊆ B) :
    letI := Classical.decEq (Form V)
    ∃ v ∈ T \ B, ∃ D : Finset (Form V),
      D ⊆ insert v B ∧ D.card ≤ Module.finrank K W ∧
      (∀ u ∈ T, u ∈ span K (D : Set (Form V))) ∧ (T \ D).card < (T \ B).card := by
  classical
  obtain ⟨v,htv,hbv⟩ := Finset.not_subset.mp hn
  let A := insert v (T ∩ B)
  have ha : A ⊆ T := Finset.insert_subset htv Finset.inter_subset_left
  have hb : A ⊆ insert v B := Finset.insert_subset_insert _ Finset.inter_subset_right
  have hi : LinearIndepOn K id (A : Set (Form V)) := ht.mono ha
  obtain ⟨D,hD,hAD,hsp,hli⟩ := exists_linearIndepOn_id_extension hi (Finset.coe_subset.mpr hb)
  let D' := ((insert v B).finite_toSet.subset hD).toFinset
  have hD' : (D' : Set (Form V)) = D := Set.Finite.coe_toFinset _
  refine ⟨v,Finset.mem_sdiff.mpr ⟨htv,hbv⟩,D', ?_,?_,?_,?_⟩
  · exact Finset.coe_subset.mp (hD' ▸ hD)
  · have hli' : LinearIndepOn K id (D' : Set (Form V)) := hD' ▸ hli
    rw [← finrank_span_finset_eq_card hli']
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    intro u hu
    rcases Finset.mem_insert.mp (hD (hD' ▸ hu)) with rfl | hh
    · exact (span_le.mpr bi) (s _ htv)
    · exact bi _ hh
  · intro u hu
    rw [hD']
    apply (span_le.mpr (fun y hy => hsp (Finset.mem_insert_of_mem hy)) : span K (B : Set (Form V)) ≤ span K D)
    exact s _ hu
  · apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    have ad : A ⊆ D' := Finset.coe_subset.mp (hD' ▸ hAD)
    constructor
    · intro y hy
      obtain ⟨hty,hdy⟩ := Finset.mem_sdiff.mp hy
      exact Finset.mem_sdiff.mpr ⟨hty,fun hby => hdy (ad (Finset.mem_insert_of_mem
        (Finset.mem_inter.mpr ⟨hty,hby⟩)))⟩
    · intro e
      have : v ∈ T \ D' := e ▸ (Finset.mem_sdiff.mpr ⟨htv,hbv⟩ : v ∈ T \ B)
      exact (Finset.mem_sdiff.mp this).2 (ad (Finset.mem_insert_self ..))

theorem transfer_forms {t cap : ℕ} (W : Submodule K (Form V)) (B T : Finset (Form V)) (C : Script t T)
    (hc : Module.finrank K W + 1 ≤ cap) (hb : B.card ≤ Module.finrank K W)
    (bi : ∀ u ∈ B, u ∈ W)
    (ht : LinearIndepOn K id (T : Set (Form V))) (hs : ∀ v ∈ T, v ∈ span K (B : Set (Form V))) :
    letI := Classical.decEq (Form V)
    ∃ (D : Script t B) (f : (B → Digit) → T → Digit),
      Prefix D C cap (1 + (T \ B).card * (Module.finrank K W + 2)) f ∧
      ∀ w, f (readForms B w) = readForms T w := by
  classical
  by_cases h : T ⊆ B
  · let g : T → B := fun i => ⟨i.val,h i.prop⟩
    refine ⟨Script.rewire g C,fun z => z ∘ g,?_,fun _ => rfl⟩
    apply (prefix_rewire (by simpa using hb.trans (by omega : Module.finrank K W ≤ cap)) g C).adjust
    · omega
    · intro _; rfl
  · obtain ⟨v,hv,D,hd,hcD,hsD,hlt⟩ := exchange_one W ht hs bi h
    obtain ⟨A,f,hA,hf⟩ := transfer_forms W D T C hc hcD (by
      intro u hu
      rcases Finset.mem_insert.mp (hd hu) with rfl | hh
      · exact (span_le.mpr bi) (hs _ (Finset.mem_sdiff.mp hv).1)
      · exact bi _ hh) ht hsD
    obtain ⟨c,he⟩ := Submodule.mem_span_finset'.mp (hs v (Finset.mem_sdiff.mp hv).1)
    let send : D → Option B := fun j => if e : j.val ∈ B then some ⟨j.val,e⟩ else none
    obtain ⟨P,hP⟩ := linear_step (show Fintype.card B + 1 ≤ cap by simpa using (by omega : B.card+1 ≤ cap)) c send A
    refine ⟨P,_,(hP.join hA).adjust ?_ (fun _ => rfl),?_⟩
    · have hk : (T \ D).card + 1 ≤ (T \ B).card := hlt
      have hmul := Nat.mul_le_mul_right (Module.finrank K W + 2) hk
      rw [Nat.add_mul,one_mul] at hmul
      simp only [Fintype.card_coe]
      omega
    · intro w
      apply Eq.trans _ (hf w)
      apply congrArg f
      funext j
      have sum : ∑ i : B, c i * i.val w = v w := by
        simpa [LinearMap.sum_apply] using congrArg (fun a : Form V => a w) he
      by_cases e : j.val ∈ B
      · simp [send,e,readForms,accEnv]
      · have hj : j.val = v := (Finset.mem_insert.mp (hd j.prop)).resolve_right e
        change accEnv (readForms B w) _ (send j) = j.val w
        rw [show send j = none by simp [send,e],hj]
        exact sum
termination_by (T \ B).card
decreasing_by exact hlt

end PEqualNP.Outside.L_pcx_690

namespace PEqualNP.Outside.L_pcx_690

open Submodule
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem forms_surjective {B : Finset (Form V)} (hi : LinearIndepOn K id (B : Set (Form V))) :
    Function.Surjective (readForms B) := by
  intro z
  obtain ⟨D,hD,hBD,hspan,hI⟩ := exists_linearIndepOn_id_extension hi (Set.subset_univ _)
  let b : Module.Basis D K (Form V) := Module.Basis.mk (v := fun i : D => i.val) hI
    (by rw [Subtype.range_coe]; exact fun w _ => hspan (Set.mem_univ w))
  let zz : D → K := fun i => if h : i.val ∈ B then z ⟨i.val,h⟩ else 0
  let g : Form V →ₗ[K] K := b.constr K zz
  refine ⟨(Module.evalEquiv K V).symm g,?_⟩
  funext i
  change i.val ((Module.evalEquiv K V).symm g) = z i
  rw [Module.apply_evalEquiv_symm_apply]
  let j : D := ⟨i.val,hBD i.prop⟩
  have hj : b j = i.val := congrFun (Module.Basis.coe_mk ..) j
  calc
    g i.val = g (b j) := congrArg g hj.symm
    _ = zz j := b.constr_basis ..
    _ = z i := dite_eq_left i.prop

omit [FiniteDimensional K V] in
theorem read_eq_quot {P : Submodule K V} {B : Finset (Form V)}
    (hs : span K (B : Set (Form V)) = P.dualAnnihilator) (u v : V) :
    readForms B u = readForms B v ↔ P.mkQ u = P.mkQ v := by
  change _ ↔ Submodule.Quotient.mk u = (Submodule.Quotient.mk v : V ⧸ P)
  rw [Submodule.Quotient.eq]
  constructor
  · intro he
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff P _).mp
    intro a ha
    rw [← hs] at ha
    obtain ⟨c,rfl⟩ := Submodule.mem_span_finset'.mp ha
    have zero (i : B) : i.val (u-v) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrFun he i)
    simp [LinearMap.sum_apply,zero]
  · intro h
    funext i
    apply sub_eq_zero.mp
    have hi : i.val ∈ P.dualAnnihilator := hs ▸ subset_span i.prop
    exact (map_sub i.val u v) ▸ (Submodule.mem_dualAnnihilator _).mp hi _ h

omit [FiniteDimensional K V] in
theorem extend_forms [Finite (Form V)] (W : Submodule K (Form V))
    (B : Finset (Form V)) (hi : LinearIndepOn K id (B : Set (Form V)))
    (hb : ∀ a ∈ B, a ∈ W) :
    ∃ D : Finset (Form V), B ⊆ D ∧ LinearIndepOn K id (D : Set (Form V)) ∧
      span K (D : Set (Form V)) = W := by
  obtain ⟨S,hSW,hBS,hs,hI⟩ := exists_linearIndepOn_id_extension hi (t := (W : Set (Form V))) hb
  let D := S.toFinite.toFinset
  have he : (D : Set (Form V)) = S := Set.Finite.coe_toFinset _
  exact ⟨D, Finset.coe_subset.mp (he ▸ hBS), he ▸ hI,
    by rw [he]; exact le_antisymm (span_le.mpr hSW) hs⟩

variable {t : ℕ} {U : Submodule K (Fin t → K)}

def fits (S : Finset (Fin t)) (B : Finset (Form U)) (x : Fin t → K) (z : B → Digit) :=
  ∃ w : U, agrees w.val x S ∧ readForms B w = z

structure Realizes (S : Finset (Fin t)) (B : Finset (Form U)) (C : Script t B) : Prop where
  run : ∀ x z, Nonempty (C.Run x z) ↔ fits S B x z
  unique : ∀ x z, Subsingleton (C.Run x z)

theorem fits_quot {S : Finset (Fin t)} {B : Finset (Form U)} {P : Submodule K U}
    (h : span K (B : Set (Form U)) = P.dualAnnihilator) (x : Fin t → K) (u : U) :
    fits S B x (readForms B u) ↔ reflects P (P.mkQ u) x S := by
  constructor
  · rintro ⟨v,hv,he⟩
    exact ⟨v,(read_eq_quot h _ _).mp he,hv⟩
  · rintro ⟨v,he,hv⟩
    exact ⟨v,hv,(read_eq_quot h _ _).mpr he⟩

theorem local_read_unique {S : Finset (Fin t)} {D : Finset (Form U)} {x : Fin t → K}
    (h : ∀ a ∈ D, a ∈ (Loc U Sᶜ).dualAnnihilator)
    {w v : U} (hw : agrees w.val x S) (hv : agrees v.val x S) :
    readForms D w = readForms D v := by
  have hloc : w-v ∈ Loc U Sᶜ := by
    intro i hi
    have hi' : i ∈ S := by simpa using hi
    exact sub_eq_zero.mpr ((hw i hi').trans (hv i hi').symm)
  funext i
  apply sub_eq_zero.mp
  exact (map_sub i.val w v) ▸ (Submodule.mem_dualAnnihilator _).mp (h _ i.prop) _ hloc

theorem fill_forms {S : Finset (Fin t)} (B D : Finset (Form U)) (hBD : B ⊆ D)
    (hD : ∀ a ∈ D, a ∈ (Loc U Sᶜ).dualAnnihilator) {cap : ℕ} (hc : D.card ≤ cap)
    (A : Script t D) (ha : Realizes S D A) :
    ∃ C : Script t B, Realizes S B C ∧ C.steps ≤ A.steps + (D \ B).card ∧
      (A.Within cap → C.Within cap) ∧ ∀ i, C.uses i = A.uses i := by
  classical
  by_cases h : D ⊆ B
  · obtain rfl := Finset.Subset.antisymm hBD h
    exact ⟨A,ha,by simp,id,fun _ => rfl⟩
  · obtain ⟨v,hv,hb⟩ := Finset.not_subset.mp h
    let B' := insert v B
    have hsub : B' ⊆ D := Finset.insert_subset hv hBD
    have hlt : (D \ B').card < (D \ B).card := by
      apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset_sdiff_right D (Finset.subset_insert v B),?_⟩)
      intro e
      have k : v ∈ D \ B' := e ▸ (Finset.mem_sdiff.mpr ⟨hv,hb⟩ : v ∈ D \ B)
      exact (Finset.mem_sdiff.mp k).2 (Finset.mem_insert_self ..)
    obtain ⟨C,hr,hc',hw,hu⟩ := fill_forms B' D hsub hD hc A ha
    let send : B' → B ⊕ Unit := fun i => if e : i.val ∈ B then .inl ⟨i.val,e⟩ else .inr ()
    let E := Script.fresh send C
    have same (w : U) (z : B → Digit) (d : Digit) :
        readForms B' w = freshEnv send z d ↔ readForms B w = z ∧ v w = d := by
      constructor
      · intro k
        constructor
        · funext i
          simpa [send,readForms,freshEnv,i.prop] using congrFun k (⟨i.val,Finset.mem_insert_of_mem i.prop⟩ : B')
        · simpa [send,readForms,freshEnv,hb] using congrFun k (⟨v,Finset.mem_insert_self ..⟩ : B')
      · rintro ⟨k,rfl⟩
        funext i
        by_cases e : i.val ∈ B
        · simpa [send,readForms,freshEnv,e] using congrFun k (⟨i.val,e⟩ : B)
        · have ie := (Finset.mem_insert.mp i.prop).resolve_right e
          simp [send,readForms,freshEnv,ie,hb]
    refine ⟨E,⟨?_,?_⟩,?_,?_,fun i => hu i⟩
    · intro x z
      let eqv := Script.freshEquiv send C x z
      constructor
      · rintro ⟨y⟩
        obtain ⟨d,k⟩ := eqv y
        obtain ⟨w,hx,he⟩ := (hr.run _ _).mp ⟨k⟩
        exact ⟨w,hx,((same _ _ _).mp he).1⟩
      · rintro ⟨w,hx,hz⟩
        obtain ⟨k⟩ := (hr.run _ _).mpr ⟨w,hx,(same _ _ _).mpr ⟨hz,rfl⟩⟩
        exact ⟨eqv.symm ⟨v w,k⟩⟩
    · intro x z
      let eqv := Script.freshEquiv send C x z
      suffices hh : Subsingleton ((d : Digit) × C.Run x (freshEnv send z d)) from ⟨fun a b => eqv.injective (@Subsingleton.elim _ hh _ _)⟩
      constructor
      rintro ⟨d,a⟩ ⟨e,b⟩
      obtain ⟨w,hw,hw'⟩ := (hr.run _ _).mp ⟨a⟩
      obtain ⟨u,hu',hu''⟩ := (hr.run _ _).mp ⟨b⟩
      have hk := congrFun (local_read_unique hD hw hu') (⟨v,hv⟩ : D)
      have de : d = e := ((same _ _ _).mp hw').2.symm.trans (hk.trans ((same _ _ _).mp hu'').2)
      subst e
      let _ := hr.unique x (freshEnv send z d)
      congr 1
      exact Subsingleton.elim _ _
    · change 1 + C.steps ≤ _
      omega
    · intro k
      exact ⟨by simpa using (Finset.card_le_card hBD).trans hc,hw k⟩
termination_by (D \ B).card
decreasing_by exact hlt

end PEqualNP.Outside.L_pcx_690

namespace PEqualNP.Outside.L_pcx_690

open Submodule
open scoped Classical

variable {t p : ℕ} {U : Submodule K (Fin t → K)}

def Hierarchy.nodes {S : Finset (Fin t)} (T : Hierarchy U p S) : ℕ :=
  match T with
  | .empty | .leaf _ => 1
  | .fork _ _ l r => 1+l.nodes+r.nodes

abbrev Width {t : ℕ} (U : Submodule K (Fin t → K)) (S : Finset (Fin t)) :=
  (edgeK U S).dualAnnihilator

def coordinate (i : Fin t) : Form U := (LinearMap.proj i).comp U.subtype

theorem leaf_space (one : (fun _ => (1 : K)) ∈ U) (i : Fin t) :
    (Loc U ({i} : Finset (Fin t))ᶜ).dualAnnihilator = K ∙ (coordinate i : Form U) := by
  let ones : U := ⟨_,one⟩
  apply le_antisymm
  · intro f hf
    apply Submodule.mem_span_singleton.mpr
    refine ⟨f ones,?_⟩
    ext u
    have hloc : u - u.val i • ones ∈ Loc U ({i} : Finset (Fin t))ᶜ := by
      intro j hj
      have h : j = i := by simpa using hj
      subst j
      change u.val i - u.val i * (1 : K) = 0
      simp
    have h := (mem_dualAnnihilator _).mp hf _ hloc
    rw [map_sub,map_smul,sub_eq_zero] at h
    change f ones * u.val i = f u
    rw [h,smul_eq_mul,mul_comm]
  · apply span_le.mpr
    rintro f (rfl : f = _)
    exact (mem_dualAnnihilator _).mpr (fun v hv => hv i (by simp))

theorem coord_ne (one : (fun _ => (1 : K)) ∈ U) (i : Fin t) :
    (coordinate i : Form U) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg (fun f : Form U => f (⟨_,one⟩ : U)) h : (1 : K) = 0)

def budget (p : ℕ) := 20*(p+1)^2

structure Builds {S : Finset (Fin t)} (T : Hierarchy U p S) (B : Finset (Form U))
    (C : Script t B) : Prop extends Realizes S B C where
  space : C.Within (p+2)
  fee : C.steps ≤ budget p * T.nodes
  terminals : ∀ i, C.uses i = if i ∈ S then 1 else 0

theorem coord_body {i : Fin t} (D : Finset (Form U))
    (hd : span K (D : Set (Form U)) = K ∙ coordinate i) (hc : D.card ≤ 1)
    (hi : LinearIndepOn K id (D : Set (Form U))) :
    ∃ A : Script t D, Realizes {i} D A ∧ A.Within (p+2) ∧ A.steps ≤ 4 ∧
      ∀ k, A.uses k = if k ∈ ({i} : Finset (Fin t)) then 1 else 0 := by
  have h : coordinate i ∈ span K (D : Set (Form U)) := hd ▸ Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨c,he⟩ := Submodule.mem_span_finset'.mp h
  let last : Script t Unit := .readAt i (.inr ())
  obtain ⟨A,hA⟩ := linear_step (show Fintype.card D + 1 ≤ p+2 by simpa using (by omega : D.card+1≤p+2))
    c (fun _ : Unit => none) last
  refine ⟨A,⟨?_,?_⟩,hA.space ⟨by simp, trivial⟩,?_,?_⟩
  · intro x z
    obtain ⟨w,rfl⟩ := forms_surjective hi z
    have eqv := (hA.run x (readForms D w)).some
    have hsum (u : U) : ∑ j : D, c j * j.val u = u.val i := by
      simpa [coordinate,LinearMap.sum_apply] using congrArg (fun f : Form U => f u) he
    have hh : Nonempty (A.Run x (readForms D w)) ↔ x i = w.val i := by
      rw [Equiv.nonempty_congr eqv]
      change Nonempty (PLift (x i = ∑ j : D, c j * j.val w)) ↔ _
      rw [hsum]
      simp
    rw [hh]
    constructor
    · intro e; exact ⟨w,by simpa [agrees] using e.symm,rfl⟩
    · rintro ⟨v,hv,hread⟩
      have e := congrArg (fun z : D → Digit => ∑ j, c j * z j) hread
      change (∑ j : D, c j * j.val v) = ∑ j : D, c j * j.val w at e
      rw [hsum,hsum] at e
      exact (hv i (Finset.mem_singleton_self i)).symm.trans e
  · intro x z
    let V := (accEnv z (∑ i, c i * z i) ∘ fun _ : Unit => none)
    let _ : Subsingleton (last.Run x V) := inferInstanceAs (Subsingleton (PLift _))
    exact (hA.run x z).some.injective.subsingleton
  · have hh := hA.steps
    change A.steps ≤ 1 + (Fintype.card D + 2) at hh
    simp only [Fintype.card_coe] at hh
    omega
  · intro k
    rw [hA.uses]
    simp [last,Script.uses]

set_option maxHeartbeats 800000 in
theorem branch_body {A B : Finset (Fin t)} (hd : Disjoint A B)
    {LA : Hierarchy U p A} {RB : Hierarchy U p B}
    (hwidth : Module.finrank K (U ⧸ forkK U A B) ≤ p)
    (D L R : Finset (Form U)) (hD : LinearIndepOn K id (D : Set (Form U)))
    (hDs : span K (D : Set (Form U)) = (forkK U A B).dualAnnihilator)
    (hL : LinearIndepOn K id (L : Set (Form U))) (hLs : span K (L : Set (Form U)) = Width U A)
    (hR : LinearIndepOn K id (R : Set (Form U))) (hRs : span K (R : Set (Form U)) = Width U B)
    (a : Script t L) (b : Script t R) (ha : Builds LA L a) (hb : Builds RB R b) :
    ∃ C : Script t D, Realizes (A ∪ B) D C ∧ C.Within (p+2) ∧
      C.steps ≤ a.steps+b.steps+2*(1+p*(p+2))+1 ∧
      ∀ i, C.uses i = if i ∈ A ∪ B then 1 else 0 := by
  let _ : DecidableEq (Form U) := Classical.decEq _
  let W := (forkK U A B).dualAnnihilator
  have dw : Module.finrank K W ≤ p := (Subspace.quotEquivAnnihilator _).finrank_eq.symm.le.trans hwidth
  change span K (D : Set (Form U)) = W at hDs
  have cd : D.card = Module.finrank K W := by rw [← hDs,finrank_span_finset_eq_card hD]
  have memD (v) (hv : v ∈ D) : v ∈ W := hDs ▸ subset_span hv
  have li : Width U A ≤ W := dualAnnihilator_anti (fork_le_left U hd)
  have ri : Width U B ≤ W := dualAnnihilator_anti (fork_le_right U hd)
  obtain ⟨l,f,hl,fl⟩ := transfer_forms W D L a (by omega : Module.finrank K W+1≤p+2) cd.le memD hL
    (fun v hv => hDs ▸ li (hLs ▸ subset_span hv))
  obtain ⟨r,g,hr,gr⟩ := transfer_forms W D R b (by omega : Module.finrank K W+1≤p+2) cd.le memD hR
    (fun v hv => hDs ▸ ri (hRs ▸ subset_span hv))
  refine ⟨.fork l r,⟨?_,?_⟩,⟨by simpa using (by omega : D.card ≤ p+2),hl.space ha.space,hr.space hb.space⟩,?_,?_⟩
  · intro x z
    obtain ⟨w,rfl⟩ := forms_surjective hD z
    change Nonempty (l.Run x _ × r.Run x _) ↔ _
    rw [nonempty_prod, Equiv.nonempty_congr (hl.run _ _).some, Equiv.nonempty_congr (hr.run _ _).some,
      fl,gr,ha.run,hb.run,fits_quot hLs,fits_quot hRs,fits_quot hDs]
    exact (fork_reflects_iff hd ((forkK U A B).mkQ w) x).symm
  · intro x z
    let _ := ha.unique x (f z)
    let _ := hb.unique x (g z)
    let _ : Subsingleton (l.Run x z) := (hl.run _ _).some.injective.subsingleton
    let _ : Subsingleton (r.Run x z) := (hr.run _ _).some.injective.subsingleton
    exact inferInstanceAs (Subsingleton (l.Run x z × r.Run x z))
  · have hcl := (Finset.card_le_card (Finset.sdiff_subset (s := L) (t := D))).trans
      (show L.card ≤ Module.finrank K W by rw [← finrank_span_finset_eq_card hL,hLs]; exact Submodule.finrank_mono li)
    have hcr := (Finset.card_le_card (Finset.sdiff_subset (s := R) (t := D))).trans
      (show R.card ≤ Module.finrank K W by rw [← finrank_span_finset_eq_card hR,hRs]; exact Submodule.finrank_mono ri)
    have pl := Nat.mul_le_mul (hcl.trans dw) (Nat.add_le_add_right dw 2)
    have pr := Nat.mul_le_mul (hcr.trans dw) (Nat.add_le_add_right dw 2)
    have hp := hl.steps.trans (Nat.add_le_add_left (Nat.add_le_add_left pl 1) _)
    have hq := hr.steps.trans (Nat.add_le_add_left (Nat.add_le_add_left pr 1) _)
    change 1+l.steps+r.steps ≤ _
    omega
  · intro i
    simp only [Script.uses,hl.uses,hr.uses,ha.terminals,hb.terminals,Finset.mem_union]
    have sep (hh : i ∈ A) : i ∉ B := Finset.disjoint_left.mp hd hh
    split_ifs <;> tauto

end PEqualNP.Outside.L_pcx_690

namespace PEqualNP.Outside.L_pcx_690

open Submodule
open scoped Classical

variable {t p : ℕ} {U : Submodule K (Fin t → K)}

theorem bounded_basis (W : Submodule K (Form U)) :
    ∃ B : Finset (Form U), LinearIndepOn K id (B : Set (Form U)) ∧ span K (B : Set (Form U)) = W := by
  let _ : Finite (Form U) := Finite.of_injective (fun f : Form U => (f : U → K)) DFunLike.coe_injective
  obtain ⟨D,_,hi,hs⟩ := extend_forms W ∅ (by simp) (by simp)
  exact ⟨D,hi,hs⟩

theorem budget_min (p : ℕ) : 5 ≤ budget p :=
  (by decide : 5 ≤ 20).trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))

theorem build_tree {S : Finset (Fin t)} (one : (fun _ => (1 : K)) ∈ U)
    (T : Hierarchy U p S) (B : Finset (Form U))
    (hB : LinearIndepOn K id (B : Set (Form U))) (hBs : span K (B : Set (Form U)) = Width U S) :
    ∃ C : Script t B, Builds T B C := by
  let _ : Finite (Form U) := Finite.of_injective (fun f : Form U => (f : U → K)) DFunLike.coe_injective
  induction T generalizing B with
  | empty =>
    have topLoc : Loc U (∅ : Finset (Fin t))ᶜ = ⊤ := by ext; simp [Loc]
    have z : Width U ∅ = ⊥ := by unfold Width edgeK; rw [topLoc]; simp
    have cb : B.card = 0 := by rw [← finrank_span_finset_eq_card hB,hBs,z,finrank_bot]
    refine ⟨.halt,⟨⟨?_,fun _ _ => inferInstanceAs (Subsingleton PUnit)⟩,⟨by simp [cb],trivial⟩,?_,?_⟩⟩
    · intro x z'
      obtain ⟨w,hw⟩ := forms_surjective hB z'
      exact ⟨fun _ => ⟨w,by simp [agrees],hw⟩,fun _ => ⟨PUnit.unit⟩⟩
    · change 1 ≤ budget p * 1
      simpa using (by decide : 1 ≤ 5).trans (budget_min p)
    · intro i; simp [Script.uses]
  | leaf i =>
    let W := (Loc U ({i} : Finset (Fin t))ᶜ).dualAnnihilator
    have wEq : W = K ∙ coordinate i := leaf_space one i
    have wr : Module.finrank K W = 1 := wEq ▸ finrank_span_singleton (coord_ne one i)
    have bW : Width U {i} ≤ W := dualAnnihilator_anti le_sup_right
    obtain ⟨D,hBD,hD,hDs⟩ := extend_forms W B hB (fun a ha => bW (hBs ▸ subset_span ha))
    have cd : D.card = 1 := by rw [← finrank_span_finset_eq_card hD,hDs,wr]
    obtain ⟨A,ha,hw,hm,hu⟩ := coord_body (p := p) D (hDs.trans wEq) cd.le hD
    obtain ⟨C,hr,len,space,uses⟩ := fill_forms B D hBD (fun a h => (hDs ▸ subset_span h : a ∈ W))
      (by omega : D.card ≤ p+2) A ha
    refine ⟨C,⟨hr,space hw,?_,fun i => (uses i).trans (hu i)⟩⟩
    have fee := Finset.card_le_card (Finset.sdiff_subset (s := D) (t := B))
    change C.steps ≤ budget p * 1
    rw [Nat.mul_one]
    apply le_trans _ (budget_min p)
    omega
  | @fork L R hd width left right il ir =>
    let W := (forkK U L R).dualAnnihilator
    have wr : Module.finrank K W ≤ p := (Subspace.quotEquivAnnihilator _).finrank_eq.symm.le.trans width
    have bW : Width U (L ∪ R) ≤ W := dualAnnihilator_anti (fork_le_parent U L R)
    obtain ⟨D,hBD,hD,hDs⟩ := extend_forms W B hB (fun a ha => bW (hBs ▸ subset_span ha))
    have cd : D.card ≤ p := by rw [← finrank_span_finset_eq_card hD,hDs]; exact wr
    obtain ⟨BL,li,ls⟩ := bounded_basis (Width U L)
    obtain ⟨BR,ri,rs⟩ := bounded_basis (Width U R)
    obtain ⟨a,ha⟩ := il BL li ls
    obtain ⟨b,hb⟩ := ir BR ri rs
    obtain ⟨A,hr,hs,hfee,hu⟩ := branch_body hd width D BL BR hD hDs li ls ri rs a b ha hb
    have inc : W ≤ (Loc U (L ∪ R)ᶜ).dualAnnihilator := dualAnnihilator_anti le_sup_right
    obtain ⟨C,hC,len,space,uses⟩ := fill_forms B D hBD (fun a h => inc (hDs ▸ subset_span h))
      (by omega : D.card ≤ p+2) A hr
    refine ⟨C,⟨hC,space hs,?_,fun i => (uses i).trans (hu i)⟩⟩
    change C.steps ≤ budget p * (1 + left.nodes + right.nodes)
    have fee := (Finset.card_le_card (Finset.sdiff_subset (s := D) (t := B))).trans cd
    have h1 := ha.fee
    have h2 := hb.fee
    have q : 2*(1+p*(p+2))+1+p ≤ budget p := by unfold budget; nlinarith
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega

theorem small_hierarchy (F : Finset (Finset (Fin t)))
    (hsplit : ∀ S ∈ F, 2 ≤ S.card → ∃ A ∈ F, ∃ B ∈ F,
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧ Module.finrank K (U ⧸ forkK U A B) ≤ p)
    (S : Finset (Fin t)) (hs : S ∈ F) :
    ∃ T : Hierarchy U p S, T.nodes ≤ if S.card = 0 then 1 else 2*S.card-1 := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases h : 2 ≤ S.card
  · obtain ⟨A,hA,B,hB,a,b,hd,rfl,hp⟩ := hsplit _ hs h
    have hc := Finset.card_union_of_disjoint hd
    have ha := Finset.card_pos.mpr a
    have hb := Finset.card_pos.mpr b
    obtain ⟨l,hl⟩ := ih A (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_union_left, fun e => by have := congrArg Finset.card e; omega⟩) hA
    obtain ⟨r,hr⟩ := ih B (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_union_right, fun e => by have := congrArg Finset.card e; omega⟩) hB
    refine ⟨.fork hd hp l r,?_⟩
    simp only [Hierarchy.nodes]
    split_ifs at * <;> omega
  · by_cases hz : S.card = 0
    · obtain rfl := Finset.card_eq_zero.mp hz
      exact ⟨.empty,by simp [Hierarchy.nodes]⟩
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      exact ⟨.leaf i,by simp [Hierarchy.nodes]⟩

theorem root_script (one : (fun _ => (1 : K)) ∈ U) (T : Hierarchy U p Finset.univ)
    (hsize : T.nodes ≤ 2*(t+1)) :
    let B : Finset (Form U) := ∅
    ∃ C : Script t B, C.Within (p+2) ∧ C.steps ≤ 40*(t+1)*(p+1)^2 ∧
      (∀ i, C.uses i = 1) ∧ (∀ x, Nonempty (C.Run x isEmptyElim) ↔ x ∈ U) ∧
      ∀ x, Subsingleton (C.Run x isEmptyElim) := by
  let B : Finset (Form U) := ∅
  have ht : Loc U Finset.univ = ⊤ := by ext; simp [Loc]
  have hb : span K (B : Set (Form U)) = Width U Finset.univ := by
    simp [B,Width,edgeK,ht]
  obtain ⟨C,hC⟩ := build_tree one T B (by simp [B]) hb
  refine ⟨C,hC.space,?_,fun i => by simpa using hC.terminals i,?_,fun x => hC.unique x _⟩
  · apply hC.fee.trans
    calc
      budget p * T.nodes ≤ budget p * (2*(t+1)) := Nat.mul_le_mul_left _ hsize
      _ = _ := by unfold budget; ring
  · intro x
    rw [hC.run]
    constructor
    · rintro ⟨w,hw,_⟩
      have e : w.val = x := funext (fun i => hw i (Finset.mem_univ _))
      exact e ▸ w.prop
    · intro hx
      exact ⟨⟨x,hx⟩,fun _ _ => rfl,funext (fun i => isEmptyElim i)⟩

end PEqualNP.Outside.L_pcx_690

namespace PEqualNP.Outside.L_pcx_690

abbrev Addr := ℕ × Cell
abbrev Ref := Digit ⊕ Addr

structure Instr (t : ℕ) where
  id : ℕ
  parent : ℕ
  live : Finset Addr
  inputs : Bool → Option Ref
  readout : Option (Fin t × Cell)

variable {I J : Type} {t : ℕ}

def bindSources (src : Sources I) (env : I → Addr) : Bool → Option Ref :=
  fun b => (src b).map (Sum.map id env)

noncomputable def instr [Fintype I] (j par : ℕ) (env : I → Addr) (src : Sources I)
    (readout : Option (Fin t × Cell)) : Instr t := by
  classical
  exact ⟨j,par,Finset.univ.image env,bindSources src env,readout⟩

def nextEnv (j : ℕ) (env : I → Addr) (send : J → I ⊕ Cell) : J → Addr :=
  fun k => (send k).elim env (Prod.mk j)

noncomputable def Script.emit {I : Type} [Fintype I] (C : Script t I) (j par : ℕ)
    (env : I → Addr) : List (Instr t) :=
  match C with
  | .halt => [instr j par env zeros none]
  | .readAt i v => [instr j par env (opSrc v (.inl 0)) (some (i,Prod.fst))]
  | .fork l r => (instr j par env zeros none) ::
      (l.emit (j+1) j env ++ r.emit (j+1+l.steps) j env)
  | .gate fj src send c => (instr j par env src none) ::
      (letI := fj; c.emit (j+1) j (nextEnv j env send))

theorem Script.ids {I} [fi : Fintype I] (C : Script t I) (j par) (env : I → Addr) :
    (C.emit j par env).map Instr.id = List.range' j C.steps := by
  induction C generalizing fi j par with
  | halt => rfl
  | readAt => rfl
  | fork l r hl hr =>
    simp only [emit,steps,List.map_cons,List.map_append,hl,hr,instr]
    rw [show 1+l.steps+r.steps = (l.steps+r.steps)+1 by omega, List.range'_succ]
    congr 1
    simp
  | gate fj src send c ih =>
    simp only [emit,steps,List.map_cons,ih,instr]
    rw [Nat.add_comm 1,List.range'_succ]

theorem Script.emit_len {I} [Fintype I] (C : Script t I) (j par) (env : I → Addr) :
    (C.emit j par env).length = C.steps := by simpa using congrArg List.length (C.ids j par env)

private theorem instr_bound [Fintype I] {cap} (h : Fintype.card I ≤ cap)
    (j par) (env : I → Addr) (src) (o : Option (Fin t × Cell)) :
    (instr j par env src o).live.card ≤ cap :=
  Finset.card_image_le.trans ((Finset.card_univ.trans_le h) : (Finset.univ : Finset I).card ≤ cap)

theorem Script.spaces {I} [fi : Fintype I] {C : Script t I} {cap}
    (hw : C.Within cap) (j par) (env : I → Addr) :
    ∀ e ∈ C.emit j par env, e.live.card ≤ cap := by
  classical
  induction C generalizing fi j par with
  | halt | readAt =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact instr_bound hw.1 ..
  | fork l r hl hr =>
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact instr_bound hw.1 ..
    · exact (List.mem_append.mp h).elim (hl hw.2.1 _ _ _ _) (hr hw.2.2 _ _ _ _)
  | gate fj src send c ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact instr_bound hw.1 ..
    · exact ih hw.2 _ _ _ _ h

def linkOK (a b : Instr t) : Prop :=
  b.parent = a.id ∧ a.id < b.id ∧ ∀ v ∈ b.live, v.1 = a.id ∨ v ∈ a.live

private theorem headCase [Fintype I] {j par : ℕ} {env : I → Addr} (src) (o : Option (Fin t × Cell)) :
      (instr j par env src o).id = j ∧ (instr j par env src o).parent = par ∧
      ∀ v ∈ (instr j par env src o).live, ∃ i, env i = v := by classical simp [instr]

theorem Script.linked {I} [fi : Fintype I] (C : Script t I) (j par) (env : I → Addr)
    (e : Instr t) (he : e ∈ C.emit j par env) :
    (e.id = j ∧ e.parent = par ∧ ∀ v ∈ e.live, ∃ i, env i = v) ∨
      ∃ a ∈ C.emit j par env, linkOK a e := by
  classical
  induction C generalizing fi j par with
  | halt => obtain rfl := List.mem_singleton.mp he; exact Or.inl (headCase ..)
  | readAt => obtain rfl := List.mem_singleton.mp he; exact Or.inl (headCase ..)
  | fork l r ih jh =>
    obtain rfl|he := List.mem_cons.mp he
    · exact Or.inl (headCase ..)
    · have branch (base) (hb : j < base) (cs : List (Instr t)) (sub : cs ⊆ (Script.fork l r).emit j par env)
          (h : (e.id = base ∧ e.parent = j ∧ ∀ v ∈ e.live, ∃ i, env i = v) ∨
            ∃ a ∈ cs, linkOK a e) : ∃ a ∈ (Script.fork l r).emit j par env, linkOK a e := by
        rcases h with ⟨hi,hp,h⟩ | ⟨a,hm,k⟩
        · refine ⟨_,List.mem_cons_self, hp, hi ▸ hb,?_⟩
          intro v hv
          obtain ⟨i,rfl⟩ := h v hv
          exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        · exact ⟨a, sub hm,k⟩
      apply Or.inr
      rcases List.mem_append.mp he with he | he
      · apply branch _ (by omega : j < j+1) (l.emit (j+1) j env) (fun _ hm => List.mem_cons_of_mem _ (List.mem_append_left _ hm))
        exact ih _ _ _ he
      · apply branch _ (by omega : j < j+1+l.steps) (r.emit (j+1+l.steps) j env) (fun _ hm => List.mem_cons_of_mem _ (List.mem_append_right _ hm))
        exact jh _ _ _ he
  | gate fj src send c ih =>
    obtain rfl|he := List.mem_cons.mp he
    · exact Or.inl (headCase ..)
    · rcases ih _ _ _ he with ⟨hi,hp,h⟩ | ⟨a,hm,k⟩
      · refine Or.inr ⟨_,List.mem_cons_self,hp,?_,?_⟩
        · change j < e.id; omega
        · intro v hv
          obtain ⟨i,rfl⟩ := h v hv
          cases h : send i with
          | inr g => exact Or.inl (by simp [nextEnv,h,instr])
          | inl u => exact Or.inr (by simp [nextEnv,h,instr])
      · exact Or.inr ⟨a,List.mem_cons_of_mem _ hm,k⟩

end PEqualNP.Outside.L_pcx_690

namespace PEqualNP.Outside.L_pcx_690

variable {t : ℕ}

def Instr.names (i : Fin t) (e : Instr t) : Bool := e.readout.any (fun p => p.1 == i)

theorem Script.count_names {I} [fi : Fintype I] (C : Script t I) (i : Fin t) (j par)
    (env : I → Addr) : (C.emit j par env).countP (Instr.names i) = C.uses i := by
  induction C generalizing fi j par with
  | halt => rfl
  | readAt k u =>
    by_cases h : i = k
    · subst k; simp [emit,uses,Instr.names,instr]
    · simp [emit,uses,Instr.names,instr,h,Ne.symm h]
  | fork l r hl hr => simp [emit,uses,instr,Instr.names,List.countP_append,← hl (j := j+1) (par := j) (env := env),
      ← hr (j := j+1+l.steps) (par := j) (env := env)]
  | gate fj src send c ih =>
    simpa [emit,uses,Instr.names,instr] using ih (fi := fj) (j+1) j (nextEnv j env send)

theorem Script.portsLive {I} [fi : Fintype I] (C : Script t I) (j par)
    (env : I → Addr) (e : Instr t) (he : e ∈ C.emit j par env)
    (b : Bool) (a : Addr) (ha : e.inputs b = some (.inr a)) : a ∈ e.live := by
  classical
  have head {I' : Type} [Fintype I'] (u : I' → Addr) (base parent : ℕ) (src) (o : Option (Fin t × Cell))
      (h : (instr base parent u src o).inputs b = some (.inr a)) : a ∈ (instr base parent u src o).live := by
    change (src b).map (Sum.map id u) = _ at h
    rcases k : src b with _ | c
    · simp [k] at h
    · rcases c with c | i
      · simp [k] at h
      · simp [k] at h
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩
  induction C generalizing fi j par with
  | halt | readAt => obtain rfl := List.mem_singleton.mp he; exact head _ _ _ _ _ ha
  | fork l r hl hr =>
    obtain rfl|h := List.mem_cons.mp he
    · exact head _ _ _ _ _ ha
    · exact (List.mem_append.mp h).elim (hl _ _ _) (hr _ _ _)
  | gate fj src send c ih =>
    obtain rfl|h := List.mem_cons.mp he
    · exact head _ _ _ _ _ ha
    · exact ih (fi := fj) _ _ _ h

def atAddr (s : ℕ → Row) (a : Addr) : Digit := a.2 (s a.1)

def Instr.holds (e : Instr t) (x : Fin t → Digit) (s : ℕ → Row) : Prop :=
  (∀ b v, e.inputs b = some v → col b (s e.id) = v.elim (fun c => c) (atAddr s)) ∧
  ∀ i g, e.readout = some (i,g) → x i = g (s e.id)

theorem instr_holds {I : Type} [Fintype I] (j par) (env : I → Addr) (src : Sources I)
    (o : Option (Fin t × Cell)) (x : Fin t → Digit) (s : ℕ → Row) :
    (instr j par env src o).holds x s ↔ pinMatch src (atAddr s ∘ env) (s j) ∧
      ∀ i g, o = some (i,g) → x i = g (s j) := by
  unfold Instr.holds instr
  refine and_congr_left (fun _ => ⟨?_,?_⟩)
  · intro h b v hv
    specialize h b (Sum.map id env v) (by simp [bindSources,hv])
    cases v <;> exact h
  · intro h b v hv
    change (src b).map _ = _ at hv
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hv
    cases u <;> exact h _ _ hu

def Script.trace {I} (C : Script t I) (x : Fin t → Digit) (z : I → Digit)
    (r : C.Run x z) : List Row :=
  match C with
  | .halt => [(0,0)]
  | .readAt _ v => [(sourceValue z v,0)]
  | .fork l q => (0,0) :: (l.trace x z r.1 ++ q.trace x z r.2)
  | .gate _ _ send c => r.1.val :: c.trace x (pass send z r.1.val) r.2

theorem Script.trace_len {I} (C : Script t I) (x z r) : (C.trace x z r).length = C.steps := by
  induction C with
  | halt | readAt => rfl
  | fork l q h k => simp [trace,steps,h,k]; omega
  | gate fj src send c ih => simp [trace,steps,ih,Nat.add_comm]

def window (s : ℕ → Row) (j n : ℕ) := (List.range' j n).map s

theorem window_succ (s : ℕ → Row) (j n) : window s j (n+1) = s j :: window s (j+1) n := rfl

theorem window_add (s : ℕ → Row) (j n m) :
    window s j (n+m) = window s j n ++ window s (j+n) m := by
  unfold window
  rw [← List.map_append]
  congr 1
  simp

theorem matches_zeros {I} (z : I → Digit) (r : Row) :
    pinMatch zeros z r ↔ r = (0,0) := by rw [pinMatch_iff]; simp [zeros,sourceValue,Prod.ext_iff]

theorem pass_addr {I J : Type} (s : ℕ → Row) (j) (env : I → Addr) (send : J → I ⊕ Cell) :
    pass send (atAddr s ∘ env) (s j) = atAddr s ∘ nextEnv j env send := by
  funext k
  cases h : send k <;> simp [pass,nextEnv,h,atAddr,Function.comp_def]

theorem Script.trace_spec {I} [fi : Fintype I] (C : Script t I) (x : Fin t → Digit)
    (j par) (env : I → Addr) (s : ℕ → Row) :
    (∀ e ∈ C.emit j par env, e.holds x s) ↔
      ∃ r : C.Run x (atAddr s ∘ env), window s j C.steps = C.trace x (atAddr s ∘ env) r := by
  induction C generalizing fi j par with
  | halt =>
    simp [emit,instr_holds,matches_zeros,steps,window,trace,Run]
  | readAt i v =>
    simp [emit,instr_holds,pinMatch_op,steps,window,trace,Run]
    constructor <;> rintro ⟨h,k⟩
    · exact ⟨by simpa [h] using k,h⟩
    · exact ⟨k,by simpa [k] using h⟩
  | fork l q hl hq =>
    rw [emit,List.forall_mem_cons,List.forall_mem_append,instr_holds,hl,hq]
    simp only [matches_zeros,reduceCtorEq,false_implies,implies_true,and_true,steps,trace]
    rw [show 1+l.steps+q.steps = (l.steps+q.steps)+1 by omega,window_succ,window_add]
    constructor
    · rintro ⟨h,⟨a,ha⟩,⟨b,hb⟩⟩
      exact ⟨(a,b),by rw [h,ha,hb]⟩
    · rintro ⟨⟨a,b⟩,h⟩
      obtain ⟨hh,ht⟩ := List.cons.inj h
      have he := List.append_inj ht (by simp [window,trace_len])
      exact ⟨hh,⟨a,he.1⟩,b,he.2⟩
  | gate fj src send c ih =>
    rw [emit,List.forall_mem_cons,instr_holds,ih (fi := fj)]
    simp only [reduceCtorEq,false_implies,implies_true,and_true,steps,trace]
    rw [Nat.add_comm 1,window_succ,← pass_addr]
    constructor
    · rintro ⟨hm,y,hy⟩
      exact ⟨⟨⟨s j,hm⟩,y⟩,by simpa using hy⟩
    · rintro ⟨⟨⟨r,hr⟩,y⟩,hy⟩
      obtain ⟨e,k⟩ := List.cons.inj hy
      change s j = r at e
      subst r
      exact ⟨hr,y,k⟩

end PEqualNP.Outside.L_pcx_690

namespace PEqualNP.Outside.L_pcx_690

theorem Script.steps_pos {t I} (C : Script t I) : 0 < C.steps := by
  cases C <;> simp [steps]

theorem Script.network {t cap I} [Fintype I] [IsEmpty I] (C : Script t I)
    (hw : C.Within cap) (once : ∀ i, C.uses i = 1) :
    ∃ (m : ℕ) (N : Network t m), m+1 = C.steps ∧ (∀ j, (N.live j).card ≤ cap) ∧
      (∀ x, (∃ s, N.validRows x s) ↔ Nonempty (C.Run x isEmptyElim)) ∧
      ∀ x, Subsingleton (C.Run x isEmptyElim) → ∀ a b, N.validRows x a → N.validRows x b → a = b := by
  classical
  let env : I → Addr := isEmptyElim
  let es := C.emit 0 0 env
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt C.steps_pos)
  have len : es.length = m+1 := (C.emit_len ..).trans hm
  let ent (j : Site m) := es[j.val]'(by rw [len]; exact j.isLt)
  have eid (j : Site m) : (ent j).id = j.val := by
    have h := C.ids 0 0 env
    have h1 := congrArg (fun xs : List ℕ => xs[j.val]?) h
    have hlen : j.val < es.length := by rw [len]; exact j.isLt
    simpa [ent,es,List.getElem?_map,List.getElem?_eq_getElem,hlen,hm,j.isLt] using h1
  have emem (j : Site m) : ent j ∈ es := List.getElem_mem ..
  have cover (e : Instr t) (h : e ∈ es) : ∃ j, ent j = e := by
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨k,len ▸ hk⟩,rfl⟩
  let idx (n : ℕ) : Site m := Fin.ofNat (m+1) n
  have idxval (j : Site m) : idx j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have id_ent (j : Site m) : idx (ent j).id = j := by rw [eid,idxval]
  let pack (v : Addr) : Reg m := (idx v.1,v.2)
  have tree (j : Site m) :
      (j = 0 ∧ (ent j).live = ∅) ∨ ∃ k : Site m, (ent j).parent = k.val ∧ k < j ∧
        ∀ v ∈ (ent j).live, v.1 = k.val ∨ v ∈ (ent k).live := by
    rcases C.linked 0 0 env (ent j) (emem j) with ⟨h,_,empty⟩ | ⟨a,ha,k⟩
    · left
      refine ⟨Fin.ext ((eid j).symm.trans h),Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
      intro v hv
      obtain ⟨i,_⟩ := empty v hv
      exact isEmptyElim i
    · obtain ⟨k',rfl⟩ := cover _ ha
      exact Or.inr ⟨k',k.1.trans (eid k'),(by change k'.val < j.val; simpa only [eid] using k.2.1),by simpa only [eid] using k.2.2⟩
  have old (j : Site m) : ∀ v ∈ (ent j).live, v.1 < j.val := by
    induction j using (wellFounded_lt : WellFounded ((· < ·) : Site m → Site m → Prop)).induction with
    | h j ih =>
      rcases tree j with ⟨_,h⟩ | ⟨k,_,hk,h⟩
      · simp [h]
      · intro v hv
        rcases h v hv with e|e
        · exact e.symm ▸ (show k.val < j.val from hk)
        · exact lt_trans (ih k hk v e) hk
  have occ (i : Fin t) : ∃! j, ∃ g, (ent j).readout = some (i,g) := by
    have count : (es.filter (Instr.names i)).length = 1 := by
      simpa [es,List.countP_eq_length_filter,once] using C.count_names i 0 0 env
    obtain ⟨e,he⟩ := List.length_eq_one_iff.mp count
    have pick (a : Instr t) : a ∈ es ∧ (∃ g, a.readout = some (i,g)) ↔ a = e := by
      have h : a ∈ es.filter (Instr.names i) ↔ a = e := by simp [he]
      rw [List.mem_filter] at h
      rcases ho : a.readout with _ | ⟨k,c⟩ <;> simpa [Instr.names,ho] using h
    obtain ⟨j,hj⟩ := cover e ((pick e).mpr rfl).1
    refine ⟨j,(by change ∃ g, (ent j).readout = some (i,g); rw [hj]; exact ((pick e).mpr rfl).2),?_⟩
    intro k hk
    apply Fin.ext
    rw [← eid k,← eid j,(pick _).mp ⟨emem _,hk⟩,hj]
  choose mark om mu using occ
  choose out out_eq using om
  have md : Function.Injective mark := by
    intro i k he
    have h := out_eq i
    rw [he,out_eq k] at h
    exact (congrArg Prod.fst (Option.some.inj h)).symm
  let N : Network t m :=
    { parent := fun j => idx (ent j).parent
      below := by
        intro j h
        obtain ⟨k,hp,hl,_⟩ := (tree j).resolve_left (fun q => h q.1)
        rwa [hp,idxval]
      live := fun j => (ent j).live.image pack
      older := by
        intro j v h
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
        exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (old j u hu)
      inheritReg := by
        intro j v h
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
        rcases tree j with ⟨_,h⟩ | ⟨k,hp,_,ht⟩
        · simp [h] at hu
        · rw [hp,idxval]
          rcases ht u hu with e|e
          · exact Or.inl (by change idx u.1 = k; rw [e,idxval])
          · exact Or.inr (Finset.mem_image_of_mem _ e)
      input := fun j b => ((ent j).inputs b).map (Sum.map id pack)
      input_live := by
        intro j b v h
        obtain ⟨a,ha,hp⟩ := Option.map_eq_some_iff.mp h
        rcases a with c | u
        · cases hp
        · obtain rfl := Sum.inr.inj hp
          exact Finset.mem_image_of_mem _ (C.portsLive 0 0 env _ (emem j) b u ha)
      mark := mark
      distinct := md
      output := out }
  have corr (x : Fin t → Digit) (s : Site m → Row) :
      N.validRows x s ↔ ∀ e ∈ es, e.holds x (s ∘ idx) := by
    have value (v : Ref) : rowValue s (Sum.map id pack v) = v.elim (fun c => c) (atAddr (s ∘ idx)) := by
      cases v <;> rfl
    constructor
    · intro ⟨pins,read⟩ e he
      obtain ⟨j,rfl⟩ := cover e he
      refine ⟨?_,?_⟩
      · intro b v h
        have hh := pins j b (Sum.map id pack v) (by change Option.map _ _ = _; rw [h]; rfl)
        simpa only [Function.comp_apply,id_ent,value] using hh
      · intro i g h
        obtain rfl := mu i j ⟨g,h⟩
        have eq : out i = g := congrArg Prod.snd (Option.some.inj ((out_eq i).symm.trans h))
        simpa only [Function.comp_apply,id_ent,← eq] using (read i).symm
    · intro h
      refine ⟨?_,?_⟩
      · intro j b v hp
        obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hp
        simpa only [Function.comp_apply,id_ent,value] using (h _ (emem j)).1 b u hu
      · intro i
        simpa only [Function.comp_apply,id_ent] using ((h _ (emem (mark i))).2 i (out i) (out_eq i)).symm
  have win (s : Site m → Row) : window (s ∘ idx) 0 C.steps = List.ofFn s := by
    rw [hm]
    apply List.ext_getElem
    · simp [window]
    · intro i hi hk
      rw [List.getElem_ofFn]
      simp only [window,List.getElem_map,List.getElem_range',zero_add,one_mul,Function.comp_apply]
      apply congrArg s
      exact Fin.ext (Nat.mod_eq_of_lt (by simpa only [List.length_ofFn] using hk))
  have charac (x : Fin t → Digit) (s : Site m → Row) : N.validRows x s ↔
      ∃ a : C.Run x isEmptyElim, List.ofFn s = C.trace x isEmptyElim a := by
    rw [corr,C.trace_spec,win,show atAddr (s ∘ idx) ∘ env = isEmptyElim by funext i; exact isEmptyElim i]
  refine ⟨m,N,hm.symm,fun j => Finset.card_image_le.trans (C.spaces hw 0 0 env _ (emem j)),?_,?_⟩
  · intro x
    constructor
    · rintro ⟨s,hs⟩
      obtain ⟨a,_⟩ := (charac x s).mp hs
      exact ⟨a⟩
    · rintro ⟨a⟩
      let ys := C.trace x isEmptyElim a
      have hh : ys.length = m+1 := (C.trace_len ..).trans hm
      let s (k : Site m) := ys[k.val]'(by rw [hh]; exact k.isLt)
      refine ⟨s,(charac x s).mpr ⟨a,?_⟩⟩
      change List.ofFn s = ys
      apply List.ext_getElem
      · simp [hh]
      · intro i hi hk
        rw [List.getElem_ofFn]
  · intro x h a b ha hb
    obtain ⟨u,hu⟩ := (charac x a).mp ha
    obtain ⟨v,hv⟩ := (charac x b).mp hb
    obtain rfl := h.elim u v
    exact List.ofFn_injective (hu.trans hv.symm)

end PEqualNP.Outside.L_pcx_690

namespace PEqualNP.Outside.L_pcx_690

def Target (C t p : ℕ) (U : Submodule K (Fin t → K)) : Prop :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let W := Fin t → ZMod 3
    ∃ (a m : ℕ) (G : SimpleGraph (Fin t ⊕ Fin a))
        (parent : Fin (m+1) → Fin (m+1)) (bag : Fin (m+1) → Finset (Fin t ⊕ Fin a))
        (mark : Fin t → Fin (m+1)),
      (∀ j, j ≠ 0 → parent j < j) ∧ (∀ j, (bag j).card ≤ p+C) ∧
      (∀ v, ∃! j, v ∈ bag j ∧ (j = 0 ∨ v ∉ bag (parent j))) ∧
      (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) ∧
      Function.Injective mark ∧ (∀ i j, Sum.inl i ∈ bag j ↔ j = mark i) ∧
      t+a+G.edgeFinset.card+(m+1) ≤ C*(t+1)*(p+1)^2 ∧
      ∀ x : W, (Finset.univ.filter (fun y : Fin a → ZMod 3 =>
        ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)).card =
          if x ∈ U then 6 else 0

end PEqualNP.Outside.L_pcx_690

namespace PEqualNP.Outside.L_pcx_690

def amount (L : ℕ) := L + 10 + 40*(L+(L+6)^2+1)

theorem total_width {n p : ℕ} (L : ℕ) (h : n ≤ p+2) : n+L+4 ≤ p+amount L := by unfold amount; omega

theorem total_size {L t p n a e : ℕ} (hA : a = 3+n*L) (he : e ≤ n*(L+6)^2)
    (hs : n ≤ 40*(t+1)*(p+1)^2) :
    t+a+e+n ≤ amount L*(t+1)*(p+1)^2 := by
  have h : t+3 ≤ (L+10)*(t+1)*(p+1)^2 := by
    calc
      _ ≤ (L+10)*(t+1) := by nlinarith
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have hh := Nat.mul_le_mul_left (L+(L+6)^2+1) hs
  calc
    _ ≤ (t+3)+(L+(L+6)^2+1)*n := by rw [hA]; nlinarith
    _ ≤ (L+10)*(t+1)*(p+1)^2+(L+(L+6)^2+1)*(40*(t+1)*(p+1)^2) := Nat.add_le_add h hh
    _ = _ := by unfold amount; ring

theorem number_network {t p m : ℕ} (N : Network t m) (U : Submodule K (Fin t → K))
    (one : (fun _ => (1 : K)) ∈ U) (size : m+1 ≤ 40*(t+1)*(p+1)^2)
    (width : ∀ j, (N.live j).card ≤ p+2)
    (good : ∀ x ∈ U, ∃! s, N.validRows x s) (sound : ∀ x s, N.validRows x s → x ∈ U) :
    Target (amount (Fintype.card Cell)) t p U := by
  classical
  let _ : ∀ p : Prop, Decidable p := Classical.propDecidable
  let a := Fintype.card (Port m)
  let e : Port m ≃ Fin a := Fintype.equivFin _
  let v := Equiv.sumCongr (Equiv.refl (Fin t)) e
  let G := N.graph.comap v.symm
  let iso : G ≃g N.graph := ⟨v.symm,Iff.rfl⟩
  let bag (j) := (N.bag j).map v.toEmbedding
  have mem (w) (j) : w ∈ bag j ↔ v.symm w ∈ N.bag j := by
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
      simpa using hu
    · intro h
      exact Finset.mem_map.mpr ⟨v.symm w,h,v.apply_symm_apply w⟩
  refine ⟨a,m,G,N.parent,bag,N.mark,N.below,?_,?_,?_,N.distinct,?_,?_,?_⟩
  · intro j
    rw [show (bag j).card = (N.bag j).card by exact Finset.card_map ..]
    apply (N.width j).trans
    exact total_width _ (width j)
  · intro w
    simpa only [mem] using N.rooted (v.symm w)
  · intro w u h
    change N.graph.Adj (v.symm w) (v.symm u) at h
    obtain ⟨j,h|h⟩ := h
    · exact ⟨j,(mem _ _).mpr h.covered.1,(mem _ _).mpr h.covered.2⟩
    · exact ⟨j,(mem _ _).mpr h.covered.2,(mem _ _).mpr h.covered.1⟩
  · intro i j
    rw [mem]
    exact (N.inl_mem _ _).trans eq_comm
  · apply total_size (n := m+1) _ _ size
    · simp [a,Reg,Site,Digit,ZMod.card,Fintype.card_prod]
    · exact iso.card_edgeFinset_eq.trans_le N.edge_count
  · intro x
    apply Eq.trans _ (N.coloring_count U one good sound x)
    apply Finset.card_equiv (e.symm.arrowCongr (Equiv.refl Digit))
    intro y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    let z := e.symm.arrowCongr (Equiv.refl Digit) y
    have ec (u : Vertex t m) : Sum.elim x y (v u) = Sum.elim x z u := by cases u <;> rfl
    constructor
    · intro h u w ha
      rw [← ec,← ec]
      apply h
      change N.graph.Adj (v.symm (v u)) (v.symm (v w))
      simpa only [Equiv.symm_apply_apply] using ha
    · intro h u w ha
      have hh := h (v.symm u) (v.symm w) ha
      rwa [← ec,← ec,v.apply_symm_apply,v.apply_symm_apply] at hh

end PEqualNP.Outside.L_pcx_690

open PEqualNP.Outside.L_pcx_690

theorem PEqualNP.Outside.L_pcx_690 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∃ C : ℕ, 0 < C ∧ ∀ t p : ℕ,
  let W := Fin t → ZMod 3
  ∀ U : Submodule (ZMod 3) W, (fun _ => (1 : ZMod 3)) ∈ U →
    let words := Finset.univ.filter (fun x : W => x ∈ U)
    let short := fun S : Finset (Fin t) =>
      (words.filter (fun x => ∀ i, i ∉ S → x i = 0)).card
    (∃ F : Finset (Finset (Fin t)), Finset.univ ∈ F ∧ (∀ i : Fin t, {i} ∈ F) ∧
        (∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧
        ∀ S ∈ F, 2 ≤ S.card → ∃ A ∈ F, ∃ B ∈ F,
          A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
          words.card ≤ 3^p * (short A * short B * short (Finset.univ \ S))) →
    ∃ (a m : ℕ) (G : SimpleGraph (Fin t ⊕ Fin a))
        (parent : Fin (m+1) → Fin (m+1)) (bag : Fin (m+1) → Finset (Fin t ⊕ Fin a))
        (mark : Fin t → Fin (m+1)),
      (∀ j, j ≠ 0 → parent j < j) ∧ (∀ j, (bag j).card ≤ p+C) ∧
      (∀ v, ∃! j, v ∈ bag j ∧ (j = 0 ∨ v ∉ bag (parent j))) ∧
      (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) ∧
      Function.Injective mark ∧ (∀ i j, Sum.inl i ∈ bag j ↔ j = mark i) ∧
      t+a+G.edgeFinset.card+(m+1) ≤ C*(t+1)*(p+1)^2 ∧
      ∀ x : W, (Finset.univ.filter (fun y : Fin a → ZMod 3 =>
        ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)).card =
          if x ∈ U then 6 else 0) := by
  classical
  refine ⟨amount (Fintype.card Cell), Nat.lt_of_lt_of_le (by decide : 0 < 10)
    (show 10 ≤ amount (Fintype.card Cell) from (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)), ?_⟩
  dsimp only
  intro t p U one h
  obtain ⟨F,root,_,_,split⟩ := h
  have forks (S : Finset (Fin t)) (hs : S ∈ F) (hsz : 2 ≤ S.card) :
      ∃ A ∈ F, ∃ B ∈ F, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
        Module.finrank K (U ⧸ forkK U A B) ≤ p := by
    obtain ⟨A,ha,B,hb,an,bn,hd,rfl,hc⟩ := split S hs hsz
    refine ⟨A,ha,B,hb,an,bn,hd,(by ext i; simp),fork_rank U hd ?_⟩
    rw [← words_card U,← loc_card U A,← loc_card U B,← loc_card U (A ∪ B)ᶜ]
    simpa only [Finset.mem_compl,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,not_not] using hc
  obtain ⟨T,ht⟩ := small_hierarchy F forks Finset.univ root
  have size : T.nodes ≤ 2*(t+1) := by
    simp only [Finset.card_univ,Fintype.card_fin] at ht
    split_ifs at ht <;> omega
  obtain ⟨C,hw,hsize,hmark,hcode,huniq⟩ := root_script one T size
  obtain ⟨m,N,hn,width,trace,unq⟩ := C.network hw hmark
  apply number_network N U one (hn.le.trans hsize) width
  · intro x hx
    obtain ⟨s,hs⟩ := (trace x).mpr ((hcode x).mpr hx)
    exact ⟨s,hs,fun y hy => unq x (huniq x) y s hy hs⟩
  · intro x s hs
    exact (hcode x).mp ((trace x).mp ⟨s,hs⟩)
