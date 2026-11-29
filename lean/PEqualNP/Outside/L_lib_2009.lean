import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2009

namespace CNF2009

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def sat (C : β → Finset (α × Bool)) (F : Finset β) : Prop :=
  ∃ a : α → Bool, ∀ i ∈ F, ∃ l ∈ C i, a l.1 = l.2

def minimalUnsat (C : β → Finset (α × Bool)) (F : Finset β) : Prop :=
  ¬ sat C F ∧ ∀ i ∈ F, sat C (F.erase i)

lemma no_unit_elsewhere (C : β → Finset (α × Bool)) (F : Finset β)
    (h : minimalUnsat C F) {j : β} (hj : j ∈ F)
    {l : α × Bool} (hunit : C j = {l}) :
    ∀ i ∈ F.erase j, l ∉ C i := by
  intro i hi hli
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  obtain ⟨a, ha⟩ := h.2 i (Finset.mem_of_mem_erase hi)
  have hj' : j ∈ F.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
  obtain ⟨q, hq, haq⟩ := ha j hj'
  have hql : q = l := by simpa [hunit] using hq
  subst q
  apply h.1
  refine ⟨a, ?_⟩
  intro t ht
  by_cases hti : t = i
  · subst t
    exact ⟨l, hli, haq⟩
  · exact ha t (Finset.mem_erase.mpr ⟨hti, ht⟩)

lemma reduced_clause_forward (l : α × Bool) (D : Finset (α × Bool))
    (hn : l ∉ D) (a : α → Bool)
    (ha : ∃ q ∈ D.erase (l.1, !l.2), a q.1 = q.2) :
    ∃ q ∈ D, (Function.update a l.1 l.2) q.1 = q.2 := by
  obtain ⟨q, hq, haq⟩ := ha
  have hqD : q ∈ D := Finset.mem_of_mem_erase hq
  have hqne : q ≠ (l.1, !l.2) := (Finset.mem_erase.mp hq).1
  have hx : q.1 ≠ l.1 := by
    intro hx
    by_cases hb : q.2 = l.2
    · have : q = l := Prod.ext hx hb
      subst q
      exact hn hqD
    · have hb' : q.2 = !l.2 := by cases hq2 : q.2 <;> cases hl2 : l.2 <;> simp_all
      exact hqne (Prod.ext hx hb')
  exact ⟨q, hqD, by simpa [Function.update_of_ne hx] using haq⟩

lemma reduced_clause_backward (l : α × Bool) (D : Finset (α × Bool))
    (a : α → Bool) (hal : a l.1 = l.2)
    (ha : ∃ q ∈ D, a q.1 = q.2) :
    ∃ q ∈ D.erase (l.1, !l.2), a q.1 = q.2 := by
  obtain ⟨q, hq, haq⟩ := ha
  refine ⟨q, Finset.mem_erase.mpr ⟨?_, hq⟩, haq⟩
  intro heq
  subst q
  have : l.2 = !l.2 := hal.symm.trans haq
  cases hll : l.2 <;> simp [hll] at this

lemma reduce_unit (C : β → Finset (α × Bool)) (F : Finset β)
    (h : minimalUnsat C F) {j : β} (hj : j ∈ F)
    {l : α × Bool} (hunit : C j = {l}) :
    minimalUnsat (fun i => (C i).erase (l.1, !l.2)) (F.erase j) := by
  have hn := no_unit_elsewhere C F h hj hunit
  constructor
  · rintro ⟨a, ha⟩
    apply h.1
    refine ⟨Function.update a l.1 l.2, ?_⟩
    intro i hi
    by_cases hij : i = j
    · subst i
      refine ⟨l, ?_, ?_⟩
      · simp [hunit]
      · simp
    · have hig : i ∈ F.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
      exact reduced_clause_forward l (C i) (hn i hig) a (ha i hig)
  · intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    obtain ⟨a, ha⟩ := h.2 i (Finset.mem_of_mem_erase hi)
    obtain ⟨q, hq, haq⟩ := ha j (Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩)
    have hql : q = l := by simpa [hunit] using hq
    subst q
    refine ⟨a, ?_⟩
    intro t ht
    have htF : t ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)
    have hti : t ≠ i := (Finset.mem_erase.mp ht).1
    exact reduced_clause_backward l (C t) a haq
      (ha t (Finset.mem_erase.mpr ⟨hti, htF⟩))

lemma complement_occurs (C : β → Finset (α × Bool)) (F : Finset β)
    (h : minimalUnsat C F) {j : β} (hj : j ∈ F)
    {l : α × Bool} (hunit : C j = {l}) :
    ∃ i ∈ F.erase j, (l.1, !l.2) ∈ C i := by
  by_contra hh
  have hn : ∀ i ∈ F.erase j, (l.1, !l.2) ∉ C i := by
    intro i hi hli
    exact hh ⟨i, hi, hli⟩
  have hr := reduce_unit C F h hj hunit
  apply hr.1
  obtain ⟨a, ha⟩ := h.2 j hj
  refine ⟨a, ?_⟩
  intro i hi
  simpa [Finset.erase_eq_of_notMem (hn i hi)] using ha i hi

lemma weighted (C : β → Finset (α × Bool)) (F : Finset β)
    (h : minimalUnsat C F) :
    ∑ i ∈ F, (2 - ((C i).card : Int)) ≤ 2 := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F C with
  | ind n ih =>
    by_cases he : ∃ j ∈ F, (C j).card = 0
    · obtain ⟨j, hj, hj0⟩ := he
      have hCj : C j = ∅ := Finset.card_eq_zero.mp hj0
      have hF : F = {j} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hj, ?_⟩
        intro i hi
        by_contra hij
        obtain ⟨a, ha⟩ := h.2 i hi
        obtain ⟨q, hq, _⟩ := ha j (Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩)
        simpa [hCj] using hq
      simp [hF, hCj]
    · by_cases hu : ∃ j ∈ F, (C j).card = 1
      · obtain ⟨j, hj, hj1⟩ := hu
        obtain ⟨l, hunit⟩ := Finset.card_eq_one.mp hj1
        let D : β → Finset (α × Bool) := fun i => (C i).erase (l.1, !l.2)
        have hr : minimalUnsat D (F.erase j) := reduce_unit C F h hj hunit
        have hlt : (F.erase j).card < n := by
          rw [← hn]
          exact Finset.card_erase_lt_of_mem hj
        have hrec := ih (F.erase j).card hlt D (F.erase j) hr rfl
        obtain ⟨k, hk, hneg⟩ := complement_occurs C F h hj hunit
        have hsum : (∑ i ∈ F.erase j, (2 - ((C i).card : Int))) <
            ∑ i ∈ F.erase j, (2 - ((D i).card : Int)) := by
          apply Finset.sum_lt_sum
          · intro i hi
            have hc := Finset.card_erase_le (s := C i) (a := (l.1, !l.2))
            dsimp [D]
            exact sub_le_sub_left (by exact_mod_cast hc) 2
          · refine ⟨k, hk, ?_⟩
            have hc := Finset.card_erase_lt_of_mem hneg
            dsimp [D]
            exact sub_lt_sub_left (by exact_mod_cast hc) 2
        have hsplit : (∑ i ∈ F, (2 - ((C i).card : Int))) =
            1 + ∑ i ∈ F.erase j, (2 - ((C i).card : Int)) := by
          rw [← Finset.sum_erase_add _ _ hj, hj1]
          simp
          omega
        omega
      · have hall : ∀ i ∈ F, 2 ≤ (C i).card := by
          intro i hi
          have h0 : (C i).card ≠ 0 := fun hh => he ⟨i, hi, hh⟩
          have h1 : (C i).card ≠ 1 := fun hh => hu ⟨i, hi, hh⟩
          omega
        have hz : (∑ i ∈ F, (2 - ((C i).card : Int))) ≤ 0 := by
          apply Finset.sum_nonpos
          intro i hi
          have := hall i hi
          omega
        omega

lemma units_le_ternary_add_two (C : β → Finset (α × Bool)) (F : Finset β)
    (h : minimalUnsat C F) (hsize : ∀ i ∈ F, (C i).card ≤ 3) :
    (F.filter (fun i => (C i).card = 1)).card ≤
      (F.filter (fun i => (C i).card = 3)).card + 2 := by
  classical
  have hpoint : ∀ i ∈ F,
      ((if (C i).card = 1 then (1 : Int) else 0) -
        (if (C i).card = 3 then (1 : Int) else 0)) ≤
        2 - ((C i).card : Int) := by
    intro i hi
    have hs := hsize i hi
    split_ifs <;> omega
  have hs := Finset.sum_le_sum hpoint
  have hcount (p : β → Prop) [DecidablePred p] :
      (∑ i ∈ F, if p i then (1 : Int) else 0) = ((F.filter p).card : Int) := by
    rw [← Finset.sum_filter]
    simp
  rw [Finset.sum_sub_distrib, hcount, hcount] at hs
  have hw := weighted C F h
  omega

lemma exists_minimalUnsat (C : β → Finset (α × Bool)) (F : Finset β)
    (h : ¬ sat C F) : ∃ G ⊆ F, minimalUnsat C G := by
  classical
  have hex : ∃ n : Nat, ∃ G : Finset β, G ⊆ F ∧ ¬ sat C G ∧ G.card = n :=
    ⟨F.card, F, Finset.Subset.refl F, h, rfl⟩
  obtain ⟨G, hGF, hG, hcard⟩ := Nat.find_spec hex
  refine ⟨G, hGF, hG, ?_⟩
  intro i hi
  by_contra hn
  have hsmall : (G.erase i).card < Nat.find hex := by
    rw [← hcard]
    exact Finset.card_erase_lt_of_mem hi
  exact Nat.find_min hex hsmall
    ⟨G.erase i, (Finset.erase_subset i G).trans hGF, hn, rfl⟩

end CNF2009

namespace Encoding2009

abbrev Var (n : ℕ) := Fin n × Fin 3
abbrev Idx (k n : ℕ) := Sum (Fin n) (Sum (Fin n × Fin n × Fin 3) (Fin k × Fin n))

def Sat {α β : Type*} (C : β → Finset (α × Bool)) (F : Finset β) : Prop :=
  ∃ a : α → Bool, ∀ i ∈ F, ∃ l ∈ C i, a l.1 = l.2

noncomputable def clause {k n : ℕ} (A : Sum (Fin k) (Fin n) → Fin 3 → Bool)
    (x : Fin k → Fin 3) : Idx k n → Finset (Var n × Bool)
  | .inl v => ((Finset.univ : Finset (Fin 3)).filter (fun c => A (.inr v) c = true)).image
      (fun c => ((v,c),true))
  | .inr (.inl (v,w,c)) => {((v,c),false), ((w,c),false)}
  | .inr (.inr (i,v)) => {((v,x i),false)}

def active {k n : ℕ} (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop)
    (S : Finset (Fin k)) : Idx k n → Prop
  | .inl _ => True
  | .inr (.inl (v,w,_)) => edge (.inr v) (.inr w)
  | .inr (.inr (i,v)) => i ∈ S ∧ (edge (.inl i) (.inr v) ∨ edge (.inr v) (.inl i))

noncomputable def family {k n : ℕ}
    (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop)
    (S : Finset (Fin k)) : Finset (Idx k n) := by
  classical
  exact Finset.univ.filter (active edge S)

def Fits {k n : ℕ} (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop)
    (A : Sum (Fin k) (Fin n) → Fin 3 → Bool) (x : Fin k → Fin 3)
    (S : Finset (Fin k)) : Prop :=
  let live : Sum (Fin k) (Fin n) → Prop := Sum.elim (fun i => i ∈ S) (fun _ => True)
  ∃ f : Sum (Fin k) (Fin n) → Fin 3, (∀ i ∈ S, f (.inl i) = x i) ∧
    (∀ v, live v → A v (f v) = true) ∧
    ∀ u v, live u → live v → edge u v → f u ≠ f v

def Good {k n : ℕ} (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop)
    (A : Sum (Fin k) (Fin n) → Fin 3 → Bool) (x : Fin k → Fin 3)
    (S : Finset (Fin k)) : Prop :=
  (∀ i ∈ S, A (.inl i) (x i) = true) ∧
    ∀ i ∈ S, ∀ j ∈ S, edge (.inl i) (.inl j) → x i ≠ x j

theorem fits_mono {k n : ℕ} {edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop}
    {A : Sum (Fin k) (Fin n) → Fin 3 → Bool} {x : Fin k → Fin 3}
    {S T : Finset (Fin k)} (hST : S ⊆ T) (h : Fits edge A x T) : Fits edge A x S := by
  obtain ⟨f,hf,hA,he⟩ := h
  refine ⟨f,fun i hi => hf i (hST hi),?_,?_⟩
  · intro v hv
    apply hA v
    cases v with
    | inl i => exact hST hv
    | inr v => trivial
  · intro u v hu hv huv
    apply he u v _ _ huv
    · cases u with
      | inl i => exact hST hu
      | inr u => trivial
    · cases v with
      | inl i => exact hST hv
      | inr v => trivial

theorem good_of_small {k n r : ℕ}
    {edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop}
    {A : Sum (Fin k) (Fin n) → Fin 3 → Bool} {x : Fin k → Fin 3}
    {T : Finset (Fin k)}
    (h : ∀ S : Finset (Fin k), S ⊆ T → S.card ≤ r+2 → Fits edge A x S) :
    Good edge A x T := by
  classical
  constructor
  · intro i hi
    obtain ⟨f,hf,hA,_⟩ := h {i} (by simpa) (by simp)
    have hp := hf i (by simp)
    simpa [hp] using hA (.inl i) (by simp)
  · intro i hi j hj he
    obtain ⟨f,hf,_,hfedge⟩ := h {i,j} (by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption)
      (by have hc : ({i,j} : Finset (Fin k)).card = 1 ∨ ({i,j} : Finset (Fin k)).card = 2 :=
            Finset.card_pair_eq_one_or_two
          omega)
    simpa [hf i (by simp),hf j (by simp)] using
      hfedge (.inl i) (.inl j) (by simp) (by simp) he

theorem fits_sat {k n : ℕ}
    {edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop}
    {A : Sum (Fin k) (Fin n) → Fin 3 → Bool} {x : Fin k → Fin 3}
    {S : Finset (Fin k)} (h : Fits edge A x S) : Sat (clause A x) (family edge S) := by
  classical
  obtain ⟨f,hf,hA,he⟩ := h
  refine ⟨fun vc => decide (f (.inr vc.1) = vc.2),?_⟩
  intro e heF
  have heF : active edge S e := (Finset.mem_filter.mp heF).2
  rcases e with v | (⟨v,w,c⟩ | ⟨i,v⟩)
  · refine ⟨((v,f (.inr v)),true),?_,by simp⟩
    simp only [clause,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨f (.inr v),hA (.inr v) trivial,rfl⟩
  · have hvw := he (.inr v) (.inr w) trivial trivial heF
    by_cases hv : f (.inr v) = c
    · refine ⟨((w,c),false),by simp [clause],?_⟩
      simp only [decide_eq_false_iff_not]
      intro hw
      exact hvw (hv.trans hw.symm)
    · exact ⟨((v,c),false),by simp [clause],by simpa using hv⟩
  · obtain ⟨hi,hei⟩ := heF
    refine ⟨((v,x i),false),by simp [clause],?_⟩
    simp only [decide_eq_false_iff_not]
    intro hv
    rcases hei with hei | hei
    · exact he (.inl i) (.inr v) hi trivial hei ((hf i hi).trans hv.symm)
    · exact he (.inr v) (.inl i) trivial hi hei (hv.trans (hf i hi).symm)

theorem sat_fits {k n : ℕ}
    {edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop}
    {A : Sum (Fin k) (Fin n) → Fin 3 → Bool} {x : Fin k → Fin 3}
    {S : Finset (Fin k)} (hg : Good edge A x S)
    (h : Sat (clause A x) (family edge S)) : Fits edge A x S := by
  classical
  obtain ⟨a,ha⟩ := h
  have hd : ∀ v : Fin n, ∃ c : Fin 3, A (.inr v) c = true ∧ a (v,c) = true := by
    intro v
    obtain ⟨l,hl,hal⟩ := ha (.inl v) (by simp [family,active])
    simp only [clause,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and] at hl
    obtain ⟨c,hc,rfl⟩ := hl
    exact ⟨c,hc,hal⟩
  choose y hyA hya using hd
  refine ⟨Sum.elim x y,fun _ _ => rfl,?_,?_⟩
  · intro v hv
    cases v with
    | inl i => exact hg.1 i hv
    | inr v => exact hyA v
  · intro u v hu hv he huv
    cases u with
    | inl i =>
      cases v with
      | inl j => exact hg.2 i hu j hv he huv
      | inr w =>
        change i ∈ S at hu
        change x i = y w at huv
        obtain ⟨l,hl,hal⟩ := ha (.inr (.inr (i,w)))
          (by simp [family,active,hu,he])
        simp only [clause,Finset.mem_singleton] at hl
        subst l
        exact Bool.noConfusion ((hya w).symm.trans (by simpa only [Prod.fst,Prod.snd,huv] using hal))
    | inr w =>
      cases v with
      | inl i =>
        change i ∈ S at hv
        change y w = x i at huv
        obtain ⟨l,hl,hal⟩ := ha (.inr (.inr (i,w)))
          (by simp [family,active,hv,he])
        simp only [clause,Finset.mem_singleton] at hl
        subst l
        exact Bool.noConfusion ((hya w).symm.trans (by simpa only [Prod.fst,Prod.snd,←huv] using hal))
      | inr z =>
        change y w = y z at huv
        obtain ⟨l,hl,hal⟩ := ha (.inr (.inl (w,z,y w)))
          (by simp [family,active,he])
        simp only [clause,Finset.mem_insert,Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Bool.noConfusion ((hya w).symm.trans hal)
        · exact Bool.noConfusion ((hya z).symm.trans (by simpa only [Prod.fst,Prod.snd,huv] using hal))

noncomputable def pins {k n : ℕ} (B : Finset (Idx k n)) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => ∃ v, Sum.inr (Sum.inr (i,v)) ∈ B)

def label {k n : ℕ} : Idx k n → Option (Fin k)
  | .inr (.inr (i,_)) => some i
  | _ => none

theorem pins_subset {k n : ℕ}
    {edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop}
    {T : Finset (Fin k)} {B : Finset (Idx k n)} (hB : B ⊆ family edge T) : pins B ⊆ T := by
  classical
  intro i hi
  obtain ⟨v,hv⟩ := (Finset.mem_filter.mp hi).2
  exact ((Finset.mem_filter.mp (hB hv)).2 : active edge T (.inr (.inr (i,v)))).1

theorem core_subset {k n : ℕ}
    {edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop}
    {T : Finset (Fin k)} {B : Finset (Idx k n)} (hB : B ⊆ family edge T) :
    B ⊆ family edge (pins B) := by
  classical
  intro e he
  have ht := (Finset.mem_filter.mp (hB he)).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ e,?_⟩
  rcases e with v | (⟨v,w,c⟩ | ⟨i,v⟩)
  · trivial
  · exact ht
  · exact ⟨by simp [pins]; exact ⟨v,he⟩,ht.2⟩

theorem pins_card {k n : ℕ} (A : Sum (Fin k) (Fin n) → Fin 3 → Bool)
    (x : Fin k → Fin 3) (B : Finset (Idx k n)) :
    (pins B).card ≤ (B.filter (fun e => (clause A x e).card = 1)).card := by
  classical
  have hsub : (pins B).image some ⊆
      (B.filter (fun e => (clause A x e).card = 1)).image label := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v,hv⟩ := (Finset.mem_filter.mp hi).2
    apply Finset.mem_image.mpr
    exact ⟨.inr (.inr (i,v)),Finset.mem_filter.mpr ⟨hv,by simp [clause]⟩,rfl⟩
  calc
    (pins B).card = ((pins B).image some).card :=
      (Finset.card_image_of_injective _ (Option.some_injective (Fin k))).symm
    _ ≤ ((B.filter (fun e => (clause A x e).card = 1)).image label).card := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le

theorem clause_size {k n : ℕ} (A : Sum (Fin k) (Fin n) → Fin 3 → Bool)
    (x : Fin k → Fin 3) (e : Idx k n) : (clause A x e).card ≤ 3 := by
  classical
  rcases e with v | (⟨v,w,c⟩ | ⟨i,v⟩)
  · exact le_trans Finset.card_image_le (by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin 3)) (fun c => A (.inr v) c = true))
  · have hc : ({((v,c),false),((w,c),false)} : Finset (Var n × Bool)).card = 1 ∨
        ({((v,c),false),((w,c),false)} : Finset (Var n × Bool)).card = 2 :=
          Finset.card_pair_eq_one_or_two
    change ({((v,c),false),((w,c),false)} : Finset (Var n × Bool)).card ≤ 3
    omega
  · simp [clause]

theorem domain_full {k n : ℕ} (A : Sum (Fin k) (Fin n) → Fin 3 → Bool)
    (x : Fin k → Fin 3) (v : Fin n) (h : (clause A x (.inl v)).card = 3) :
    ∀ c, A (.inr v) c = true := by
  classical
  have hi : Function.Injective (fun c : Fin 3 => ((v,c),true)) := by
    intro c d hcd
    exact congrArg (fun p => p.1.2) hcd
  rw [clause,Finset.card_image_of_injective _ hi] at h
  have hf : ((Finset.univ : Finset (Fin 3)).filter (fun c => A (.inr v) c = true)).card =
      (Finset.univ : Finset (Fin 3)).card := by simpa using h
  exact fun c => Finset.card_filter_eq_iff.mp hf c (Finset.mem_univ c)

theorem ternary_card {k n : ℕ} (A : Sum (Fin k) (Fin n) → Fin 3 → Bool)
    (x : Fin k → Fin 3) (B : Finset (Idx k n)) :
    (B.filter (fun e => (clause A x e).card = 3)).card ≤
      ((Finset.univ : Finset (Fin n)).filter (fun v => ∀ c, A (.inr v) c = true)).card := by
  classical
  let U := (Finset.univ : Finset (Fin n)).filter (fun v => ∀ c, A (.inr v) c = true)
  have hs : B.filter (fun e => (clause A x e).card = 3) ⊆ U.image Sum.inl := by
    intro e he
    have hc := (Finset.mem_filter.mp he).2
    rcases e with v | (⟨v,w,c⟩ | ⟨i,v⟩)
    · exact Finset.mem_image.mpr ⟨v,by simp [U,domain_full A x v hc],rfl⟩
    · have hh : ({((v,c),false),((w,c),false)} : Finset (Var n × Bool)).card = 1 ∨
          ({((v,c),false),((w,c),false)} : Finset (Var n × Bool)).card = 2 :=
            Finset.card_pair_eq_one_or_two
      change ({((v,c),false),((w,c),false)} : Finset (Var n × Bool)).card = 3 at hc
      omega
    · simp [clause] at hc
  exact le_trans (Finset.card_le_card hs) Finset.card_image_le

end Encoding2009


namespace Encoding2009

theorem complete {k n : ℕ}
    (edge : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin n) → Prop)
    (A : Sum (Fin k) (Fin n) → Fin 3 → Bool) (x : Fin k → Fin 3)
    (T : Finset (Fin k)) :
    Fits edge A x T ↔ ∀ S : Finset (Fin k), S ⊆ T →
      S.card ≤ ((Finset.univ : Finset (Fin n)).filter
        (fun v => ∀ c, A (.inr v) c = true)).card + 2 → Fits edge A x S := by
  classical
  constructor
  · intro h S hS _
    exact fits_mono hS h
  · intro h
    have hg : Good edge A x T := good_of_small h
    by_contra hn
    have hu : ¬ CNF2009.sat (clause A x) (family edge T) := by
      intro hs
      exact hn (sat_fits hg hs)
    obtain ⟨B,hB,hmin⟩ := CNF2009.exists_minimalUnsat (clause A x) (family edge T) hu
    have hb : (pins B).card ≤ ((Finset.univ : Finset (Fin n)).filter
        (fun v => ∀ c, A (.inr v) c = true)).card + 2 := by
      calc
        (pins B).card ≤ (B.filter (fun e => (clause A x e).card = 1)).card := pins_card A x B
        _ ≤ (B.filter (fun e => (clause A x e).card = 3)).card + 2 :=
          CNF2009.units_le_ternary_add_two (clause A x) B hmin (fun e _ => clause_size A x e)
        _ ≤ _ := Nat.add_le_add_right (ternary_card A x B) 2
    have hs := fits_sat (h (pins B) (pins_subset hB) hb)
    obtain ⟨a,ha⟩ := hs
    exact hmin.1 ⟨a,fun e he => ha e (core_subset hB he)⟩

end Encoding2009

end PEqualNP.Outside.L_lib_2009

theorem PEqualNP.Outside.L_lib_2009 :
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ (k n : Nat),
    let V := Sum (Fin k) (Fin n)
    ∀ (edge : V → V → Prop) (A : V → Fin 3 → Bool) (x : Fin k → Fin 3),
      let r := ((Finset.univ : Finset (Fin n)).filter (fun v => ∀ c, A (Sum.inr v) c = true)).card
      let fits := fun (S : Finset (Fin k)) =>
        let live : V → Prop := Sum.elim (fun i => i ∈ S) (fun _ => True)
        ∃ f : V → Fin 3, (∀ i ∈ S, f (Sum.inl i) = x i) ∧
          (∀ v, live v → A v (f v) = true) ∧
          ∀ u v, live u → live v → edge u v → f u ≠ f v
      ∀ T : Finset (Fin k), fits T ↔ ∀ S : Finset (Fin k), S ⊆ T → S.card ≤ r+2 → fits S := by
  classical
  dsimp only
  intro k n edge A x T
  convert PEqualNP.Outside.L_lib_2009.Encoding2009.complete edge A x T using 1 <;> try rfl
  apply forall_congr'
  intro S
  apply forall_congr'
  intro hS
  apply imp_congr
  · apply Iff.of_eq
    apply congrArg (fun q : ℕ => S.card ≤ q+2)
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  · rfl

