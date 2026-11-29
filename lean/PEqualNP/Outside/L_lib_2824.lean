import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2824

open PEqualNP.ProofComplexity PEqualNP.Search

def Fits {V : Type} (P : Finset (Literal V)) (a : V → Bool) : Prop :=
  ∀ l ∈ P, a l.1 = l.2

def Core {V : Type} [DecidableEq V] (R : (V → Bool) → Prop) (P : Finset (Literal V)) : Prop :=
  (∃ x, Fits P x) ∧ (¬ ∃ x, R x ∧ Fits P x) ∧
    ∀ l ∈ P, ∃ x, R x ∧ Fits (P.erase l) x

def Step {W : Type} (F : Finset (Clause W)) (S : Set (Literal W)) : Set (Literal W) :=
  S ∪ {l | ∃ D ∈ F, l ∈ D ∧ ∀ other ∈ D, other ≠ l → negLit other ∈ S}

def Seed {V : Type} {m : ℕ} (P : Finset (Literal V)) : Set (Literal (Sum V (Fin m))) :=
  {l | ∃ pin ∈ P, l = (Sum.inl pin.1, pin.2)}

def Known {V : Type} {m : ℕ} (rounds : ℕ) (F : Finset (Clause (Sum V (Fin m))))
    (P : Finset (Literal V)) : Set (Literal (Sum V (Fin m))) :=
  (Step F)^[rounds] (Seed P)

def Enc {V : Type} (R : (V → Bool) → Prop) (rounds m : ℕ)
    (F : Finset (Clause (Sum V (Fin m)))) : Prop :=
  (∀ D ∈ F, D.card ≤ 3) ∧
  (∀ a : V → Bool, R a ↔ ∃ aux : Fin m → Bool, Satisfies (Sum.elim a aux) (↑F : Set _)) ∧
  ∀ P : Finset (Literal V), (∃ a, Fits P a) →
    ((¬ ∃ a, R a ∧ Fits P a) ↔
      ∃ D ∈ F, ∀ l ∈ D, negLit l ∈ Known rounds F P) ∧
    ((∃ a, R a ∧ Fits P a) → ∀ v : V, ∀ b : Bool,
      (∀ a, R a → Fits P a → a v = b) ↔ (Sum.inl v,b) ∈ Known rounds F P)

theorem fits_subset {V : Type} {P Q : Finset (Literal V)} {a : V → Bool} (sub : P⊆Q)
    (fit : Fits Q a) : Fits P a := fun l h => fit l (sub h)

theorem unsat_has_core {V : Type} [DecidableEq V] (R : (V → Bool) → Prop)
    {P : Finset (Literal V)} (fit : ∃ a, Fits P a) (unsat : ¬ ∃ a, R a ∧ Fits P a) :
    ∃ Q ⊆ P, Core R Q := by
  classical
  let candidates := P.powerset.filter (fun Q => ¬ ∃ a, R a ∧ Fits Q a)
  have nonempty : candidates.Nonempty := ⟨P,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl,unsat⟩⟩
  obtain ⟨Q,hQ,least⟩ := Finset.exists_min_image candidates Finset.card nonempty
  obtain ⟨sub,no⟩ := Finset.mem_filter.mp hQ
  have sub := Finset.mem_powerset.mp sub
  refine ⟨Q,sub,fit.imp (fun _ => fits_subset sub),no,?_⟩
  intro l hl
  by_contra notSat
  have smaller : Q.erase l ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans sub),notSat⟩
  exact (Finset.card_erase_lt_of_mem hl).not_ge (least _ smaller)

theorem forced_has_core {V : Type} [DecidableEq V] (R : (V → Bool) → Prop)
    {P : Finset (Literal V)} (sat : ∃ a, R a ∧ Fits P a) (v : V) (b : Bool)
    (forces : ∀ a, R a → Fits P a → a v=b) :
    (v,b) ∈ P ∨ ∃ Q, Core R Q ∧ (v,!b) ∈ Q ∧ Q.erase (v,!b) ⊆ P := by
  classical
  by_cases h : (v,b) ∈ P
  · exact Or.inl h
  right
  let p : Literal V := (v,!b)
  obtain ⟨a,ra,pa⟩ := sat
  have other (l : Literal V) (hl : l∈P) : l.1≠v := by
    intro e
    have val := pa l hl
    rw [e,forces a ra pa] at val
    have eq : l=(v,b) := Prod.ext e val.symm
    exact h (eq ▸ hl)
  have consistent : ∃ x, Fits (insert p P) x := by
    refine ⟨Function.update a v (!b),?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simp [p]
    · rw [Function.update_of_ne (other l hl)]
      exact pa l hl
  have no : ¬ ∃ x, R x ∧ Fits (insert p P) x := by
    rintro ⟨x,rx,px⟩
    have same := forces x rx (fits_subset (Finset.subset_insert _ _) px)
    have opposite := px p (Finset.mem_insert_self _ _)
    change x v = !b at opposite
    cases b <;> simp_all
  obtain ⟨Q,sub,core⟩ := unsat_has_core R consistent no
  refine ⟨Q,core,?_,?_⟩
  · by_contra notMem
    have sub' : Q ⊆ P := by
      intro l hl
      exact (Finset.mem_insert.mp (sub hl)).resolve_left (fun e => by subst l; exact notMem hl)
    exact core.2.1 ⟨a,ra,fits_subset sub' pa⟩
  · intro l hl
    have hl := Finset.mem_erase.mp hl
    exact (Finset.mem_insert.mp (sub hl.2)).resolve_left hl.1

end PEqualNP.Outside.L_lib_2824

namespace PEqualNP.Outside.L_lib_2824

open PEqualNP.ProofComplexity PEqualNP.Search

def Held {W : Type} (a : W → Bool) (p : Literal W) : Prop := a p.1 = p.2

@[simp] theorem neg_neg {W : Type} (p : Literal W) : negLit (negLit p) = p := by
  obtain ⟨x,b⟩ := p
  cases b <;> rfl

@[simp] theorem neg_held {W : Type} (a : W → Bool) (p : Literal W) :
    Held a (negLit p) ↔ ¬ Held a p := by
  obtain ⟨v,b⟩ := p
  cases b <;> cases e : a v <;> simp [Held,negLit,e]

def Assumes {α : Type} (P : α → Prop) (p : Option α) : Prop := ∀ x, p = some x → P x

theorem assumes_none {α : Type} (P : α → Prop) : Assumes P none := by simp [Assumes]

theorem assumes_some {α : Type} {P : α → Prop} {x : α} : Assumes P (some x) ↔ P x := by
  simp [Assumes]

def premiseClause {W : Type} (p : Option (Literal W)) : Clause W :=
  p.elim ∅ (fun l => {negLit l})

def horn {W : Type} [DecidableEq W] (head : Literal W) (p q : Option (Literal W)) : Clause W :=
  insert head (premiseClause p ∪ premiseClause q)

theorem horn_width {W : Type} [DecidableEq W] (l : Literal W) (p q : Option (Literal W)) :
    (horn l p q).card ≤ 3 := by
  have small (o : Option (Literal W)) : (premiseClause o).card≤1 := by
    cases o <;> simp [premiseClause]
  have plus := Finset.card_union_le (premiseClause p) (premiseClause q)
  have p1 := small p
  have q1 := small q
  exact (Finset.card_insert_le _ _).trans (by omega)

private theorem premise_sat {W : Type} (a : W → Bool) (p : Option (Literal W)) :
    ClauseSat a (premiseClause p) ↔ ¬ Assumes (Held a) p := by
  cases p with
  | none => simp [ClauseSat,premiseClause,Assumes]
  | some l =>
    rw [assumes_some,← neg_held]
    change (∃ t ∈ ({negLit l} : Clause W), Held a t) ↔ _
    constructor
    · rintro ⟨t,ht,hv⟩
      exact Finset.mem_singleton.mp ht ▸ hv
    · intro h
      exact ⟨_,Finset.mem_singleton_self _,h⟩

theorem horn_sat {W : Type} [DecidableEq W] (a : W → Bool) (l : Literal W) (p q : Option (Literal W)) :
    ClauseSat a (horn l p q) ↔ (Assumes (Held a) p → Assumes (Held a) q → Held a l) := by
  classical
  have shape : ClauseSat a (horn l p q) ↔
      Held a l ∨ ClauseSat a (premiseClause p) ∨ ClauseSat a (premiseClause q) := by
    constructor
    · rintro ⟨t,ht,hv⟩
      rcases Finset.mem_insert.mp ht with rfl | rest
      · exact Or.inl hv
      · exact Or.inr ((Finset.mem_union.mp rest).elim (fun h => .inl ⟨t,h,hv⟩) (fun h => .inr ⟨t,h,hv⟩))
    · rintro (hv | ⟨t,ht,hv⟩ | ⟨t,ht,hv⟩)
      · exact ⟨l,Finset.mem_insert_self _ _,hv⟩
      · exact ⟨t,Finset.mem_insert_of_mem (Finset.mem_union_left _ ht),hv⟩
      · exact ⟨t,Finset.mem_insert_of_mem (Finset.mem_union_right _ ht),hv⟩
  rw [shape,premise_sat,premise_sat]
  tauto

theorem horn_fires {W : Type} [DecidableEq W] {F : Finset (Clause W)}
    {S : Set (Literal W)} {l : Literal W} {p q : Option (Literal W)}
    (present : horn l p q ∈ F) (left : Assumes (· ∈ S) p) (right : Assumes (· ∈ S) q) :
    l ∈ Step F S := by
  refine Or.inr ⟨horn l p q,present,Finset.mem_insert_self _ _,?_⟩
  intro other here diff
  have inBody := (Finset.mem_insert.mp here).resolve_left diff
  have unitClause (m : Option (Literal W)) (known : Assumes (· ∈ S) m)
      (member : other ∈ premiseClause m) : negLit other ∈ S := by
    cases m with
    | none => simp [premiseClause] at member
    | some lit =>
      have eq : other=negLit lit := Finset.mem_singleton.mp member
      rw [eq,neg_neg]
      exact known _ rfl
  exact (Finset.mem_union.mp inBody).elim (unitClause p left) (unitClause q right)

theorem step_sound {W : Type} {F : Finset (Clause W)} {S : Set (Literal W)}
    {a : W → Bool} (sat : Satisfies a (↑F : Set _)) (truth : ∀ p ∈ S, Held a p) :
    ∀ p ∈ Step F S, Held a p := by
  intro p hp
  rcases hp with know | ⟨D,hD,hp,other⟩
  · exact truth _ know
  · obtain ⟨l,hl,h⟩ := sat D hD
    by_cases eq : l=p
    · exact eq ▸ h
    · exact ((neg_held a l).mp (truth _ (other l hl eq)) h).elim

theorem known_succ {V : Type} {m i : ℕ} {F : Finset (Clause (Sum V (Fin m)))}
    {P : Finset (Literal V)} : Known (i+1) F P = Step F (Known i F P) :=
  Function.iterate_succ_apply' ..

theorem seed_known {V : Type} {m : ℕ} {F : Finset (Clause (Sum V (Fin m)))}
    {P : Finset (Literal V)} (d : ℕ) {p : Literal V} (hp : p∈P) :
    (Sum.inl p.1,p.2) ∈ Known d F P := by
  induction d with
  | zero => exact ⟨p,hp,rfl⟩
  | succ d ih => rw [known_succ]; exact Or.inl ih

theorem known_sound {V : Type} {m : ℕ} {F : Finset (Clause (Sum V (Fin m)))}
    {P : Finset (Literal V)} {a : V → Bool} {aux : Fin m → Bool}
    (sat : Satisfies (Sum.elim a aux) (↑F : Set _)) (fit : Fits P a) (d : ℕ) :
    ∀ p ∈ Known d F P, Held (Sum.elim a aux) p := by
  induction d with
  | zero =>
    intro p hp
    obtain ⟨l,hl,rfl⟩ := hp
    exact fit l hl
  | succ d ih =>
    rw [known_succ]
    exact step_sound sat ih

end PEqualNP.Outside.L_lib_2824

namespace PEqualNP.Outside.L_lib_2824.Walk

namespace Bellman

section BellmanFord

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
variable (E : Finset ι) (srcE dstE : ι → V) (wtE : ι → ℤ)

def IsWalk : V → V → List ι → Prop
  | x, y, [] => x = y
  | x, y, e :: es => e ∈ E ∧ srcE e = x ∧ IsWalk (dstE e) y es

def walkWt (es : List ι) : ℤ :=
  (es.map wtE).sum

def IsSimpleCycle (es : List ι) : Prop :=
  es ≠ [] ∧ (∃ x, IsWalk E srcE dstE x x es) ∧ (es.map srcE).Nodup

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
lemma isWalk_append {x y z : V} {es₁ es₂ : List ι}
    (h₁ : IsWalk E srcE dstE x y es₁) (h₂ : IsWalk E srcE dstE y z es₂) :
    IsWalk E srcE dstE x z (es₁ ++ es₂) := by
  induction es₁ generalizing x with
  | nil =>
    simp only [IsWalk] at h₁
    subst h₁
    exact h₂
  | cons e es ih =>
    rcases h₁ with ⟨he, hs, hrest⟩
    exact ⟨he, hs, ih hrest⟩

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
lemma isWalk_split {x z : V} {es₁ es₂ : List ι}
    (h : IsWalk E srcE dstE x z (es₁ ++ es₂)) :
    ∃ y, IsWalk E srcE dstE x y es₁ ∧ IsWalk E srcE dstE y z es₂ := by
  induction es₁ generalizing x with
  | nil => exact ⟨x, rfl, h⟩
  | cons e es ih =>
    rcases h with ⟨he, hs, hrest⟩
    obtain ⟨y, h1, h2⟩ := ih hrest
    exact ⟨y, ⟨he, hs, h1⟩, h2⟩

omit [DecidableEq ι] in
lemma walkWt_append (es₁ es₂ : List ι) :
    walkWt wtE (es₁ ++ es₂) = walkWt wtE es₁ + walkWt wtE es₂ := by
  simp [walkWt]

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
lemma split_mem_src {x y : V} {es : List ι} {z : V}
    (hw : IsWalk E srcE dstE x y es) (hz : z ∈ es.map srcE) :
    ∃ p₁ e p₂, es = p₁ ++ e :: p₂ ∧ srcE e = z ∧
      IsWalk E srcE dstE x z p₁ ∧ IsWalk E srcE dstE z y (e :: p₂) := by
  induction es generalizing x with
  | nil => simp at hz
  | cons a rest ih =>
    rcases hw with ⟨ha, hsa, hrest⟩
    simp only [List.map_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · subst hsa
      exact ⟨[], a, rest, rfl, rfl, rfl, ha, rfl, hrest⟩
    · obtain ⟨p₁, e, p₂, hEq, he, h1, h2⟩ := ih hrest hz'
      exact ⟨a :: p₁, e, p₂, by simp [hEq], he, ⟨ha, hsa, h1⟩, h2⟩

omit [Fintype V] [DecidableEq ι] in
lemma split_not_nodup_walk {x y : V} {es : List ι}
    (hw : IsWalk E srcE dstE x y es) (hnd : ¬ (es.map srcE).Nodup) :
    ∃ p₁ c p₂, es = p₁ ++ c ++ p₂ ∧ c ≠ [] ∧ (∃ z, IsWalk E srcE dstE z z c) ∧
      IsWalk E srcE dstE x y (p₁ ++ p₂) ∧ c.length < es.length ∧ (p₁ ++ p₂).length < es.length := by
  induction es generalizing x with
  | nil => simp at hnd
  | cons a rest ih =>
    rcases hw with ⟨ha, hsa, hrest⟩
    simp only [List.map_cons, List.nodup_cons, not_and] at hnd
    by_cases hmem : srcE a ∈ rest.map srcE
    · obtain ⟨p₁, e, p₂, hEq, he, h1, h2⟩ := split_mem_src E srcE dstE hrest hmem
      refine ⟨[], a :: p₁, e :: p₂, by simp [hEq], by simp, ⟨x, ha, hsa, ?_⟩, ?_, ?_, ?_⟩
      · rw [← hsa]; exact h1
      · simp only [List.nil_append]; rw [← hsa]; exact h2
      · simp only [hEq, List.length_cons, List.length_append]; omega
      · simp only [hEq, List.nil_append, List.length_cons, List.length_append]; omega
    · have hnd_rest : ¬ (rest.map srcE).Nodup := fun h => hnd hmem h
      obtain ⟨p₁, c, p₂, hEq, hcne, ⟨z, hzc⟩, hrest', hclen, hplen⟩ := ih hrest hnd_rest
      refine ⟨a :: p₁, c, p₂, by simp [hEq], hcne, ⟨z, hzc⟩, ⟨ha, hsa, hrest'⟩, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [List.cons_append, List.length_cons] at hplen ⊢; omega

omit [Fintype V] [DecidableEq ι] in
lemma simple_cycle_nonneg_imp_closed_nonneg
    (hsim : ∀ cs, IsSimpleCycle E srcE dstE cs → 0 ≤ walkWt wtE cs) :
    ∀ (m : ℕ) (es : List ι) (x : V), es.length ≤ m → IsWalk E srcE dstE x x es → 0 ≤ walkWt wtE es := by
  intro m
  induction m with
  | zero =>
    intro es x hlen _
    have hes : es = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hes
    simp [walkWt]
  | succ m ih =>
    intro es x hlen hw
    by_cases hne : es = []
    · subst hne; simp [walkWt]
    by_cases hnd : (es.map srcE).Nodup
    · exact hsim es ⟨hne, ⟨x, hw⟩, hnd⟩
    · obtain ⟨p₁, c, p₂, hEq, _, ⟨z, hzc⟩, hp, hclen, hplen⟩ :=
        split_not_nodup_walk E srcE dstE hw hnd
      have hwc : 0 ≤ walkWt wtE c := ih c z (by omega) hzc
      have hwp : 0 ≤ walkWt wtE (p₁ ++ p₂) := ih (p₁ ++ p₂) x (by omega) hp
      have hsum : walkWt wtE es = walkWt wtE (p₁ ++ p₂) + walkWt wtE c := by
        rw [hEq]
        simp [walkWt]
        ring
      omega

omit [DecidableEq ι] in
lemma shorten_walk (hclosed : ∀ z cs, IsWalk E srcE dstE z z cs → 0 ≤ walkWt wtE cs) :
    ∀ (m : ℕ) (x y : V) (es : List ι), es.length ≤ m → IsWalk E srcE dstE x y es →
      ∃ es', IsWalk E srcE dstE x y es' ∧ es'.length ≤ Fintype.card V ∧ walkWt wtE es' ≤ walkWt wtE es := by
  intro m
  induction m with
  | zero =>
    intro x y es hlen hw
    exact ⟨es, hw, Nat.le_trans hlen (Nat.zero_le _), le_refl _⟩
  | succ m ih =>
    intro x y es hlen hw
    by_cases hcard : es.length ≤ Fintype.card V
    · exact ⟨es, hw, hcard, le_refl _⟩
    · have hnd : ¬ (es.map srcE).Nodup := by
        intro hnd
        have h1 : (es.map srcE).toFinset.card = (es.map srcE).length := List.toFinset_card_of_nodup hnd
        have h2 : (es.map srcE).toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
        rw [List.length_map] at h1
        omega
      obtain ⟨p₁, c, p₂, hEq, _, ⟨z, hzc⟩, hp, _, hplen⟩ :=
        split_not_nodup_walk E srcE dstE hw hnd
      obtain ⟨es', hw', hlen', hwt'⟩ := ih x y (p₁ ++ p₂) (by omega) hp
      have hwc : 0 ≤ walkWt wtE c := hclosed z c hzc
      have hsum : walkWt wtE es = walkWt wtE (p₁ ++ p₂) + walkWt wtE c := by
        rw [hEq]; simp [walkWt]; ring
      exact ⟨es', hw', hlen', by omega⟩

noncomputable def bfDist : ℕ → V → ℤ
  | 0, _ => 0
  | k + 1, v =>
    (insert (bfDist k v) ((E.filter (fun e => dstE e = v)).image (fun e => bfDist k (srcE e) + wtE e))).min'
      (Finset.insert_nonempty _ _)

omit [Fintype V] [DecidableEq ι] in
lemma bfDist_step_le (k : ℕ) (v : V) :
    bfDist E srcE dstE wtE (k + 1) v ≤ bfDist E srcE dstE wtE k v := by
  exact Finset.min'_le _ _ (Finset.mem_insert_self (bfDist E srcE dstE wtE k v) _)

omit [Fintype V] [DecidableEq ι] in
lemma bfDist_edge_le (k : ℕ) {e : ι} (he : e ∈ E) :
    bfDist E srcE dstE wtE (k + 1) (dstE e) ≤ bfDist E srcE dstE wtE k (srcE e) + wtE e := by
  have hdef : bfDist E srcE dstE wtE (k + 1) (dstE e) =
      (insert (bfDist E srcE dstE wtE k (dstE e))
        ((E.filter (fun e' => dstE e' = dstE e)).image (fun e' => bfDist E srcE dstE wtE k (srcE e') + wtE e'))).min'
        (Finset.insert_nonempty _ _) := rfl
  rw [hdef]
  apply Finset.min'_le
  apply Finset.mem_insert_of_mem
  refine Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, rfl⟩, rfl⟩

omit [Fintype V] [DecidableEq ι] in
lemma bfDist_achievable (k : ℕ) (v : V) :
    ∃ x es, IsWalk E srcE dstE x v es ∧ es.length ≤ k ∧ walkWt wtE es = bfDist E srcE dstE wtE k v := by
  induction k generalizing v with
  | zero => exact ⟨v, [], rfl, le_refl 0, by simp [bfDist, walkWt]⟩
  | succ k ih =>
    have hmem := Finset.min'_mem _ (Finset.insert_nonempty (bfDist E srcE dstE wtE k v)
      ((E.filter (fun e => dstE e = v)).image (fun e => bfDist E srcE dstE wtE k (srcE e) + wtE e)))
    change bfDist E srcE dstE wtE (k + 1) v ∈ _ at hmem
    rw [Finset.mem_insert, Finset.mem_image] at hmem
    rcases hmem with hEq | ⟨e, he, hEq⟩
    · obtain ⟨x, es, hw, hlen, hwt⟩ := ih v
      exact ⟨x, es, hw, Nat.le_succ_of_le hlen, hwt.trans hEq.symm⟩
    · rw [Finset.mem_filter] at he
      obtain ⟨x, es, hw, hlen, hwt⟩ := ih (srcE e)
      refine ⟨x, es ++ [e], isWalk_append E srcE dstE hw ⟨he.1, rfl, he.2⟩, by simp; omega, ?_⟩
      rw [walkWt_append, hwt]
      simp [walkWt, hEq]

omit [Fintype V] [DecidableEq ι] in
lemma bfDist_le_walk (k : ℕ) :
    ∀ x v es, IsWalk E srcE dstE x v es → es.length ≤ k → bfDist E srcE dstE wtE k v ≤ walkWt wtE es := by
  induction k with
  | zero =>
    intro x v es hw hlen
    have hes : es = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hes
    simp only [IsWalk] at hw
    subst hw
    simp [bfDist, walkWt]
  | succ k ih =>
    intro x v es hw hlen
    cases hrev : es.reverse with
    | nil =>
      have hes : es = [] := List.reverse_eq_nil_iff.1 hrev
      subst hes
      simp only [IsWalk] at hw
      subst hw
      exact le_trans (bfDist_step_le E srcE dstE wtE k x) (ih x x [] rfl (Nat.zero_le k))
    | cons e rev_rest =>
      have hes : es = rev_rest.reverse ++ [e] := by
        have := congrArg List.reverse hrev
        simpa using this
      rw [hes] at hw hlen ⊢
      obtain ⟨y, hy1, hy2⟩ := isWalk_split E srcE dstE hw
      rcases hy2 with ⟨heE, hsy, hdy⟩
      simp only [IsWalk] at hdy
      subst hdy
      rw [← hsy] at hy1
      have hlen1 : rev_rest.reverse.length ≤ k := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      have hih := ih x (srcE e) rev_rest.reverse hy1 hlen1
      have hed := bfDist_edge_le E srcE dstE wtE k heE
      rw [walkWt_append]
      simp [walkWt] at hih hed ⊢
      omega

omit [DecidableEq ι] in
theorem exists_potential_of_nonneg_cycles
    (hsim : ∀ cs, IsSimpleCycle E srcE dstE cs → 0 ≤ walkWt wtE cs) :
    ∃ d : V → ℤ, ∀ e ∈ E, d (dstE e) - d (srcE e) ≤ wtE e := by
  have hclosed : ∀ z cs, IsWalk E srcE dstE z z cs → 0 ≤ walkWt wtE cs :=
    fun z cs h => simple_cycle_nonneg_imp_closed_nonneg E srcE dstE wtE hsim cs.length cs z (le_refl _) h
  let M := Fintype.card V
  refine ⟨bfDist E srcE dstE wtE M, fun e he => ?_⟩
  have h1 := bfDist_edge_le E srcE dstE wtE M he
  obtain ⟨x, es, hw, hlen, hwt⟩ := bfDist_achievable E srcE dstE wtE (M + 1) (dstE e)
  obtain ⟨es', hw', hlen', hwt'⟩ := shorten_walk E srcE dstE wtE hclosed (M + 1) x (dstE e) es hlen hw
  have h2 := bfDist_le_walk E srcE dstE wtE M x (dstE e) es' hw' hlen'
  omega

end BellmanFord

end Bellman

abbrev Pin (e : ℕ) := Fin e × Bool
abbrev Arc (e : ℕ) := Pin e ⊕ Pin e

variable {n e : ℕ}

def arcLabel (a : Arc e) : Pin e := a.elim id id

def src (u v : Fin e → Fin n) (a : Arc e) : Fin n :=
  if (arcLabel a).2 then v (arcLabel a).1 else u (arcLabel a).1

def dst (u v : Fin e → Fin n) (a : Arc e) : Fin n :=
  if (arcLabel a).2 then u (arcLabel a).1 else v (arcLabel a).1

def arcWeight : Arc e → ℤ
  | .inl _ => 1
  | .inr _ => -1

def arcs (P : Finset (Pin e)) : Finset (Arc e) :=
  (Finset.univ : Finset (Pin e)).map Function.Embedding.inl ∪ P.map Function.Embedding.inr

@[simp] theorem mem_base (P : Finset (Pin e)) (p : Pin e) :
    (Sum.inl p : Arc e) ∈ arcs P := by simp [arcs]

@[simp] theorem mem_pin (P : Finset (Pin e)) (p : Pin e) :
    (Sum.inr p : Arc e) ∈ arcs P ↔ p ∈ P := by simp [arcs]

abbrev Path (u v : Fin e → Fin n) (P : Finset (Pin e)) (x y : Fin n) (ls : List (Arc e)) : Prop :=
  Bellman.IsWalk (arcs P) (src u v) (dst u v) x y ls

abbrev weight (ls : List (Arc e)) : ℤ := Bellman.walkWt arcWeight ls

def arcPin : Arc e → Option (Pin e)
  | .inl _ => none
  | .inr p => some p

def pinCount (ls : List (Arc e)) : ℕ := (ls.filterMap arcPin).length

def pinsUsed (ls : List (Arc e)) : Finset (Pin e) := (ls.filterMap arcPin).toFinset

theorem mem_pinsUsed {ls : List (Arc e)} {p : Pin e} :
    p ∈ pinsUsed ls ↔ Sum.inr p ∈ ls := by
  simp only [pinsUsed,List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨a,ha,eq⟩
    cases a with
    | inl a => simp [arcPin] at eq
    | inr a =>
      have h : a=p := Option.some.inj eq
      exact h ▸ ha
  · intro h
    exact ⟨.inr p,h,rfl⟩

theorem pinCount_append (a b : List (Arc e)) : pinCount (a++b)=pinCount a+pinCount b := by
  simp [pinCount,List.filterMap_append]

@[simp] theorem pinCount_plain_cons (p : Pin e) (ls : List (Arc e)) :
    pinCount (Sum.inl p::ls)=pinCount ls := by
  unfold pinCount
  rw [List.filterMap_cons_none (show arcPin (Sum.inl p)=none from rfl)]

@[simp] theorem pinCount_pin_cons (p : Pin e) (ls : List (Arc e)) :
    pinCount (Sum.inr p::ls)=pinCount ls+1 := by
  unfold pinCount
  rw [List.filterMap_cons_some (show arcPin (Sum.inr p)=some p from rfl)]
  rfl

theorem flipped_arc (u v : Fin e→Fin n) (j : Fin e) (b : Bool) :
    src u v (.inr (j,!b))=dst u v (.inr (j,b)) ∧
      dst u v (.inr (j,!b))=src u v (.inr (j,b)) := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem weight_append (a b : List (Arc e)) : weight (a++b)=weight a+weight b :=
  Bellman.walkWt_append arcWeight a b

theorem weight_bounds (ls : List (Arc e)) :
    -(ls.length:ℤ) ≤ weight ls ∧ weight ls≤ls.length := by
  induction ls with
  | nil => simp [Bellman.walkWt]
  | cons a ls ih =>
    cases a <;> simp [Bellman.walkWt,arcWeight] at * <;> omega

variable {u v : Fin e → Fin n} {P Q : Finset (Pin e)} {x y z : Fin n}

theorem path_nil (u v : Fin e → Fin n) (P : Finset (Pin e)) (x : Fin n) :
    Path u v P x x [] := rfl

theorem path_append {a b : List (Arc e)} (h₁ : Path u v P x y a) (h₂ : Path u v P y z b) :
    Path u v P x z (a++b) :=
  Bellman.isWalk_append _ _ _ h₁ h₂

theorem path_split {a b : List (Arc e)} (h : Path u v P x z (a++b)) :
    ∃ y, Path u v P x y a ∧ Path u v P y z b :=
  Bellman.isWalk_split _ _ _ h

theorem path_single (u v : Fin e → Fin n) {P : Finset (Pin e)} {a : Arc e}
    (h : a ∈ arcs P) : Path u v P (src u v a) (dst u v a) [a] :=
  ⟨h,rfl,rfl⟩

theorem path_mem {ls : List (Arc e)} (h : Path u v P x y ls) {a : Arc e} (ha : a∈ls) :
    a ∈ arcs P := by
  induction ls generalizing x with
  | nil => simp at ha
  | cons b tail ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact ih h.2.2 ha

theorem path_restrict {ls : List (Arc e)} (h : Path u v P x y ls)
    (all : ∀ a∈ls, a∈arcs Q) : Path u v Q x y ls := by
  induction ls generalizing x with
  | nil => exact h
  | cons a rest ih =>
    exact ⟨all a (by simp),h.2.1,ih h.2.2 fun b hb => all b (List.mem_cons_of_mem _ hb)⟩

theorem path_mono {ls : List (Arc e)} (h : Path u v P x y ls) (sub : P⊆Q) :
    Path u v Q x y ls := by
  apply path_restrict h
  intro a ha
  have old := path_mem h ha
  cases a with
  | inl p => exact mem_base Q p
  | inr p => exact (mem_pin Q p).mpr (sub ((mem_pin P p).mp old))

theorem path_erase {ls : List (Arc e)} (h : Path u v P x y ls) {p : Pin e}
    (unused : p ∉ pinsUsed ls) : Path u v (P.erase p) x y ls := by
  apply path_restrict h
  intro a ha
  cases a with
  | inl p => exact mem_base _ _
  | inr q =>
    have old := (mem_pin P q).mp (path_mem h ha)
    have ne : q≠p := fun eq => unused (mem_pinsUsed.mpr (eq ▸ ha))
    exact (mem_pin _ _).mpr (Finset.mem_erase.mpr ⟨ne,old⟩)

theorem path_bound (d : Fin n → ℤ) (feas : ∀ a∈arcs P, d (dst u v a)-d (src u v a)≤arcWeight a)
    {ls : List (Arc e)} (h : Path u v P x y ls) : d y-d x≤weight ls := by
  induction ls generalizing x with
  | nil =>
    have eq : x=y := h
    simp [eq,Bellman.walkWt]
  | cons a tail ih =>
    obtain ⟨ha,srcEq,remain⟩ := h
    have base := feas a ha
    rw [srcEq] at base
    have bound := ih remain
    change d y-d x≤arcWeight a+weight tail
    omega

def Realizes (u v : Fin e → Fin n) (a : Fin e → Bool) : Prop :=
  ∃ h : Fin n → ℤ, ∀ j, h (v j)-h (u j)=if a j then 1 else -1

abbrev Extendable (u v : Fin e → Fin n) (P : Finset (Pin e)) : Prop :=
  ∃ a, Realizes u v a ∧ Fits P a

theorem assigned_potential (h : Fin n → ℤ) (a : Fin e → Bool)
    (model : ∀ j, h (v j)-h (u j)=if a j then 1 else -1) (fit : Fits P a) :
    ∀ b∈arcs P, h (dst u v b)-h (src u v b)≤arcWeight b := by
  intro b hb
  cases b with
  | inl b =>
    obtain ⟨j,dir⟩ := b
    have hh := model j
    cases dir <;> cases eq : a j <;> simp [eq,src,dst,arcLabel,arcWeight] at hh ⊢ <;> omega
  | inr b =>
    obtain ⟨j,dir⟩ := b
    have eq := fit (j,dir) ((mem_pin P (j,dir)).mp hb)
    change a j=dir at eq
    have hh := model j
    cases dir <;> simp [eq,src,dst,arcLabel,arcWeight] at hh ⊢ <;> omega

theorem realized_path_bound {a : Fin e → Bool} (model : Realizes u v a) (fit : Fits P a) :
    ∃ h : Fin n→ℤ, (∀ j, h (v j)-h (u j)=if a j then 1 else -1) ∧
      ∀ x y ls, Path u v P x y ls → h y-h x≤weight ls := by
  obtain ⟨h,known⟩ := model
  exact ⟨h,known,fun _ _ _ p => path_bound h (assigned_potential h a known fit) p⟩

private def sidedBit (b : Bool) : ℤ := if b then 1 else 0

theorem arc_sides {side : Fin n → Bool} (bip : ∀ j, side (u j)≠side (v j)) (a : Arc e) :
    side (src u v a)≠side (dst u v a) := by
  rcases a with ⟨j,b⟩ | ⟨j,b⟩ <;> cases b <;>
    first
    | exact bip j
    | exact (bip j).symm

private theorem arc_odd (a : Arc e) : arcWeight a % 2 = 1 := by
  cases a <;> rfl

private def adjust (a : ℤ) (b : Bool) : ℤ :=
  if a % 2 = sidedBit b then a else a-1

private theorem adjust_facts (a : ℤ) (b : Bool) :
    a-1≤adjust a b ∧ adjust a b≤a ∧ adjust a b % 2=sidedBit b := by
  cases b <;> simp [adjust,sidedBit] <;> split <;> omega

private theorem round_potential {side : Fin n → Bool}
    (bip : ∀ j, side (u j)≠side (v j)) (g : Fin n→ℤ)
    (bound : ∀ a∈arcs P, g (dst u v a)-g (src u v a)≤arcWeight a) :
    ∃ h : Fin n→ℤ, (∀ a, h a % 2 = sidedBit (side a)) ∧
      ∀ a∈arcs P, h (dst u v a)-h (src u v a)≤arcWeight a := by
  let h (a : Fin n) := adjust (g a) (side a)
  refine ⟨h,fun a => (adjust_facts (g a) (side a)).2.2,?_⟩
  intro a ha
  have gbd := bound a ha
  have different := arc_sides bip a
  have odd := arc_odd a
  let s := src u v a
  let t := dst u v a
  have hs : g s-1≤h s ∧ h s≤g s ∧ h s % 2=sidedBit (side s) := adjust_facts _ _
  have ht : g t-1≤h t ∧ h t≤g t ∧ h t % 2=sidedBit (side t) := adjust_facts _ _
  change g t-g s≤arcWeight a at gbd
  change side s≠side t at different
  change h t-h s≤arcWeight a
  cases sa : side s <;> cases ta : side t <;> simp [sa,ta,sidedBit] at hs ht different <;> omega

private theorem extends_of_potential {side : Fin n → Bool}
    (bip : ∀ j, side (u j)≠side (v j)) (g : Fin n→ℤ)
    (bound : ∀ a∈arcs P, g (dst u v a)-g (src u v a)≤arcWeight a) :
    Extendable u v P := by
  obtain ⟨h,par,window⟩ := round_potential bip g bound
  have step (j : Fin e) : h (v j)-h (u j)=1 ∨ h (v j)-h (u j)= -1 := by
    have lo := window (.inl (j,true)) (mem_base P (j,true))
    have hi := window (.inl (j,false)) (mem_base P (j,false))
    change h (u j)-h (v j)≤1 at lo
    change h (v j)-h (u j)≤1 at hi
    have pu := par (u j)
    have pv := par (v j)
    have flip := bip j
    cases su : side (u j) <;> cases sv : side (v j) <;>
      simp [su,sv,sidedBit] at pu pv flip <;> omega
  let a (j : Fin e) := decide (h (v j)-h (u j)=1)
  refine ⟨a,⟨h,?_⟩,?_⟩
  · intro j
    rcases step j with eq | eq <;> simp [a,eq]
  · rintro ⟨j,b⟩ hp
    have edge := window (.inr (j,b)) ((mem_pin P (j,b)).mpr hp)
    cases b
    · change h (v j)-h (u j)≤ -1 at edge
      have hne : h (v j)-h (u j)≠1 := by omega
      simp [a,hne]
    · change h (u j)-h (v j)≤ -1 at edge
      have eq : h (v j)-h (u j)=1 := (step j).resolve_right (by omega)
      simp [a,eq]

abbrev SimpleCycle (u v : Fin e→Fin n) (P : Finset (Pin e)) (ls : List (Arc e)) : Prop :=
  Bellman.IsSimpleCycle (arcs P) (src u v) (dst u v) ls

def NegativeCycle (u v : Fin e→Fin n) (P : Finset (Pin e)) (ls : List (Arc e)) : Prop :=
  SimpleCycle u v P ls ∧ weight ls<0

theorem extendable_iff_cycles {side : Fin n→Bool} (bip : ∀ j, side (u j)≠side (v j)) :
    Extendable u v P ↔ ∀ ls, SimpleCycle u v P ls → 0≤weight ls := by
  constructor
  · rintro ⟨a,⟨h,model⟩,fit⟩ ls ⟨_,⟨z,path⟩,_⟩
    have safe := path_bound h (assigned_potential h a model fit) path
    omega
  · intro safe
    obtain ⟨g,bound⟩ := Bellman.exists_potential_of_nonneg_cycles (arcs P) (src u v)
      (dst u v) arcWeight safe
    exact extends_of_potential bip g bound

theorem extendable_iff_closed {side : Fin n→Bool} (bip : ∀ j, side (u j)≠side (v j)) :
    Extendable u v P ↔ ∀ x ls, Path u v P x x ls → 0≤weight ls := by
  constructor
  · rintro ⟨a,⟨h,model⟩,fit⟩ x ls path
    have safe := path_bound h (assigned_potential h a model fit) path
    omega
  · intro h
    apply (extendable_iff_cycles bip).mpr
    rintro ls ⟨_,⟨x,path⟩,_⟩
    exact h x ls path

theorem simple_length {ls : List (Arc e)} (h : SimpleCycle u v P ls) : ls.length≤n := by
  have bound := Finset.card_le_univ ((ls.map (src u v)).toFinset)
  rw [List.toFinset_card_of_nodup h.2.2,List.length_map,Fintype.card_fin] at bound
  exact bound

theorem negative_of_not_extendable {side : Fin n→Bool} (bip : ∀ j, side (u j)≠side (v j))
    (no : ¬ Extendable u v P) : ∃ ls, NegativeCycle u v P ls ∧ ls.length≤n := by
  classical
  have notAll := mt (extendable_iff_cycles bip).2 no
  obtain ⟨ls,h⟩ := not_forall.mp notAll
  have simple : SimpleCycle u v P ls := by
    by_contra missing
    exact h (fun hs => (missing hs).elim)
  have lt : weight ls<0 := lt_of_not_ge (fun hle => h (fun _ => hle))
  exact ⟨ls,⟨simple,lt⟩,simple_length simple⟩

theorem path_parity {side : Fin n→Bool} (bip : ∀ j, side (u j)≠side (v j))
    {ls : List (Arc e)} (p : Path u v P x y ls) :
    (weight ls+sidedBit (side x)) % 2 = sidedBit (side y) := by
  induction ls generalizing x with
  | nil =>
    have eq : x=y := p
    subst y
    cases side x <;> simp [Bellman.walkWt,sidedBit]
  | cons a tail ih =>
    obtain ⟨_,ha,rest⟩ := p
    have opp := arc_sides bip a
    rw [ha] at opp
    have ens := ih rest
    have odd := arc_odd a
    change (arcWeight a+weight tail+sidedBit (side x)) % 2 = sidedBit (side y)
    cases hx : side x <;> cases hy : side (dst u v a) <;>
      simp [hx,hy,sidedBit] at opp ens ⊢ <;> omega

private theorem pins_card {ls : List (Arc e)} (one : ls.Nodup) :
    (pinsUsed ls).card = pinCount ls := by
  induction ls with
  | nil => simp [pinsUsed,pinCount]
  | cons a tail ih =>
    obtain ⟨outside,unique⟩ := List.nodup_cons.mp one
    cases a with
    | inl p =>
      have skip : (Sum.inl p :: tail).filterMap arcPin=tail.filterMap arcPin :=
        List.filterMap_cons_none (by rfl)
      simpa only [pinsUsed,pinCount,skip] using ih unique
    | inr p =>
      have pm : p∉pinsUsed tail := fun h => outside (mem_pinsUsed.mp h)
      have eq : pinsUsed (.inr p::tail) = insert p (pinsUsed tail) := by simp [pinsUsed,arcPin]
      have count : pinCount (.inr p::tail) = pinCount tail+1 := by simp [pinCount,arcPin]
      rw [eq,Finset.card_insert_of_notMem pm,count,ih unique]

theorem core_cycle {side : Fin n→Bool} (bip : ∀ j, side (u j)≠side (v j))
    (core : Core (Realizes u v) P) :
    ∃ ls, NegativeCycle u v P ls ∧ ls.length≤n ∧ pinsUsed ls=P ∧ pinCount ls=P.card := by
  obtain ⟨ls,negative,length⟩ := negative_of_not_extendable bip core.2.1
  obtain ⟨x,path⟩ := negative.1.2.1
  have pins : pinsUsed ls=P := by
    ext p
    constructor
    · intro hp
      exact (mem_pin P p).mp (path_mem path (mem_pinsUsed.mp hp))
    · intro hp
      by_contra unused
      have okay := (extendable_iff_closed bip).mp (core.2.2 p hp)
      exact (not_lt_of_ge (okay x ls (path_erase path unused))) negative.2
  have once : ls.Nodup := List.Nodup.of_map (src u v) negative.1.2.2
  exact ⟨ls,negative,length,pins,(pins_card once).symm.trans (congrArg Finset.card pins)⟩

theorem core_conflict_path {side : Fin n→Bool} (bip : ∀ j, side (u j)≠side (v j))
    (core : Core (Realizes u v) P) {p : Pin e} (hp : p∈P) :
    ∃ ls, Path u v (P.erase p) (dst u v (.inr p)) (src u v (.inr p)) ls ∧
      weight ls ≤ -1 ∧ ls.length<n ∧ pinCount ls+1=P.card := by
  obtain ⟨loop,negative,length,used,count⟩ := core_cycle bip core
  obtain ⟨origin,closed⟩ := negative.1.2.1
  have actual : (.inr p : Arc e) ∈ loop := mem_pinsUsed.mp (used.symm ▸ hp)
  obtain ⟨a,b,splitAt⟩ := List.append_of_mem actual
  rw [splitAt] at closed
  obtain ⟨atHead,pre,pinAndAfter⟩ := path_split closed
  obtain ⟨_,which,post⟩ := pinAndAfter
  let arc : Arc e := .inr p
  have trail : Path u v P (dst u v arc) (src u v arc) (b++a) := which.symm ▸ path_append post pre
  have unique : loop.Nodup := List.Nodup.of_map (src u v) negative.1.2.2
  rw [splitAt] at unique
  obtain ⟨_,remaining,cross⟩ := List.nodup_append.mp unique
  have unused : p∉pinsUsed (b++a) := by
    intro h
    rcases List.mem_append.mp (mem_pinsUsed.mp h) with hb | ha
    · exact (List.nodup_cons.mp remaining).1 hb
    · exact cross arc ha arc (List.mem_cons_self) rfl
  have neg := negative.2
  have exactWt : weight loop = weight (b++a)-1 := by
    rw [splitAt,weight_append,weight_append]
    change weight a+(-1+weight b)=weight b+weight a-1
    omega
  have opposite := arc_sides bip arc
  have congruent := path_parity bip trail
  have usable : weight (b++a)≤ -1 := by
    cases s : side (src u v arc) <;> cases t : side (dst u v arc) <;>
      simp [s,t,sidedBit] at opposite congruent <;> omega
  have short : (b++a).length<n := by simp only [splitAt,List.length_append,List.length_cons] at length ⊢; omega
  have pinned : pinCount (b++a)+1=P.card := by
    rw [splitAt,pinCount_append,pinCount_pin_cons] at count
    rw [pinCount_append]
    omega
  exact ⟨b++a,path_erase trail unused,usable,short,pinned⟩

end PEqualNP.Outside.L_lib_2824.Walk

namespace PEqualNP.Outside.L_lib_2824.PathsCNF

open PEqualNP.ProofComplexity PEqualNP.Search
open Walk

abbrev Wgt (n : ℕ) := Fin (2*n+1)
abbrev Position (n : ℕ) := Fin n × Fin n × Wgt n
abbrev Tag (e : ℕ) := Option (Option (Pin e))
abbrev Piece (n e : ℕ) := Position n × Tag e
abbrev MergeKey (n e : ℕ) := Piece n e × Piece n e
abbrev ForceKey (n e : ℕ) := Pin e × Fin n × Wgt n × Wgt n × Tag e × Tag e
abbrev auxCount (n : ℕ) := n * (n * (2*n+1))
abbrev Wire (n e : ℕ) := Sum (Fin e) (Fin (auxCount n))

def fromWeight (n : ℕ) (z : ℤ) : Wgt n :=
  ⟨(z+(n:ℤ)).toNat % (2*n+1),Nat.mod_lt _ (by omega)⟩

def value {n : ℕ} (w : Wgt n) : ℤ := (w.val:ℤ)-n

def WeightOK (n : ℕ) (w : ℤ) : Prop := -(n:ℤ) ≤ w ∧ w ≤ n

theorem value_from {n : ℕ} {z : ℤ} (ok : WeightOK n z) :
    value (fromWeight n z) = z := by
  have hit : (z+(n:ℤ)).toNat < 2*n+1 := by
    obtain ⟨lo,hi⟩ := ok
    omega
  unfold value fromWeight
  simp only [Nat.mod_eq_of_lt hit]
  obtain ⟨lo,hi⟩ := ok
  omega

theorem from_value {n : ℕ} (q : Wgt n) : fromWeight n (value q) = q := by
  apply Fin.ext
  change (((q.val:ℤ) - n + n).toNat % (2*n+1)) = q.val
  simp [Nat.mod_eq_of_lt q.isLt]

def address (n : ℕ) : Position n ≃ Fin (auxCount n) :=
  (Equiv.prodCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finProdFinEquiv

def visible {n e : ℕ} (p : Pin e) : Literal (Wire n e) := (.inl p.1,p.2)
def auxiliary {n e : ℕ} (p : Position n) : Literal (Wire n e) := (.inr (address n p),true)

def token {n e : ℕ} (p : Piece n e) : Option (Literal (Wire n e)) :=
  match p.2 with
  | none => none
  | some none => some (auxiliary p.1)
  | some (some l) => some (visible l)

def Reach {n e : ℕ} (u v : Fin e → Fin n) (P : Finset (Pin e)) (p : Position n) : Prop :=
  ∃ ls, Path u v P p.1 p.2.1 ls ∧ weight ls = value p.2.2

def allowed {n e : ℕ} (u v : Fin e → Fin n) (p : Piece n e) : Prop :=
  match p.2 with
  | none => Reach u v ∅ p.1
  | some none => True
  | some (some pin) => Reach u v {pin} p.1

def MergeOK {n e : ℕ} (u v : Fin e → Fin n) (t : MergeKey n e) : Prop :=
  allowed u v t.1 ∧ allowed u v t.2 ∧ t.1.1.2.1=t.2.1.1 ∧
    WeightOK n (value t.1.1.2.2 + value t.2.1.2.2)

def mergeAt {n e : ℕ} (t : MergeKey n e) : Position n :=
  (t.1.1.1,t.2.1.2.1,fromWeight n (value t.1.1.2.2 + value t.2.1.2.2))

def mergeClause {n e : ℕ} (t : MergeKey n e) : Clause (Wire n e) :=
  horn (auxiliary (mergeAt t)) (token t.1) (token t.2)

def forcePieces {n e : ℕ} (u v : Fin e → Fin n) (t : ForceKey n e) : MergeKey n e :=
  let (p,mid,a,b,pin1,pin2) := t
  (((dst u v (.inr p),mid,a),pin1),((mid,src u v (.inr p),b),pin2))

def ForceOK {n e : ℕ} (u v : Fin e → Fin n) (t : ForceKey n e) : Prop :=
  let pair := forcePieces u v t
  allowed u v pair.1 ∧ allowed u v pair.2 ∧ value pair.1.1.2.2 + value pair.2.1.2.2 ≤ -1

def forceClause {n e : ℕ} (u v : Fin e → Fin n) (t : ForceKey n e) : Clause (Wire n e) :=
  let pair := forcePieces u v t
  horn (visible (negLit t.1)) (token pair.1) (token pair.2)

def tautClause {n e : ℕ} (j : Fin e) : Clause (Wire n e) :=
  {visible (j,true),visible (j,false)}

noncomputable def merging {n e : ℕ} (u v : Fin e → Fin n) : Finset (Clause (Wire n e)) := by
  classical
  exact (Finset.univ.filter (MergeOK u v)).image mergeClause

noncomputable def forcing {n e : ℕ} (u v : Fin e → Fin n) : Finset (Clause (Wire n e)) := by
  classical
  exact (Finset.univ.filter (ForceOK u v)).image (forceClause u v)

def tautologies (n e : ℕ) : Finset (Clause (Wire n e)) := Finset.univ.image tautClause

noncomputable def formula {n e : ℕ} (u v : Fin e → Fin n) : Finset (Clause (Wire n e)) :=
  merging u v ∪ forcing u v ∪ tautologies n e

theorem contains_merge {n e : ℕ} {u v : Fin e → Fin n} {t : MergeKey n e} (ok : MergeOK u v t) :
    mergeClause t ∈ formula u v := by
  classical
  apply Finset.mem_union.mpr
  left
  apply Finset.mem_union.mpr
  left
  exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩,rfl⟩

theorem contains_force {n e : ℕ} {u v : Fin e → Fin n} {t : ForceKey n e} (ok : ForceOK u v t) :
    forceClause u v t ∈ formula u v := by
  classical
  apply Finset.mem_union.mpr
  left
  apply Finset.mem_union.mpr
  right
  exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩,rfl⟩

theorem contains_taut {n e : ℕ} (u v : Fin e → Fin n) (j : Fin e) : tautClause j ∈ formula u v :=
  Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))

theorem formula_width {n e : ℕ} (u v : Fin e → Fin n) : ∀ D ∈ formula u v, D.card ≤ 3 := by
  intro D hd
  rcases Finset.mem_union.mp hd with unions | taut
  · rcases Finset.mem_union.mp unions with merge | force
    · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp merge
      exact horn_width ..
    · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp force
      exact horn_width ..
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp taut
    exact (Finset.card_insert_le _ _).trans (by simp)

end PEqualNP.Outside.L_lib_2824.PathsCNF

namespace PEqualNP.Outside.L_lib_2824.PathsCNF

open PEqualNP.ProofComplexity PEqualNP.Search
open Walk

private theorem split_pins {e : ℕ} (ls : List (Arc e)) (k : ℕ) (ok : k ≤ pinCount ls) :
    ∃ pre post, ls=pre++post ∧ pinCount pre=k := by
  induction ls generalizing k with
  | nil =>
    have eq : k=0 := by simpa [pinCount] using ok
    subst k
    exact ⟨[],[],rfl,rfl⟩
  | cons a ls ih =>
    cases k with
    | zero => exact ⟨[],a::ls,rfl,rfl⟩
    | succ k =>
      cases a with
      | inl p =>
        have bound : k+1 ≤ pinCount ls := by simpa only [pinCount_plain_cons] using ok
        obtain ⟨l,r,hr,hn⟩ := ih (k+1) bound
        exact ⟨.inl p::l,r,by simp [hr],by simpa only [pinCount_plain_cons] using hn⟩
      | inr p =>
        have bound : k ≤ pinCount ls := by
          rw [pinCount_pin_cons] at ok
          omega
        obtain ⟨l,r,hr,hn⟩ := ih k bound
        exact ⟨.inr p::l,r,by simp [hr],by simpa only [pinCount_pin_cons] using congrArg Nat.succ hn⟩

private theorem balanced {e : ℕ} (ls : List (Arc e)) (k : ℕ) (ok : pinCount ls ≤ k+k) :
    ∃ pre post, ls=pre++post ∧ pinCount pre≤k ∧ pinCount post≤k := by
  obtain ⟨l,r,hr,hn⟩ := split_pins ls (min k (pinCount ls)) (min_le_right _ _)
  refine ⟨l,r,hr,hn.trans_le (min_le_left _ _),?_⟩
  have sum := pinCount_append l r
  rw [←hr,hn] at sum
  omega

theorem path_weight_ok {n e : ℕ} {ls : List (Arc e)} (size : ls.length≤n) :
    WeightOK n (weight ls) := by
  have w := weight_bounds ls
  unfold WeightOK
  omega

private theorem small_piece {n e : ℕ} {u v : Fin e→Fin n} {P : Finset (Pin e)}
    {x y : Fin n} {ls : List (Arc e)} (walk : Path u v P x y ls)
    (size : ls.length≤n) (one : pinCount ls≤1) :
    ∃ tag, let p : Piece n e := ((x,y,fromWeight n (weight ls)),tag)
      allowed u v p ∧ Assumes (· ∈ Known 0 (formula u v) P) (token p) := by
  let p : Position n := (x,y,fromWeight n (weight ls))
  have val : weight ls=value p.2.2 := (value_from (path_weight_ok size)).symm
  let L := ls.filterMap arcPin
  have listBound : L.length ≤ 1 := one
  have contains (q : Pin e) (hq : Sum.inr q ∈ ls) : q∈L := by
    exact List.mem_filterMap.mpr ⟨.inr q,hq,rfl⟩
  cases hl : L with
  | nil =>
    refine ⟨none,?_,assumes_none _⟩
    refine ⟨ls, path_restrict walk (fun a ha => ?_),val⟩
    cases a with
    | inl q => exact mem_base _ q
    | inr q => have bad := contains q ha; rw [hl] at bad; simp at bad
  | cons q rest =>
    have nil : rest=[] := by
      rw [hl,List.length_cons] at listBound
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst rest
    have qmem : q∈P := by
      have found : q∈L := by simp [hl]
      have found' : q∈pinsUsed ls := List.mem_toFinset.mpr found
      exact (mem_pin P q).mp (path_mem walk (mem_pinsUsed.mp found'))
    refine ⟨some (some q),?_,(assumes_some).mpr (seed_known 0 qmem)⟩
    refine ⟨ls,path_restrict walk (fun a ha => ?_),val⟩
    cases a with
    | inl p => exact mem_base _ p
    | inr p =>
      have e := contains p ha
      rw [hl,List.mem_singleton] at e
      exact (mem_pin _ p).mpr (Finset.mem_singleton.mpr e)

set_option maxHeartbeats 1000000 in
theorem piece_known {n e : ℕ} {u v : Fin e→Fin n} {P : Finset (Pin e)} (d : ℕ) :
    ∀ {x y : Fin n} {ls : List (Arc e)}, Path u v P x y ls →
      ls.length≤n → pinCount ls≤2^d →
      ∃ tag, let p : Piece n e := ((x,y,fromWeight n (weight ls)),tag)
        allowed u v p ∧ Assumes (· ∈ Known d (formula u v) P) (token p) := by
  induction d with
  | zero =>
    intro x y ls path size count
    exact small_piece path size count
  | succ d ih =>
    intro x y ls path size count
    rw [pow_succ,Nat.mul_two] at count
    obtain ⟨l,r,eq,cl,cr⟩ := balanced ls (2^d) count
    rw [eq] at path size
    have llen : l.length≤n := by simp only [List.length_append] at size; omega
    have rlen : r.length≤n := by simp only [List.length_append] at size; omega
    obtain ⟨mid,left,right⟩ := path_split path
    obtain ⟨tag1,ok1,h1⟩ := ih left llen cl
    obtain ⟨tag2,ok2,h2⟩ := ih right rlen cr
    let t : MergeKey n e :=
      (((x,mid,fromWeight n (weight l)),tag1),((mid,y,fromWeight n (weight r)),tag2))
    have total : value t.1.1.2.2+value t.2.1.2.2=weight ls := by
      change value (fromWeight n (weight l))+value (fromWeight n (weight r))=weight ls
      rw [value_from (path_weight_ok llen),value_from (path_weight_ok rlen),eq,weight_append]
    have ok : MergeOK u v t := by
      refine ⟨ok1,ok2,rfl,?_⟩
      rw [total,eq]
      exact path_weight_ok size
    have head : mergeAt t=(x,y,fromWeight n (weight ls)) := by
      unfold mergeAt
      rw [total]
    have unit := horn_fires (contains_merge ok) (p:=token t.1) (q:=token t.2) h1 h2
    rw [head] at unit
    refine ⟨some none,trivial,assumes_some.mpr ?_⟩
    rw [known_succ]
    exact unit

theorem force_path {n e d : ℕ} {u v : Fin e→Fin n} {P : Finset (Pin e)}
    {p : Pin e} {ls : List (Arc e)} (rounds : 1≤d)
    (walk : Path u v P (dst u v (.inr p)) (src u v (.inr p)) ls)
    (size : ls.length≤n) (count : pinCount ls≤2^d) (negative : weight ls≤-1) :
    visible (negLit p) ∈ Known d (formula u v) P := by
  cases d with
  | zero => omega
  | succ d =>
    rw [pow_succ,Nat.mul_two] at count
    obtain ⟨l,r,eq,cl,cr⟩ := balanced ls (2^d) count
    rw [eq] at walk size negative
    have llen : l.length≤n := by simp only [List.length_append] at size; omega
    have rlen : r.length≤n := by simp only [List.length_append] at size; omega
    obtain ⟨mid,left,right⟩ := path_split walk
    obtain ⟨tag1,ok1,h1⟩ := piece_known d left llen cl
    obtain ⟨tag2,ok2,h2⟩ := piece_known d right rlen cr
    let t : ForceKey n e := (p,mid,fromWeight n (weight l),fromWeight n (weight r),tag1,tag2)
    have ok : ForceOK u v t := by
      refine ⟨ok1,ok2,?_⟩
      change value (fromWeight n (weight l))+value (fromWeight n (weight r))≤-1
      rw [value_from (path_weight_ok llen),value_from (path_weight_ok rlen),←weight_append]
      exact negative
    rw [known_succ]
    exact horn_fires (contains_force ok) h1 h2

end PEqualNP.Outside.L_lib_2824.PathsCNF

namespace PEqualNP.Outside.L_lib_2824.PathsCNF

open PEqualNP.ProofComplexity PEqualNP.Search
open Walk

def allPins {e : ℕ} (a : Fin e → Bool) : Finset (Pin e) :=
  Finset.univ.image (fun j => (j,a j))

theorem mem_allPins {e : ℕ} (a : Fin e → Bool) (p : Pin e) : p∈allPins a ↔ a p.1=p.2 := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    rfl
  · intro h
    exact Finset.mem_image.mpr ⟨p.1,Finset.mem_univ _,Prod.ext rfl h⟩

theorem allPins_fit {e : ℕ} (a : Fin e → Bool) : Fits (allPins a) a :=
  fun p hp => (mem_allPins a p).mp hp

theorem allPins_unique {e : ℕ} {a b : Fin e → Bool} (fit : Fits (allPins a) b) : b=a := by
  funext j
  exact fit (j,a j) ((mem_allPins a _).mpr rfl)

noncomputable def auxAssign {n e : ℕ} (u v : Fin e → Fin n) (a : Fin e → Bool)
    (i : Fin (auxCount n)) : Bool := by
  classical
  exact decide (Reach u v (allPins a) ((address n).symm i))

theorem aux_true {n e : ℕ} (u v : Fin e → Fin n) (a : Fin e → Bool) (p : Position n) :
    Held (Sum.elim a (auxAssign u v a)) (auxiliary p) ↔ Reach u v (allPins a) p := by
  change auxAssign u v a (address n p) = true ↔ _
  simp [auxAssign]

theorem piece_sound {n e : ℕ} {u v : Fin e → Fin n} {a : Fin e → Bool} {p : Piece n e}
    (existsPath : allowed u v p)
    (input : Assumes (Held (Sum.elim a (auxAssign u v a))) (token p)) :
    Reach u v (allPins a) p.1 := by
  obtain ⟨desc,tag⟩ := p
  cases tag with
  | none =>
    obtain ⟨ls,path,wt⟩ := existsPath
    exact ⟨ls,path_mono path (Finset.empty_subset _),wt⟩
  | some tag =>
    cases tag with
    | none => exact (aux_true u v a desc).mp (input _ rfl)
    | some p =>
      obtain ⟨ls,path,wt⟩ := existsPath
      have h : a p.1=p.2 := input _ rfl
      exact ⟨ls,path_mono path (Finset.singleton_subset_iff.mpr ((mem_allPins a p).mpr h)),wt⟩

private theorem merge_sound {n e : ℕ} {u v : Fin e → Fin n} (a : Fin e → Bool)
    {t : MergeKey n e} (ok : MergeOK u v t) :
    ClauseSat (Sum.elim a (auxAssign u v a)) (mergeClause t) := by
  apply (horn_sat ..).mpr
  intro first second
  obtain ⟨l,lp,lw⟩ := piece_sound ok.1 first
  obtain ⟨r,rp,rwgt⟩ := piece_sound ok.2.1 second
  have eq := ok.2.2.1
  show Held (Sum.elim a (auxAssign u v a)) (auxiliary (mergeAt t))
  apply (aux_true u v a _).mpr
  refine ⟨l++r,path_append lp (eq.symm ▸ rp),?_⟩
  change weight (l++r)=value (fromWeight n (value t.1.1.2.2+value t.2.1.2.2))
  rw [weight_append,lw,rwgt,value_from ok.2.2.2]

private theorem force_sound {n e : ℕ} {u v : Fin e → Fin n} {a : Fin e → Bool}
    (model : Realizes u v a) {t : ForceKey n e} (ok : ForceOK u v t) :
    ClauseSat (Sum.elim a (auxAssign u v a)) (forceClause u v t) := by
  apply (horn_sat ..).mpr
  intro first second
  obtain ⟨l,lp,lw⟩ := piece_sound ok.1 first
  obtain ⟨r,rp,rwgt⟩ := piece_sound ok.2.1 second
  have path : Path u v (allPins a) (dst u v (.inr t.1)) (src u v (.inr t.1)) (l++r) :=
    path_append lp rp
  obtain ⟨h,hSpec,bounds⟩ := realized_path_bound model (allPins_fit a)
  have bnd := bounds _ _ _ path
  rw [weight_append,lw,rwgt] at bnd
  have dist : h (src u v (.inr t.1))-h (dst u v (.inr t.1))≤-1 :=
    bnd.trans ok.2.2
  change a t.1.1 = !t.1.2
  generalize t.1 = p at dist ⊢
  obtain ⟨j,b⟩ := p
  have delta := hSpec j
  cases b <;> cases eq : a j <;> simp [src,dst,arcLabel,eq] at dist delta ⊢ <;> omega

theorem model_satisfies {n e : ℕ} {u v : Fin e → Fin n} {a : Fin e → Bool}
    (model : Realizes u v a) : Satisfies (Sum.elim a (auxAssign u v a)) (↑(formula u v) : Set _) := by
  classical
  intro D hd
  rcases Finset.mem_union.mp hd with h | h
  · rcases Finset.mem_union.mp h with merge | force
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp merge
      exact merge_sound a (Finset.mem_filter.mp ht).2
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp force
      exact force_sound model (Finset.mem_filter.mp ht).2
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    refine ⟨visible (j,a j),?_,rfl⟩
    cases e : a j
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · exact Finset.mem_insert_self _ _

theorem no_conflict {n e d : ℕ} {u v : Fin e → Fin n} {a : Fin e → Bool} {aux : Fin (auxCount n) → Bool}
    {P : Finset (Pin e)} {D : Clause (Wire n e)} (sat : Satisfies (Sum.elim a aux) (↑(formula u v) : Set _))
    (fit : Fits P a) (inF : D∈formula u v) (bad : ∀ l∈D, negLit l ∈ Known d (formula u v) P) : False := by
  obtain ⟨p,hp,satisfied⟩ := sat D inF
  exact (neg_held _ p).mp (known_sound sat fit d _ (bad _ hp)) satisfied

end PEqualNP.Outside.L_lib_2824.PathsCNF

namespace PEqualNP.Outside.L_lib_2824.PathsCNF

open PEqualNP.ProofComplexity PEqualNP.Search
open Walk

private theorem exists_realized {n e : ℕ} {u v : Fin e → Fin n} {side : Fin n → Bool}
    (bip : ∀ j, side (u j) ≠ side (v j)) : ∃ a, Realizes u v a := by
  refine ⟨fun j => side (v j),fun i => if side i then 1 else 0,?_⟩
  intro j
  have crossing := bip j
  cases hu : side (u j) <;> cases hv : side (v j) <;> simp [hu,hv] at crossing ⊢

theorem core_derives {n e d : ℕ} {u v : Fin e → Fin n} {side : Fin n → Bool}
    (bip : ∀ j, side (u j) ≠ side (v j)) (rounds : 1≤d)
    {P Q : Finset (Pin e)} {p : Pin e} (core : Core (Realizes u v) Q) (hp : p∈Q)
    (sub : Q.erase p⊆P) (size : Q.card≤2^d+1) :
    visible (negLit p) ∈ Known d (formula u v) P := by
  obtain ⟨ls,path,weight,len,count⟩ := core_conflict_path bip core hp
  exact force_path rounds (path_mono path sub) (by omega) (by omega) weight

theorem unsat_conflicts {n e d : ℕ} {u v : Fin e → Fin n} {side : Fin n → Bool}
    (bip : ∀ j, side (u j) ≠ side (v j)) (rounds : 1≤d)
    (small : ∀ Q, Core (Realizes u v) Q → Q.card≤2^d+1)
    {P : Finset (Pin e)} (fit : ∃ a, Fits P a) (unsat : ¬ Extendable u v P) :
    ∃ D∈formula u v, ∀ l∈D, negLit l ∈ Known d (formula u v) P := by
  classical
  obtain ⟨Q,sub,core⟩ := unsat_has_core (Realizes u v) fit unsat
  have occupied : Q.Nonempty := by
    by_contra no
    have empty := Finset.not_nonempty_iff_eq_empty.mp no
    obtain ⟨a,ra⟩ := exists_realized bip
    exact core.2.1 ⟨a,ra,by simp [Fits,empty]⟩
  obtain ⟨p,hp⟩ := occupied
  have pos : visible p ∈ Known d (formula u v) P := seed_known d (sub hp)
  have neg : visible (negLit p) ∈ Known d (formula u v) P :=
    core_derives bip rounds core hp ((Finset.erase_subset _ _).trans sub) (small _ core)
  refine ⟨tautClause p.1,contains_taut u v p.1,?_⟩
  have both : (tautClause p.1 : Clause (Wire n e)) = {visible p,visible (negLit p)} := by
    obtain ⟨j,b⟩ := p
    cases b <;> simp [tautClause,negLit,Finset.pair_comm]
  intro l hl
  rw [both] at hl
  rcases Finset.mem_insert.mp hl with rfl | last
  · exact neg
  · have eq := Finset.mem_singleton.mp last
    subst l
    change visible (negLit (negLit p)) ∈ _
    rwa [neg_neg]

theorem enc_of_cores {n e d : ℕ} {u v : Fin e → Fin n} {side : Fin n → Bool}
    (bip : ∀ j, side (u j) ≠ side (v j)) (rounds : 1≤d)
    (small : ∀ Q, Core (Realizes u v) Q → Q.card≤2^d+1) :
    Enc (Realizes u v) d (auxCount n) (formula u v) := by
  refine ⟨formula_width u v,?_,?_⟩
  · intro a
    constructor
    · intro model
      exact ⟨auxAssign u v a,model_satisfies model⟩
    · rintro ⟨aux,sat⟩
      by_contra no
      have unsat : ¬ Extendable u v (allPins a) := by
        rintro ⟨b,rb,fit⟩
        exact no (allPins_unique fit ▸ rb)
      obtain ⟨D,inF,bad⟩ :=
        unsat_conflicts bip rounds small ⟨a,allPins_fit a⟩ unsat
      exact no_conflict sat (allPins_fit a) inF bad
  · intro P fits
    refine ⟨⟨unsat_conflicts bip rounds small fits,?_⟩,?_⟩
    · rintro ⟨D,inF,bad⟩ ⟨a,model,fit⟩
      exact no_conflict (model_satisfies model) fit inF bad
    · intro complete j b
      constructor
      · intro forced
        rcases forced_has_core (Realizes u v) complete j b forced with hp | ⟨Q,core,hQ,sub⟩
        · exact seed_known d hp
        · have result := core_derives bip rounds core hQ sub (small _ core)
          simpa [visible,negLit] using result
      · intro seen a model fit
        exact known_sound (model_satisfies model) fit d _ seen

end PEqualNP.Outside.L_lib_2824.PathsCNF

namespace PEqualNP.Outside.L_lib_2824.PathsCNF

open PEqualNP.ProofComplexity

private theorem card_merging {n e : ℕ} (u v : Fin e→Fin n) :
    (merging u v).card ≤ Fintype.card (MergeKey n e) := by
  classical
  unfold merging
  calc
    _  ≤  (Finset.univ.filter (MergeOK u v)).card := Finset.card_image_le
    _  ≤  (Finset.univ : Finset (MergeKey n e)).card := Finset.card_filter_le _ _
    _ = _ := Finset.card_univ

private theorem card_forcing {n e : ℕ} (u v : Fin e→Fin n) :
    (forcing u v).card ≤ Fintype.card (ForceKey n e) := by
  classical
  unfold forcing
  calc
    _  ≤  (Finset.univ.filter (ForceOK u v)).card := Finset.card_image_le
    _  ≤  (Finset.univ : Finset (ForceKey n e)).card := Finset.card_filter_le _ _
    _ = _ := Finset.card_univ

private theorem card_taut (n e : ℕ) : (tautologies n e).card ≤ e :=
  (Finset.card_image_le (s:=Finset.univ) (f:=tautClause (n:=n))).trans_eq (by simp)

theorem formula_budget {n e : ℕ} (u v : Fin e→Fin n) (d : ℕ) :
    auxCount n + (∑ D∈formula u v,D.card)  ≤  (d+1)*(32*(n+e+1))^8 := by
  let s := n+e+1
  have sPos : 1 ≤ s := by dsimp [s]; omega
  have nLe : n ≤ s := by dsimp [s]; omega
  have eLe : e ≤ s := by dsimp [s]; omega
  have wgt : Fintype.card (Wgt n) ≤ 2*s := by simp only [Wgt,Fintype.card_fin,s]; omega
  have tag : Fintype.card (Tag e) ≤ 2*s := by
    simp only [Tag,Walk.Pin,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,s]
    omega
  have posEq : Fintype.card (Position n)=auxCount n := by
    simp [Position,Wgt,auxCount,Fintype.card_prod]
  have aux : auxCount n ≤ 2*s^3 := by
    change n*(n*(2*n+1)) ≤ _
    have width : 2*n+1 ≤ 2*s := by simpa only [Wgt,Fintype.card_fin] using wgt
    calc
      _  ≤  s*(s*(2*s)) := Nat.mul_le_mul nLe (Nat.mul_le_mul nLe width)
      _ = _ := by generalize s = t; ring
  have piece : Fintype.card (Piece n e) ≤ 4*s^4 := by
    rw [show Fintype.card (Piece n e)=Fintype.card (Position n)*Fintype.card (Tag e) from Fintype.card_prod _ _,posEq]
    calc
      _  ≤  (2*s^3)*(2*s) := Nat.mul_le_mul aux tag
      _ = _ := by generalize s = t; ring
  have merges : Fintype.card (MergeKey n e) ≤ 16*s^8 := by
    rw [show Fintype.card (MergeKey n e)=Fintype.card (Piece n e)*Fintype.card (Piece n e) from Fintype.card_prod _ _]
    calc
      _  ≤  (4*s^4)*(4*s^4) := Nat.mul_le_mul piece piece
      _ = _ := by generalize s = t; ring
  have forceEq : Fintype.card (ForceKey n e) =
      (2*e)*(n*(Fintype.card (Wgt n)*(Fintype.card (Wgt n)*
        (Fintype.card (Tag e)*Fintype.card (Tag e))))) := by
    simp only [ForceKey,Walk.Pin,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm e 2]
  have forces : Fintype.card (ForceKey n e) ≤ 32*s^6 := by
    rw [forceEq]
    have pin : 2*e ≤ 2*s := Nat.mul_le_mul_left 2 eLe
    calc
      _  ≤  (2*s)*(s*((2*s)*((2*s)*((2*s)*(2*s))))) :=
        Nat.mul_le_mul pin (Nat.mul_le_mul nLe
          (Nat.mul_le_mul wgt (Nat.mul_le_mul wgt (Nat.mul_le_mul tag tag))))
      _ = _ := by generalize s = t; ring
  have fSize : (formula u v).card  ≤  16*s^8+32*s^6+s := by
    unfold formula
    calc
      _  ≤  ((merging u v ∪ forcing u v).card)+(tautologies n e).card := Finset.card_union_le _ _
      _  ≤  ((merging u v).card+(forcing u v).card)+(tautologies n e).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _  ≤  _ := Nat.add_le_add (Nat.add_le_add ((card_merging u v).trans merges) ((card_forcing u v).trans forces))
        ((card_taut n e).trans eLe)
  have width : (∑ D∈formula u v,D.card) ≤ 3*(formula u v).card := by
    calc
      _  ≤  ∑ _D∈formula u v,3 := Finset.sum_le_sum (formula_width u v)
      _ = _ := by simp [Nat.mul_comm]
  have powers {i j : ℕ} (lt : i ≤ j) : s^i ≤ s^j := Nat.pow_le_pow_right sPos lt
  have one : s ≤ s^8 := by simpa only [pow_one] using powers (by decide : 1 ≤ 8)
  have cube := powers (by decide : 3 ≤ 8)
  have six := powers (by decide : 6 ≤ 8)
  change auxCount n + (∑ D∈formula u v,D.card)  ≤  (d+1)*(32*s)^8
  calc
    _  ≤  150*s^8 := by omega
    _  ≤  (32*s)^8 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (by decide)
    _  ≤  (d+1)*(32*s)^8 := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((32*s)^8) (Nat.succ_le_succ (Nat.zero_le d))

end PEqualNP.Outside.L_lib_2824.PathsCNF

namespace PEqualNP.Outside.L_lib_2824.Lower

open PEqualNP.ProofComplexity PEqualNP.Search

variable {V W : Type}

def Fits (P : Finset (Literal V)) (a : V→Bool) : Prop := ∀ p∈P, a p.1=p.2

def Core [DecidableEq V] (R : (V→Bool)→Prop) (P : Finset (Literal V)) : Prop :=
  (∃ a, Fits P a) ∧ (¬∃ a, R a ∧ Fits P a) ∧
    ∀ l∈P, ∃ a, R a ∧ Fits (P.erase l) a

def Seed (P : Finset (Literal V)) : Set (Literal (Sum V W)) :=
  {l | ∃ pin∈P, l=(Sum.inl pin.1,pin.2)}

def Step (F : Finset (Clause (Sum V W))) (S : Set (Literal (Sum V W))) :
    Set (Literal (Sum V W)) :=
  S ∪ {l | ∃ D∈F, l∈D ∧ ∀ other∈D, other≠l → negLit other∈S}

def Known (F : Finset (Clause (Sum V W))) (d : ℕ) (P : Finset (Literal V)) :
    Set (Literal (Sum V W)) :=
  (Step F)^[d] (Seed P)

theorem step_mono (F : Finset (Clause (Sum V W))) : Monotone (Step F) := by
  intro S T sub l known
  rcases known with old|⟨D,mem,found,others⟩
  · exact Or.inl (sub old)
  · exact Or.inr ⟨D,mem,found,fun j hj ne => sub (others j hj ne)⟩

theorem known_mono (F : Finset (Clause (Sum V W))) (d : ℕ)
    {P Q : Finset (Literal V)} (sub : P⊆Q) : Known F d P⊆Known F d Q := by
  apply (step_mono F).iterate
  intro l known
  obtain ⟨p,hp,e⟩ := known
  exact ⟨p,sub hp,e⟩

theorem known_succ (F : Finset (Clause (Sum V W))) (d : ℕ) (P : Finset (Literal V)) :
    Known F (d+1) P=Step F (Known F d P) := by
  exact Function.iterate_succ_apply' _ _ _

theorem smallSupport (F : Finset (Clause (Sum V W))) (small : ∀ D∈F,D.card≤3) (d : ℕ) :
    ∀ (P : Finset (Literal V)) (l : Literal (Sum V W)), l∈Known F d P →
      ∃ Q : Finset (Literal V), Q⊆P ∧ Q.card≤2^d ∧ l∈Known F d Q := by
  classical
  induction d with
  | zero =>
    intro P l h
    obtain ⟨p,mem,rfl⟩ := h
    exact ⟨{p},Finset.singleton_subset_iff.mpr mem,by simp,
      ⟨p,Finset.mem_singleton_self _,rfl⟩⟩
  | succ d ih =>
    intro P l h
    rw [known_succ] at h
    rcases h with old|⟨D,mem,hit,ready⟩
    · obtain ⟨Q,sub,card,holds⟩ := ih P l old
      exact ⟨Q,sub,card.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),
        by rw [known_succ]; exact Or.inl holds⟩
    · have witnesses (o : Literal (Sum V W)) (ho : o∈D.erase l) :=
        ih P (negLit o) (ready o (Finset.mem_of_mem_erase ho) (Finset.ne_of_mem_erase ho))
      choose Q sub card holds using witnesses
      let sets : (D.erase l) → Finset (Literal V) := fun o => Q o.val o.property
      let combined : Finset (Literal V) := (D.erase l).attach.biUnion sets
      have subset : combined⊆P := by
        intro p hp
        obtain ⟨o,_,joined⟩ := Finset.mem_biUnion.mp hp
        exact sub o.val o.property joined
      have factor : (D.erase l).card≤2 := by
        have a := small D mem
        rw [Finset.card_erase_of_mem hit]
        omega
      have each : ∀ o∈(D.erase l).attach,(sets o).card≤2^d :=
        fun o _ => card o.val o.property
      have amount : combined.card≤2^(d+1) := by
        calc
          _ ≤ ∑ o∈(D.erase l).attach,(sets o).card := Finset.card_biUnion_le
          _ ≤ ∑ _o∈(D.erase l).attach,2^d := Finset.sum_le_sum each
          _ = (D.erase l).card*2^d := by simp
          _ ≤ 2*2^d := Nat.mul_le_mul_right _ factor
          _ = _ := by rw [pow_succ,Nat.mul_comm]
      refine ⟨combined,subset,amount,?_⟩
      rw [known_succ]
      refine Or.inr ⟨D,mem,hit,?_⟩
      intro o ho ne
      let p : (D.erase l) := ⟨o,Finset.mem_erase.mpr ⟨ne,ho⟩⟩
      have less : sets p ⊆ combined := by
        intro z hz
        exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_attach _ _,hz⟩
      exact known_mono F d less (holds p.val p.property)

private theorem complement_of_ne (a b : Bool) (ne : a≠b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem ne_complement (b : Bool) : b ≠ !b := by cases b <;> decide

theorem lower [DecidableEq V] {R : (V→Bool)→Prop} (F : Finset (Clause (Sum V W))) (d : ℕ)
    (small : ∀ D∈F,D.card≤3)
    (propagate : ∀ (P : Finset (Literal V)), (∃ a,R a ∧ Fits P a) →
      ∀ v : V, ∀ b : Bool, (∀ a,R a → Fits P a → a v=b) ↔ (Sum.inl v,b)∈Known F d P)
    (P : Finset (Literal V)) (core : Core R P) : P.card≤2^d+1 := by
  classical
  by_cases empty : P=∅
  · simp [empty]
  obtain ⟨l,inP⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have remainder := core.2.2 l inP
  have opposite (a : V→Bool) (valid : R a) (fits : Fits (P.erase l) a) : a l.1 = !l.2 := by
    have notSame : a l.1≠l.2 := by
      intro same
      apply core.2.1
      refine ⟨a,valid,?_⟩
      intro p hp
      by_cases eq : p=l
      · simpa only [eq] using same
      · exact fits p (Finset.mem_erase.mpr ⟨eq,hp⟩)
    exact complement_of_ne _ _ notSame
  have derived := (propagate (P.erase l) remainder l.1 (!l.2)).mp opposite
  obtain ⟨Q,sub,amount,known⟩ := smallSupport F small d (P.erase l) (Sum.inl l.1,!l.2) derived
  have fitsMono {a : V→Bool} {A B : Finset (Literal V)} (inside : A⊆B) (fit : Fits B a) :
      Fits A a := fun p hp => fit p (inside hp)
  obtain ⟨a,valid,fit⟩ := remainder
  have Qsat : ∃ x,R x ∧ Fits Q x := ⟨a,valid,fitsMono sub fit⟩
  have forced := (propagate Q Qsat l.1 (!l.2)).mpr known
  have all : P⊆insert l Q := by
    intro p hp
    by_cases isL : p=l
    · exact Finset.mem_insert.mpr (Or.inl isL)
    by_contra outside
    have absent : p∉Q := fun mem => outside (Finset.mem_insert.mpr (Or.inr mem))
    have placed : Q⊆P.erase p := by
      intro q hq
      have diff : q≠p := fun e => absent (e ▸ hq)
      exact Finset.mem_erase.mpr ⟨diff,Finset.mem_of_mem_erase (sub hq)⟩
    obtain ⟨x,r,remaining⟩ := core.2.2 p hp
    have same := remaining l (Finset.mem_erase.mpr ⟨Ne.symm isL,inP⟩)
    have different := forced x r (fitsMono placed remaining)
    exact ne_complement l.2 (same.symm.trans different)
  exact (Finset.card_le_card all).trans ((Finset.card_insert_le _ _).trans (by omega))

end PEqualNP.Outside.L_lib_2824.Lower

open PEqualNP.Outside in
set_option maxHeartbeats 550000 in
theorem PEqualNP.Outside.L_lib_2824 : (∀ n e d : Nat, 1 ≤ n → 1 ≤ d →
  let V := Fin e
  ∀ (u v : V → Fin n) (side : Fin n → Bool), (∀ j, side (u j) ≠ side (v j)) →
  let R := fun (x : V → Bool) => ∃ h : Fin n → Int,
    ∀ j, h (v j) - h (u j) = (if x j then 1 else -1)
  let Pin := PEqualNP.ProofComplexity.Literal V
  let fits := fun (pins : Finset Pin) (a : V → Bool) =>
    ∀ l ∈ pins, a l.1 = l.2
  let core := fun P : Finset Pin =>
    (∃ x, fits P x) ∧ (¬ ∃ x, R x ∧ fits P x) ∧
    ∀ l ∈ P, ∃ x, R x ∧ fits (P.erase l) x
  let enc := fun (rounds m : ℕ)
      (F : Finset (PEqualNP.ProofComplexity.Clause (Sum V (Fin m)))) =>
    let step := fun S : Set (PEqualNP.ProofComplexity.Literal (Sum V (Fin m))) =>
      S ∪ {l | ∃ D ∈ F, l ∈ D ∧ ∀ other ∈ D, other ≠ l →
        PEqualNP.Search.negLit other ∈ S}
    (∀ D ∈ F, D.card ≤ 3) ∧
    (∀ a : V → Bool, R a ↔ ∃ aux : Fin m → Bool,
      PEqualNP.ProofComplexity.Satisfies (Sum.elim a aux) (↑F : Set _)) ∧
    ∀ P : Finset Pin, (∃ a, fits P a) →
      let seed : Set (PEqualNP.ProofComplexity.Literal (Sum V (Fin m))) :=
        {l | ∃ pin ∈ P, l = (Sum.inl pin.1, pin.2)}
      let known := (step^[rounds]) seed
      ((¬ ∃ a, R a ∧ fits P a) ↔
        ∃ D ∈ F, ∀ l ∈ D, PEqualNP.Search.negLit l ∈ known) ∧
      ((∃ a, R a ∧ fits P a) → ∀ v : V, ∀ b : Bool,
        (∀ a, R a → fits P a → a v = b) ↔ (Sum.inl v, b) ∈ known)
  (∀ P, core P → P.card ≤ 2^d+1) ↔
    ∃ m F, enc d m F ∧ m + (∑ D ∈ F, D.card) ≤ (d+1)*(32*(n+e+1))^8) := by
  intro n e d _positive rounds V u v side crossing R Pin fits core enc
  change (∀ P, L_lib_2824.Core (L_lib_2824.Walk.Realizes u v) P → P.card≤2^d+1) ↔
    ∃ m F, L_lib_2824.Enc (L_lib_2824.Walk.Realizes u v) d m F ∧
      m+(∑ D∈F,D.card)≤(d+1)*(32*(n+e+1))^8
  constructor
  · intro small
    exact ⟨L_lib_2824.PathsCNF.auxCount n,L_lib_2824.PathsCNF.formula u v,
      L_lib_2824.PathsCNF.enc_of_cores crossing rounds small,L_lib_2824.PathsCNF.formula_budget u v d⟩
  · rintro ⟨m,F,valid,_budget⟩ P minimal
    refine L_lib_2824.Lower.lower F d valid.1 ?_ P minimal
    intro Q possible
    have fitsQ : ∃ a, L_lib_2824.Fits Q a := possible.imp (fun _ h => h.2)
    exact (valid.2.2 Q fitsQ).2 possible
