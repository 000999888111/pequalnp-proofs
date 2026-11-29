import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2396_aux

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

lemma isWalk_split {x z : V} {es₁ es₂ : List ι}
    (h : IsWalk E srcE dstE x z (es₁ ++ es₂)) :
    ∃ y, IsWalk E srcE dstE x y es₁ ∧ IsWalk E srcE dstE y z es₂ := by
  induction es₁ generalizing x with
  | nil => exact ⟨x, rfl, h⟩
  | cons e es ih =>
    rcases h with ⟨he, hs, hrest⟩
    obtain ⟨y, h1, h2⟩ := ih hrest
    exact ⟨y, ⟨he, hs, h1⟩, h2⟩

lemma walkWt_append (es₁ es₂ : List ι) :
    walkWt wtE (es₁ ++ es₂) = walkWt wtE es₁ + walkWt wtE es₂ := by
  simp [walkWt]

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
      · simp only [hEq, List.nil_append, List.length_cons, List.length_append]; omega
      · simp only [hEq, List.nil_append, List.length_cons, List.length_append]; omega
    · have hnd_rest : ¬ (rest.map srcE).Nodup := fun h => hnd hmem h
      obtain ⟨p₁, c, p₂, hEq, hcne, ⟨z, hzc⟩, hrest', hclen, hplen⟩ := ih hrest hnd_rest
      refine ⟨a :: p₁, c, p₂, by simp [hEq], hcne, ⟨z, hzc⟩, ⟨ha, hsa, hrest'⟩, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [List.cons_append, List.length_cons] at hplen ⊢; omega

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

lemma bfDist_step_le (k : ℕ) (v : V) :
    bfDist E srcE dstE wtE (k + 1) v ≤ bfDist E srcE dstE wtE k v := by
  exact Finset.min'_le _ _ (Finset.mem_insert_self (bfDist E srcE dstE wtE k v) _)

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

section ReadingWalks

variable {r N : ℕ} (src dst : Fin r → Fin N)

def rStart (p : Fin r × Bool) : Fin N :=
  if p.2 then src p.1 else dst p.1

def rEnd (p : Fin r × Bool) : Fin N :=
  if p.2 then dst p.1 else src p.1

def IsRWalk : Fin N → Fin N → List (Fin r × Bool) → Prop
  | u, v, [] => u = v
  | u, v, p :: ps => rStart src dst p = u ∧ IsRWalk (rEnd src dst p) v ps

lemma isRWalk_append {u v w : Fin N} {ps₁ ps₂ : List (Fin r × Bool)}
    (h1 : IsRWalk src dst u v ps₁) (h2 : IsRWalk src dst v w ps₂) :
    IsRWalk src dst u w (ps₁ ++ ps₂) := by
  induction ps₁ generalizing u with
  | nil =>
    simp only [IsRWalk] at h1
    subst h1
    exact h2
  | cons p ps ih =>
    exact ⟨h1.1, ih h1.2⟩

lemma isRWalk_rev {u v : Fin N} {ps : List (Fin r × Bool)}
    (h : IsRWalk src dst u v ps) :
    IsRWalk src dst v u (ps.reverse.map (fun p => (p.1, !p.2))) := by
  induction ps generalizing u with
  | nil =>
    simp only [IsRWalk] at h
    subst h
    simp [IsRWalk]
  | cons p ps ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton]
    apply isRWalk_append src dst (ih h.2)
    rcases p with ⟨a, b⟩
    have h1 := h.1
    cases b
    · simp only [rStart, Bool.false_eq_true, ↓reduceIte] at h1
      simp [IsRWalk, rStart, rEnd, h1]
    · simp only [rStart, ↓reduceIte] at h1
      simp [IsRWalk, rStart, rEnd, h1]

lemma eqvGen_imp_exists_rWalk {u v : Fin N}
    (h : Relation.EqvGen (fun x y => ∃ a : Fin r, src a = x ∧ dst a = y) u v) :
    ∃ ps, IsRWalk src dst u v ps := by
  induction h with
  | rel x y hxy =>
    obtain ⟨a, ha1, ha2⟩ := hxy
    exact ⟨[(a, true)], by simp [IsRWalk, rStart, ha1], by simp [IsRWalk, rEnd, ha2]⟩
  | refl x => exact ⟨[], rfl⟩
  | symm x y _ ih =>
    obtain ⟨ps, hps⟩ := ih
    exact ⟨_, isRWalk_rev src dst hps⟩
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨ps1, h1⟩ := ih1
    obtain ⟨ps2, h2⟩ := ih2
    exact ⟨ps1 ++ ps2, isRWalk_append src dst h1 h2⟩

lemma rWalk_split_vertex {u v z : Fin N} {ps : List (Fin r × Bool)}
    (hw : IsRWalk src dst u v ps) (hz : z ∈ ps.map (rEnd src dst)) :
    ∃ p₁ p₂, ps = p₁ ++ p₂ ∧ p₁ ≠ [] ∧ IsRWalk src dst u z p₁ ∧ IsRWalk src dst z v p₂ := by
  induction ps generalizing u with
  | nil => simp at hz
  | cons a rest ih =>
    rcases hw with ⟨ha, hrest⟩
    simp only [List.map_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ⟨[a], rest, rfl, by simp, ⟨ha, rfl⟩, hrest⟩
    · obtain ⟨p₁, p₂, hEq, hne, h1, h2⟩ := ih hrest hz'
      exact ⟨a :: p₁, p₂, by simp [hEq], by simp, ⟨ha, h1⟩, h2⟩

lemma shorten_rWalk_of_not_nodup {u v : Fin N} {ps : List (Fin r × Bool)}
    (hw : IsRWalk src dst u v ps) (hnd : ¬ (u :: ps.map (rEnd src dst)).Nodup) :
    ∃ ps', IsRWalk src dst u v ps' ∧ ps'.length < ps.length := by
  induction ps generalizing u with
  | nil => simp at hnd
  | cons a rest ih =>
    rcases hw with ⟨ha, hrest⟩
    by_cases h1 : u = rEnd src dst a
    · refine ⟨rest, ?_, by simp⟩
      rw [h1]; exact hrest
    · by_cases h2 : u ∈ rest.map (rEnd src dst)
      · obtain ⟨p₁, p₂, hEq, hne, _, hp2⟩ := rWalk_split_vertex src dst hrest h2
        refine ⟨p₂, hp2, ?_⟩
        rw [hEq, List.length_cons, List.length_append]
        have : 0 < p₁.length := List.length_pos_iff.2 hne
        omega
      · have hnd' : ¬ (rEnd src dst a :: rest.map (rEnd src dst)).Nodup := by
          intro hnodup
          exact hnd (List.nodup_cons.2 ⟨by simp [h1, h2], hnodup⟩)
        obtain ⟨rest', hrest', hlen'⟩ := ih hrest hnd'
        exact ⟨a :: rest', ⟨ha, hrest'⟩, by simp; omega⟩

lemma rWalk_nodup_fst_of_nodup_vertices {u v : Fin N} {ps : List (Fin r × Bool)}
    (hw : IsRWalk src dst u v ps) (hnd : (u :: ps.map (rEnd src dst)).Nodup) :
    (ps.map Prod.fst).Nodup := by
  induction ps generalizing u with
  | nil => simp
  | cons a rest ih =>
    rcases hw with ⟨ha, hrest⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    have hnd2 := hnd.2
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hrest hnd2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hb_mem, hb_eq⟩ := hmem
    have hb_in : rEnd src dst b ∈ rest.map (rEnd src dst) := List.mem_map_of_mem hb_mem
    have h_a_start : u = src a.1 ∨ u = dst a.1 := by
      rw [← ha]; cases ha2 : a.2 <;> simp [rStart, ha2]
    have h_a_end : rEnd src dst a = src a.1 ∨ rEnd src dst a = dst a.1 := by
      cases ha2 : a.2 <;> simp [rEnd, ha2]
    have h_b_end : rEnd src dst b = src a.1 ∨ rEnd src dst b = dst a.1 := by
      rw [← hb_eq]; cases hb2 : b.2 <;> simp [rEnd, hb2]
    have hnd1 := hnd.1
    rw [List.mem_cons, not_or] at hnd1
    have h_u_ne_ae : u ≠ rEnd src dst a := hnd1.1
    have h_u_ne_be : u ≠ rEnd src dst b := fun heq => hnd1.2 (heq ▸ hb_in)
    rw [List.nodup_cons] at hnd2
    have h_ae_ne_be : rEnd src dst a ≠ rEnd src dst b := fun heq => hnd2.1 (heq ▸ hb_in)
    rcases h_a_start with h1 | h1 <;> rcases h_a_end with h2 | h2 <;> rcases h_b_end with h3 | h3
    all_goals first
      | exact h_u_ne_ae (h1.trans h2.symm)
      | exact h_u_ne_be (h1.trans h3.symm)
      | exact h_ae_ne_be (h2.trans h3.symm)

lemma rWalk_mem_linked {u v : Fin N} {ps : List (Fin r × Bool)}
    (hw : IsRWalk src dst u v ps) :
    ∀ p ∈ ps, Relation.EqvGen (fun x y => ∃ a : Fin r, src a = x ∧ dst a = y) (src p.1) u := by
  induction ps generalizing u with
  | nil => simp
  | cons a rest ih =>
    rcases hw with ⟨ha, hrest⟩
    have ha_link : Relation.EqvGen (fun x y => ∃ a : Fin r, src a = x ∧ dst a = y) (src a.1) u := by
      rw [← ha]
      cases ha2 : a.2
      · simp only [rStart, ha2, Bool.false_eq_true, ↓reduceIte]
        exact Relation.EqvGen.rel _ _ ⟨a.1, rfl, rfl⟩
      · simp only [rStart, ha2, ↓reduceIte]
        exact Relation.EqvGen.refl _
    have hue_link : Relation.EqvGen (fun x y => ∃ a : Fin r, src a = x ∧ dst a = y) (rEnd src dst a) u := by
      have h1 : Relation.EqvGen (fun x y => ∃ a : Fin r, src a = x ∧ dst a = y) (src a.1) (rEnd src dst a) := by
        cases ha2 : a.2
        · simp only [rEnd, ha2, Bool.false_eq_true, ↓reduceIte]
          exact Relation.EqvGen.refl _
        · simp only [rEnd, ha2, ↓reduceIte]
          exact Relation.EqvGen.rel _ _ ⟨a.1, rfl, rfl⟩
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1) ha_link
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ha_link
    · exact Relation.EqvGen.trans _ _ _ (ih hrest p hp') hue_link

lemma rWalk_tele {n : ℕ} (label : Fin r → Fin n) (shift : Fin r → ℤ)
    {z : Fin n → ℤ} {h : Fin N → ℤ} (hreads : ∀ a, z (label a) = shift a + h (dst a) - h (src a)) :
    ∀ {u v : Fin N} {ps : List (Fin r × Bool)}, IsRWalk src dst u v ps →
      h v - h u = (ps.map (fun p => if p.2 then z (label p.1) - shift p.1 else -(z (label p.1) - shift p.1))).sum := by
  intro u v ps hw
  induction ps generalizing u with
  | nil =>
    simp only [IsRWalk] at hw
    subst hw
    simp
  | cons p rest ih =>
    rcases hw with ⟨hp, hrest⟩
    have ih' := ih hrest
    simp only [List.map_cons, List.sum_cons]
    have hr := hreads p.1
    cases hb : p.2 <;> simp only [hb, rStart, rEnd, ↓reduceIte, Bool.false_eq_true] at hp ih' ⊢
    · subst hp; linarith
    · subst hp; linarith

end ReadingWalks

section MainHelpers

variable (n r N g : ℕ) (label : Fin r → Fin n) (src dst : Fin r → Fin N)
  (shift : Fin r → ℤ) (bound : Fin N → Fin N → Option ℤ) (part : Fin r → Fin g)

def linked (u v : Fin N) : Prop :=
  Relation.EqvGen (fun x y => ∃ a : Fin r, src a = x ∧ dst a = y) u v

lemma linked_refl (u : Fin N) : linked r N src dst u u := Relation.EqvGen.refl u
lemma linked_symm {u v : Fin N} (h : linked r N src dst u v) : linked r N src dst v u := Relation.EqvGen.symm _ _ h
lemma linked_trans {u v w : Fin N} (h1 : linked r N src dst u v) (h2 : linked r N src dst v w) :
    linked r N src dst u w := Relation.EqvGen.trans _ _ _ h1 h2

lemma linked_edge (a : Fin r) : linked r N src dst (src a) (dst a) :=
  Relation.EqvGen.rel _ _ ⟨a, rfl, rfl⟩

noncomputable def compFinset (u : Fin N) : Finset (Fin N) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun v => linked r N src dst u v)

lemma mem_compFinset (u v : Fin N) :
    v ∈ compFinset r N src dst u ↔ linked r N src dst u v := by
  classical
  simp [compFinset]

noncomputable def rep (u : Fin N) : Fin N :=
  (compFinset r N src dst u).min' ⟨u, (mem_compFinset r N src dst u u).2 (linked_refl r N src dst u)⟩

lemma linked_rep (u : Fin N) : linked r N src dst u (rep r N src dst u) := by
  rw [← mem_compFinset]
  exact Finset.min'_mem _ _

lemma rep_eq_iff (u v : Fin N) :
    rep r N src dst u = rep r N src dst v ↔ linked r N src dst u v := by
  constructor
  · intro h
    have h1 := linked_rep r N src dst u
    have h2 := linked_rep r N src dst v
    rw [h] at h1
    exact linked_trans r N src dst h1 (linked_symm r N src dst h2)
  · intro h
    have hcomp : compFinset r N src dst u = compFinset r N src dst v := by
      ext w
      rw [mem_compFinset, mem_compFinset]
      exact ⟨fun hw => linked_trans r N src dst (linked_symm r N src dst h) hw,
             fun hw => linked_trans r N src dst h hw⟩
    simp [rep, hcomp]

lemma linked_ne_imp_mem_edge {u v : Fin N}
    (h : linked r N src dst u v) (hne : u ≠ v) :
    ∃ a : Fin r, (src a = u ∨ dst a = u) ∧ linked r N src dst (src a) u := by
  obtain ⟨ps, hps⟩ := eqvGen_imp_exists_rWalk src dst h
  cases ps with
  | nil => exact absurd hps hne
  | cons p rest =>
    rcases hps with ⟨hp, _⟩
    refine ⟨p.1, ?_, ?_⟩
    · rw [← hp]; cases hp2 : p.2 <;> simp [rStart, hp2]
    · rw [← hp]; cases hp2 : p.2 <;> simp only [rStart, hp2, Bool.false_eq_true, ↓reduceIte]
      · exact linked_edge r N src dst p.1
      · exact linked_refl r N src dst _

noncomputable def canonPath (u v : Fin N) : List (Fin r × Bool) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if h : linked r N src dst u v then
    have hex : ∃ m, ∃ ps, IsRWalk src dst u v ps ∧ ps.length = m :=
      let ⟨ps, hps⟩ := eqvGen_imp_exists_rWalk src dst h
      ⟨ps.length, ps, hps, rfl⟩
    Classical.choose (Nat.find_spec hex)
  else []

lemma canonPath_spec {u v : Fin N} (h : linked r N src dst u v) :
    IsRWalk src dst u v (canonPath r N src dst u v) ∧
    ((canonPath r N src dst u v).map Prod.fst).Nodup ∧
    (∀ p ∈ canonPath r N src dst u v, linked r N src dst (src p.1) u) := by
  classical
  unfold canonPath
  rw [dif_pos h]
  set hex : ∃ m, ∃ ps, IsRWalk src dst u v ps ∧ ps.length = m :=
    let ⟨ps, hps⟩ := eqvGen_imp_exists_rWalk src dst h
    ⟨ps.length, ps, hps, rfl⟩
  set ps := Classical.choose (Nat.find_spec hex)
  have hps : IsRWalk src dst u v ps ∧ ps.length = Nat.find hex :=
    Classical.choose_spec (Nat.find_spec hex)
  have hnd : (u :: ps.map (rEnd src dst)).Nodup := by
    by_contra hbad
    obtain ⟨ps', hps', hlt⟩ := shorten_rWalk_of_not_nodup src dst hps.1 hbad
    have hmin := Nat.find_min hex (m := ps'.length) (by rw [← hps.2]; exact hlt)
    exact hmin ⟨ps', hps', rfl⟩
  exact ⟨hps.1, rWalk_nodup_fst_of_nodup_vertices src dst hps.1 hnd, rWalk_mem_linked src dst hps.1⟩

lemma canonPath_self (u : Fin N) : canonPath r N src dst u u = [] := by
  classical
  have h := linked_refl r N src dst u
  unfold canonPath
  rw [dif_pos h]
  set hex : ∃ m, ∃ ps, IsRWalk src dst u u ps ∧ ps.length = m :=
    let ⟨ps, hps⟩ := eqvGen_imp_exists_rWalk src dst h
    ⟨ps.length, ps, hps, rfl⟩
  have h0 : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_le ⟨[], rfl, rfl⟩)
  have hlen : (Classical.choose (Nat.find_spec hex)).length = 0 :=
    (Classical.choose_spec (Nat.find_spec hex)).2.trans h0
  exact List.eq_nil_of_length_eq_zero hlen

def block (j : Fin g) : Finset (Fin r) :=
  Finset.univ.filter (fun a => part a = j)

def Vset (j : Fin g) : Finset (Fin N) :=
  ((block r g part j).image src) ∪ ((block r g part j).image dst)

def Pairs (j : Fin g) : Finset (Fin N × Fin N) :=
  (Vset r N g src dst part j ×ˢ Vset r N g src dst part j).filter (fun p => p.1 ≠ p.2)

lemma card_pairs (j : Fin g) :
    (Pairs r N g src dst part j).card =
      (Vset r N g src dst part j).card * ((Vset r N g src dst part j).card - 1) := by
  have hEq : Pairs r N g src dst part j = (Vset r N g src dst part j).offDiag := by
    ext p
    simp [Pairs, Finset.mem_offDiag, and_assoc]
  rw [hEq, Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]

def OptPairs (j : Fin g) : Finset (Option (Fin N × Fin N)) :=
  insert none ((Pairs r N g src dst part j).image some)

lemma card_optPairs (j : Fin g) :
    (OptPairs r N g src dst part j).card =
      1 + (Vset r N g src dst part j).card * ((Vset r N g src dst part j).card - 1) := by
  unfold OptPairs
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Option.some_injective (Fin N × Fin N)), card_pairs]
  · ring
  · simp

def allPats : Finset (Fin g → Option (Fin N × Fin N)) :=
  Fintype.piFinset (OptPairs r N g src dst part)

lemma card_allPats :
    (allPats r N g src dst part).card =
      ∏ j : Fin g, (1 + (Vset r N g src dst part j).card * ((Vset r N g src dst part j).card - 1)) := by
  unfold allPats
  rw [Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro j _
  exact card_optPairs r N g src dst part j

def zeroPat (N g : ℕ) : Fin g → Option (Fin N × Fin N) := fun _ => none

lemma zeroPat_mem_allPats : zeroPat N g ∈ allPats r N g src dst part := by
  rw [allPats, Fintype.mem_piFinset]
  intro j
  simp [zeroPat, OptPairs]

def pathVec (ps : List (Fin r × Bool)) (i : Fin n) : ℤ :=
  (ps.map (fun p => if label p.1 = i then (if p.2 then (-1 : ℤ) else 1) else 0)).sum

def pathShift (ps : List (Fin r × Bool)) : ℤ :=
  (ps.map (fun p => if p.2 then shift p.1 else -shift p.1)).sum

lemma sum_pathVec_mul {ps : List (Fin r × Bool)} (z : Fin n → ℤ) :
    ∑ i : Fin n, pathVec n r label ps i * z i =
      (ps.map (fun p => if p.2 then -z (label p.1) else z (label p.1))).sum := by
  induction ps with
  | nil => simp [pathVec]
  | cons p rest ih =>
    simp only [pathVec, List.map_cons, List.sum_cons] at ih ⊢
    have hsplit : ∑ i : Fin n,
        ((if label p.1 = i then (if p.2 then (-1 : ℤ) else 1) else 0) +
          (rest.map (fun q => if label q.1 = i then (if q.2 then (-1 : ℤ) else 1) else 0)).sum) * z i =
        (∑ i : Fin n, (if label p.1 = i then (if p.2 then (-1 : ℤ) else 1) else 0) * z i) +
        (∑ i : Fin n, (rest.map (fun q => if label q.1 = i then (if q.2 then (-1 : ℤ) else 1) else 0)).sum * z i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsplit, ih]
    have hsingle : ∑ i : Fin n, (if label p.1 = i then (if p.2 then (-1 : ℤ) else 1) else 0) * z i =
        if p.2 then -z (label p.1) else z (label p.1) := by
      rw [Finset.sum_eq_single (label p.1)]
      · cases p.2 <;> simp
      · intro i _ hi
        simp [hi.symm]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsingle]

lemma sum_rWalk_split (z : Fin n → ℤ) (ps : List (Fin r × Bool)) :
    (ps.map (fun p => if p.2 then z (label p.1) - shift p.1 else -(z (label p.1) - shift p.1))).sum =
      -(ps.map (fun p => if p.2 then -z (label p.1) else z (label p.1))).sum -
      (ps.map (fun p => if p.2 then shift p.1 else -shift p.1)).sum := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    cases p.2 <;> simp <;> ring

lemma rWalk_tele_pathVec {u v : Fin N} {ps : List (Fin r × Bool)}
    {z : Fin n → ℤ} {h : Fin N → ℤ}
    (hreads : ∀ a, z (label a) = shift a + h (dst a) - h (src a))
    (hw : IsRWalk src dst u v ps) :
    h v - h u = -(∑ i : Fin n, pathVec n r label ps i * z i) - pathShift r shift ps := by
  rw [rWalk_tele src dst label shift hreads hw, sum_pathVec_mul, pathShift]
  exact sum_rWalk_split n r label shift z ps

lemma pathVec_natAbs_le_count {ps : List (Fin r × Bool)} (hnd : (ps.map Prod.fst).Nodup) (i : Fin n) :
    (pathVec n r label ps i).natAbs ≤ (Finset.univ.filter (fun a : Fin r => a ∈ ps.map Prod.fst ∧ label a = i)).card := by
  induction ps with
  | nil => simp [pathVec]
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih' := ih hnd.2
    simp only [pathVec, List.map_cons, List.sum_cons]
    change ((if label p.1 = i then if p.2 = true then (-1 : ℤ) else 1 else 0) +
        pathVec n r label rest i).natAbs ≤ _
    by_cases hlab : label p.1 = i
    · have hnotin : p.1 ∉ rest.map Prod.fst := hnd.1
      have hcard : (Finset.univ.filter (fun a : Fin r => a ∈ (p :: rest).map Prod.fst ∧ label a = i)).card =
          (Finset.univ.filter (fun a : Fin r => a ∈ rest.map Prod.fst ∧ label a = i)).card + 1 := by
        have hEq : Finset.univ.filter (fun a : Fin r => a ∈ (p :: rest).map Prod.fst ∧ label a = i) =
            insert p.1 (Finset.univ.filter (fun a : Fin r => a ∈ rest.map Prod.fst ∧ label a = i)) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, List.map_cons, List.mem_cons]
          constructor
          · rintro ⟨rfl | ha, hla⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨ha, hla⟩
          · rintro (rfl | ⟨ha, hla⟩)
            · exact ⟨Or.inl rfl, hlab⟩
            · exact ⟨Or.inr ha, hla⟩
        rw [hEq, Finset.card_insert_of_notMem]
        intro hmem
        rw [Finset.mem_filter] at hmem
        exact hnotin hmem.2.1
      change _ ≤ (Finset.univ.filter (fun a : Fin r => a ∈ (p :: rest).map Prod.fst ∧ label a = i)).card
      rw [hcard]
      simp only [hlab, ↓reduceIte]
      have h1 : (if p.2 = true then (-1 : ℤ) else 1).natAbs ≤ 1 := by cases p.2 <;> decide
      have h2 := Int.natAbs_add_le (if p.2 = true then (-1 : ℤ) else 1) (pathVec n r label rest i)
      omega
    · have hsub : Finset.univ.filter (fun a : Fin r => a ∈ (p :: rest).map Prod.fst ∧ label a = i) =
          Finset.univ.filter (fun a : Fin r => a ∈ rest.map Prod.fst ∧ label a = i) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.map_cons, List.mem_cons]
        constructor
        · rintro ⟨rfl | ha, hla⟩
          · exact absurd hla hlab
          · exact ⟨ha, hla⟩
        · rintro ⟨ha, hla⟩
          exact ⟨Or.inr ha, hla⟩
      change _ ≤ (Finset.univ.filter (fun a : Fin r => a ∈ (p :: rest).map Prod.fst ∧ label a = i)).card
      rw [hsub]
      simp only [hlab, ↓reduceIte, zero_add]
      exact ih'

lemma mem_Vset_linked (_hpart : ∀ a b, part a = part b ↔ linked r N src dst (src a) (src b))
    {j : Fin g} {u : Fin N} (hu : u ∈ Vset r N g src dst part j) :
    ∃ a : Fin r, part a = j ∧ linked r N src dst (src a) u := by
  simp only [Vset, Finset.mem_union, Finset.mem_image, block, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · exact ⟨a, ha, linked_refl r N src dst _⟩
  · exact ⟨a, ha, linked_edge r N src dst a⟩

lemma Vset_disjoint_of_ne (hpart : ∀ a b, part a = part b ↔ linked r N src dst (src a) (src b))
    {j₁ j₂ : Fin g} {u : Fin N}
    (h1 : u ∈ Vset r N g src dst part j₁) (h2 : u ∈ Vset r N g src dst part j₂) : j₁ = j₂ := by
  obtain ⟨a₁, ha₁, hl₁⟩ := mem_Vset_linked r N g src dst part hpart h1
  obtain ⟨a₂, ha₂, hl₂⟩ := mem_Vset_linked r N g src dst part hpart h2
  have hl : linked r N src dst (src a₁) (src a₂) :=
    linked_trans r N src dst hl₁ (linked_symm r N src dst hl₂)
  rw [← ha₁, ← ha₂]
  exact (hpart a₁ a₂).2 hl

lemma linked_mem_Vset (hpart : ∀ a b, part a = part b ↔ linked r N src dst (src a) (src b))
    {j : Fin g} {u v : Fin N} (hu : u ∈ Vset r N g src dst part j) (huv : linked r N src dst u v) :
    v ∈ Vset r N g src dst part j := by
  obtain ⟨a₀, ha₀, hl₀⟩ := mem_Vset_linked r N g src dst part hpart hu
  by_cases heq : v = src a₀
  · rw [heq]
    simp only [Vset, Finset.mem_union, Finset.mem_image, block, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl ⟨a₀, ha₀, rfl⟩
  · have hvs : linked r N src dst v (src a₀) :=
      linked_trans r N src dst (linked_symm r N src dst huv) (linked_symm r N src dst hl₀)
    obtain ⟨a, ha_end, ha_link⟩ := linked_ne_imp_mem_edge r N src dst hvs heq
    have hpa : part a = part a₀ := (hpart a a₀).2 (linked_trans r N src dst ha_link hvs)
    simp only [Vset, Finset.mem_union, Finset.mem_image, block, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ha_end with h1 | h1
    · exact Or.inl ⟨a, hpa.trans ha₀, h1⟩
    · exact Or.inr ⟨a, hpa.trans ha₀, h1⟩

lemma linked_ne_exists_Vset (hpart : ∀ a b, part a = part b ↔ linked r N src dst (src a) (src b))
    {u v : Fin N} (huv : linked r N src dst u v) (hne : u ≠ v) :
    ∃ j : Fin g, u ∈ Vset r N g src dst part j ∧ v ∈ Vset r N g src dst part j := by
  obtain ⟨a, ha_end, _⟩ := linked_ne_imp_mem_edge r N src dst huv hne
  refine ⟨part a, ?_, ?_⟩
  · simp only [Vset, Finset.mem_union, Finset.mem_image, block, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ha_end with h1 | h1
    · exact Or.inl ⟨a, rfl, h1⟩
    · exact Or.inr ⟨a, rfl, h1⟩
  · apply linked_mem_Vset r N g src dst part hpart _ huv
    simp only [Vset, Finset.mem_union, Finset.mem_image, block, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ha_end with h1 | h1
    · exact Or.inl ⟨a, rfl, h1⟩
    · exact Or.inr ⟨a, rfl, h1⟩

lemma canonPath_mem_block (hpart : ∀ a b, part a = part b ↔ linked r N src dst (src a) (src b))
    {j : Fin g} {u v : Fin N} (hu : u ∈ Vset r N g src dst part j) (huv : linked r N src dst u v) :
    ∀ p ∈ canonPath r N src dst u v, part p.1 = j := by
  obtain ⟨a₀, ha₀, hl₀⟩ := mem_Vset_linked r N g src dst part hpart hu
  intro p hp
  have hlink := (canonPath_spec r N src dst huv).2.2 p hp
  have h2 : linked r N src dst (src p.1) (src a₀) :=
    linked_trans r N src dst hlink (linked_symm r N src dst hl₀)
  exact ((hpart p.1 a₀).2 h2).trans ha₀

def cycPairs : List (Fin N × Fin N) → List ((Fin N × Fin N) × (Fin N × Fin N))
  | [] => []
  | e :: rest => (e :: rest).zip (rest ++ [e])

lemma zip_tail_rep_eq {E : Finset (Fin N × Fin N)} {x : Fin N} (e₀ : Fin N × Fin N)
    (hs₀ : rep r N src dst e₀.1 = x) :
    ∀ {y : Fin N} {l : List (Fin N × Fin N)},
      IsWalk E (fun e => rep r N src dst e.1) (fun e => rep r N src dst e.2) y x l →
      ∀ p ∈ l.zip (l.tail ++ [e₀]), rep r N src dst p.1.2 = rep r N src dst p.2.1 := by
  intro y l hw
  induction l generalizing y with
  | nil => simp
  | cons a rest ih =>
    rcases hw with ⟨_, _, hrest⟩
    cases rest with
    | nil =>
      simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.mem_singleton, IsWalk] at hrest ⊢
      intro p hp
      subst hp
      exact hrest.trans hs₀.symm
    | cons b t =>
      have hzip_eq : (a :: b :: t).zip ((a :: b :: t).tail ++ [e₀]) =
          (a, b) :: (b :: t).zip ((b :: t).tail ++ [e₀]) := rfl
      intro p hp
      rw [hzip_eq, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hrest.2.1.symm
      · exact ih hrest p hp'

lemma zip_sum_fst {α : Type*} (l₁ l₂ : List α) (h : l₁.length = l₂.length) (g : α → ℤ) :
    ((l₁.zip l₂).map (fun p => g p.1)).sum = (l₁.map g).sum := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [ih t₂ h]

lemma zip_sum_snd {α : Type*} (l₁ l₂ : List α) (h : l₁.length = l₂.length) (g : α → ℤ) :
    ((l₁.zip l₂).map (fun p => g p.2)).sum = (l₂.map g).sum := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons _ _ => simp at h
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [ih t₂ h]

lemma zip_map_snd_eq {α β : Type*} (l₁ l₂ : List α) (h : l₁.length = l₂.length) (g : α → β) :
    (l₁.zip l₂).map (fun p => g p.2) = l₂.map g := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons _ _ => simp at h
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [ih t₂ h]

lemma cycPairs_props {E : Finset (Fin N × Fin N)} {x : Fin N} {cs : List (Fin N × Fin N)}
    (hw : IsWalk E (fun e => rep r N src dst e.1) (fun e => rep r N src dst e.2) x x cs) :
    (∀ p ∈ cycPairs N cs, rep r N src dst p.1.2 = rep r N src dst p.2.1) ∧
    ((cycPairs N cs).map (fun p => rep r N src dst p.2.1)).Perm
      (cs.map (fun e => rep r N src dst e.1)) ∧
    (∀ f : Fin N → ℤ,
      -((cs.map (fun e => f e.2 - f e.1)).sum) =
      ((cycPairs N cs).map (fun p => f p.2.1 - f p.1.2)).sum) := by
  cases cs with
  | nil => simp [cycPairs]
  | cons e₀ rest =>
    have hs₀ : rep r N src dst e₀.1 = x := hw.2.1
    have hlen : (e₀ :: rest).length = (rest ++ [e₀]).length := by simp
    refine ⟨zip_tail_rep_eq r N src dst e₀ hs₀ hw, ?_, ?_⟩
    · rw [cycPairs, zip_map_snd_eq (e₀ :: rest) (rest ++ [e₀]) hlen (fun e => rep r N src dst e.1)]
      have hperm : (rest ++ [e₀]).Perm (e₀ :: rest) := by
        rw [← List.singleton_append]
        exact List.perm_append_comm
      exact hperm.map _
    · intro f
      have h1 : ((e₀ :: rest).map (fun e => f e.2 - f e.1)).sum =
          ((e₀ :: rest).map (fun e => f e.2)).sum - ((e₀ :: rest).map (fun e => f e.1)).sum := by
        induction (e₀ :: rest) with
        | nil => simp
        | cons a l ih => simp [ih]; ring
      have h2 : (((e₀ :: rest).zip (rest ++ [e₀])).map (fun p => f p.2.1 - f p.1.2)).sum =
          (((e₀ :: rest).zip (rest ++ [e₀])).map (fun p => f p.2.1)).sum -
          (((e₀ :: rest).zip (rest ++ [e₀])).map (fun p => f p.1.2)).sum := by
        induction ((e₀ :: rest).zip (rest ++ [e₀])) with
        | nil => simp
        | cons a l ih => simp [ih]; ring
      have h3 := zip_sum_fst (e₀ :: rest) (rest ++ [e₀]) hlen (fun e => f e.2)
      have h4 := zip_sum_snd (e₀ :: rest) (rest ++ [e₀]) hlen (fun e => f e.1)
      have h5 : ((rest ++ [e₀]).map (fun e => f e.1)).sum = ((e₀ :: rest).map (fun e => f e.1)).sum := by
        simp; ring
      rw [cycPairs, h1, h2, h3, h4, h5]
      ring

open Classical in
noncomputable def cycPat (cs : List (Fin N × Fin N)) (j : Fin g) : Option (Fin N × Fin N) :=
  ((cycPairs N cs).find? (fun p => decide (p.1.2 ≠ p.2.1 ∧ p.1.2 ∈ Vset r N g src dst part j))).map
    (fun p => (p.1.2, p.2.1))

open Classical in
lemma cycPat_mem_allPats {E : Finset (Fin N × Fin N)}
    (hpart : ∀ a b, part a = part b ↔ linked r N src dst (src a) (src b))
    {cs : List (Fin N × Fin N)}
    (hcyc : IsSimpleCycle E (fun e => rep r N src dst e.1) (fun e => rep r N src dst e.2) cs) :
    cycPat r N g src dst part cs ∈ allPats r N g src dst part := by
  rcases hcyc with ⟨_, ⟨x, hw⟩, _⟩
  have hrep := (cycPairs_props r N src dst hw).1
  rw [allPats, Fintype.mem_piFinset]
  intro j
  unfold cycPat
  cases hf : (cycPairs N cs).find? (fun p => decide (p.1.2 ≠ p.2.1 ∧ p.1.2 ∈ Vset r N g src dst part j)) with
  | none => simp [OptPairs]
  | some p =>
    have hmem : p ∈ cycPairs N cs := List.mem_of_find?_eq_some hf
    have hcond : p.1.2 ≠ p.2.1 ∧ p.1.2 ∈ Vset r N g src dst part j := by
      have hdec : decide (p.1.2 ≠ p.2.1 ∧ p.1.2 ∈ Vset r N g src dst part j) = true :=
        List.find?_some (p := fun q : (Fin N × Fin N) × (Fin N × Fin N) =>
          decide (q.1.2 ≠ q.2.1 ∧ q.1.2 ∈ Vset r N g src dst part j)) hf
      exact of_decide_eq_true hdec
    have hlink : linked r N src dst p.1.2 p.2.1 := (rep_eq_iff r N src dst p.1.2 p.2.1).1 (hrep p hmem)
    have hv2 : p.2.1 ∈ Vset r N g src dst part j := linked_mem_Vset r N g src dst part hpart hcond.2 hlink
    simp only [Option.map_some, OptPairs, Finset.mem_insert, Finset.mem_image, Pairs,
      Finset.mem_filter, Finset.mem_product]
    exact Or.inr ⟨(p.1.2, p.2.1), ⟨⟨hcond.2, hv2⟩, hcond.1⟩, rfl⟩

lemma inj_on_of_nodup_map {α β : Type*} {l : List α} {f : α → β} (h : (l.map f).Nodup) :
    ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    intro x hx y hy hxy
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd ⟨y, hy, hxy.symm⟩ h.1
    · exact absurd ⟨x, hx, hxy⟩ h.1
    · exact ih h.2 x hx y hy hxy

lemma list_sum_toFinset {α : Type*} [DecidableEq α] {l : List α} (h : l.Nodup) (g : α → ℤ) :
    (l.map g).sum = ∑ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.nodup_cons] at h
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa [List.mem_toFinset] using h.1), ih h.2]

open Classical in
lemma sum_cycPairs_eq_sum_cycPat {E : Finset (Fin N × Fin N)}
    (hpart : ∀ a b, part a = part b ↔ linked r N src dst (src a) (src b))
    {cs : List (Fin N × Fin N)}
    (hcyc : IsSimpleCycle E (fun e => rep r N src dst e.1) (fun e => rep r N src dst e.2) cs)
    (f : Fin N → Fin N → ℤ) (hf0 : ∀ u, f u u = 0) :
    ((cycPairs N cs).map (fun p => f p.1.2 p.2.1)).sum =
      ∑ j : Fin g, match cycPat r N g src dst part cs j with
        | none => 0
        | some uv => f uv.1 uv.2 := by
  rcases hcyc with ⟨_, ⟨x, hw⟩, hnd⟩
  obtain ⟨hrep, hperm, _⟩ := cycPairs_props r N src dst hw
  have hnd_rep : ((cycPairs N cs).map (fun p => rep r N src dst p.2.1)).Nodup :=
    (hperm.nodup_iff).2 hnd
  have hnd_pairs : (cycPairs N cs).Nodup := List.Nodup.of_map _ hnd_rep
  have hinj_rep : ∀ p ∈ cycPairs N cs, ∀ q ∈ cycPairs N cs,
      rep r N src dst p.2.1 = rep r N src dst q.2.1 → p = q :=
    inj_on_of_nodup_map hnd_rep
  rw [list_sum_toFinset hnd_pairs (fun p => f p.1.2 p.2.1)]
  set S := (cycPairs N cs).toFinset.filter (fun p => p.1.2 ≠ p.2.1)
  have hsplit : ∑ p ∈ (cycPairs N cs).toFinset, f p.1.2 p.2.1 = ∑ p ∈ S, f p.1.2 p.2.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not (cycPairs N cs).toFinset (fun p => p.1.2 ≠ p.2.1)]
    have hzero : ∑ p ∈ (cycPairs N cs).toFinset.filter (fun p => ¬ p.1.2 ≠ p.2.1), f p.1.2 p.2.1 = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.mem_filter, not_not] at hp
      rw [hp.2, hf0]
    rw [hzero, add_zero]
  rw [hsplit]
  have hex_j : ∀ p ∈ S, ∃ j : Fin g, p.1.2 ∈ Vset r N g src dst part j := by
    intro p hp
    rw [Finset.mem_filter, List.mem_toFinset] at hp
    have hlink : linked r N src dst p.1.2 p.2.1 := (rep_eq_iff r N src dst _ _).1 (hrep p hp.1)
    obtain ⟨j, hj, _⟩ := linked_ne_exists_Vset r N g src dst part hpart hlink hp.2
    exact ⟨j, hj⟩
  have hpart_fib : ∀ j : Fin g,
      (∑ p ∈ S.filter (fun p => p.1.2 ∈ Vset r N g src dst part j), f p.1.2 p.2.1) =
        match cycPat r N g src dst part cs j with
        | none => 0
        | some uv => f uv.1 uv.2 := by
    intro j
    have hsubsingleton : ∀ p ∈ S.filter (fun p => p.1.2 ∈ Vset r N g src dst part j),
        ∀ q ∈ S.filter (fun p => p.1.2 ∈ Vset r N g src dst part j), p = q := by
      intro p hp q hq
      rw [Finset.mem_filter, Finset.mem_filter, List.mem_toFinset] at hp hq
      obtain ⟨a₁, ha₁, hl₁⟩ := mem_Vset_linked r N g src dst part hpart hp.2
      obtain ⟨a₂, ha₂, hl₂⟩ := mem_Vset_linked r N g src dst part hpart hq.2
      have hl12 : linked r N src dst p.1.2 q.1.2 :=
        linked_trans r N src dst (linked_symm r N src dst hl₁)
          (linked_trans r N src dst ((hpart a₁ a₂).1 (ha₁.trans ha₂.symm)) hl₂)
      have hreq : rep r N src dst p.2.1 = rep r N src dst q.2.1 := by
        rw [← hrep p hp.1.1, ← hrep q hq.1.1]
        exact (rep_eq_iff r N src dst _ _).2 hl12
      exact hinj_rep p hp.1.1 q hq.1.1 hreq
    unfold cycPat
    cases hf : (cycPairs N cs).find? (fun p => decide (p.1.2 ≠ p.2.1 ∧ p.1.2 ∈ Vset r N g src dst part j)) with
    | none =>
      have hempty : S.filter (fun p => p.1.2 ∈ Vset r N g src dst part j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hpv
        rw [Finset.mem_filter, List.mem_toFinset] at hp
        have hbad := List.find?_eq_none.1 hf p hp.1
        simp [hp.2, hpv] at hbad
      rw [hempty, Finset.sum_empty]
      simp
    | some p =>
      have hp_mem : p ∈ cycPairs N cs := List.mem_of_find?_eq_some hf
      have hp_cond : p.1.2 ≠ p.2.1 ∧ p.1.2 ∈ Vset r N g src dst part j := by
        have hdec : decide (p.1.2 ≠ p.2.1 ∧ p.1.2 ∈ Vset r N g src dst part j) = true :=
          List.find?_some (p := fun q : (Fin N × Fin N) × (Fin N × Fin N) =>
            decide (q.1.2 ≠ q.2.1 ∧ q.1.2 ∈ Vset r N g src dst part j)) hf
        exact of_decide_eq_true hdec
      have hp_in : p ∈ S.filter (fun p => p.1.2 ∈ Vset r N g src dst part j) := by
        simp [S, hp_mem, hp_cond.1, hp_cond.2]
      have hsing : S.filter (fun p => p.1.2 ∈ Vset r N g src dst part j) = {p} := by
        ext q
        simp only [Finset.mem_singleton]
        exact ⟨fun hq => hsubsingleton q hq p hp_in, fun hq => hq ▸ hp_in⟩
      rw [hsing, Finset.sum_singleton]
      simp
  have hdisj : (Finset.univ : Finset (Fin g)).biUnion (fun j => S.filter (fun p => p.1.2 ∈ Vset r N g src dst part j)) = S := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => let ⟨j, hj⟩ := hex_j p hp; ⟨j, hp, hj⟩⟩
  rw [← hdisj, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    exact hpart_fib j
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (Vset_disjoint_of_ne r N g src dst part hpart h1.2 h2.2)

noncomputable def patW (pat : Fin g → Option (Fin N × Fin N)) (i : Fin n) : ℤ :=
  ∑ j : Fin g, match pat j with
    | none => 0
    | some uv => pathVec n r label (canonPath r N src dst uv.1 uv.2) i

lemma patW_zeroPat (i : Fin n) : patW n r N g label src dst (zeroPat N g) i = 0 := by
  simp [patW, zeroPat]

lemma patW_natAbs_le_copies
    (hpart : ∀ a b, part a = part b ↔ linked r N src dst (src a) (src b))
    {pat : Fin g → Option (Fin N × Fin N)} (hpat : pat ∈ allPats r N g src dst part) (i : Fin n) :
    (patW n r N g label src dst pat i).natAbs ≤
      (Finset.univ.filter (fun a : Fin r => label a = i)).card := by
  rw [allPats, Fintype.mem_piFinset] at hpat
  unfold patW
  have htri : (∑ j : Fin g, match pat j with
      | none => 0
      | some uv => pathVec n r label (canonPath r N src dst uv.1 uv.2) i).natAbs ≤
      ∑ j : Fin g, (match pat j with
      | none => 0
      | some uv => pathVec n r label (canonPath r N src dst uv.1 uv.2) i).natAbs := by
    clear hpat
    induction (Finset.univ : Finset (Fin g)) using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  refine le_trans htri ?_
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin g)),
      (match pat j with | none => 0 | some uv => pathVec n r label (canonPath r N src dst uv.1 uv.2) i).natAbs ≤
        ((block r g part j).filter (fun a => label a = i)).card := by
    intro j _
    have hj := hpat j
    cases hp : pat j with
    | none => simp
    | some uv =>
      rw [hp] at hj
      simp only [OptPairs, Finset.mem_insert, Finset.mem_image, Pairs, Finset.mem_filter,
        Finset.mem_product, reduceCtorEq, false_or] at hj
      obtain ⟨uv', ⟨⟨hu', hv'⟩, _⟩, huv⟩ := hj
      cases huv
      have hlink : linked r N src dst uv.1 uv.2 := by
        obtain ⟨a₁, ha₁, hl₁⟩ := mem_Vset_linked r N g src dst part hpart hu'
        obtain ⟨a₂, ha₂, hl₂⟩ := mem_Vset_linked r N g src dst part hpart hv'
        exact linked_trans r N src dst (linked_symm r N src dst hl₁)
          (linked_trans r N src dst ((hpart a₁ a₂).1 (ha₁.trans ha₂.symm)) hl₂)
      have hspec := canonPath_spec r N src dst hlink
      refine le_trans (pathVec_natAbs_le_count n r label hspec.2.1 i) ?_
      apply Finset.card_le_card
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map] at ha
      obtain ⟨⟨p, hp_mem, rfl⟩, hla⟩ := ha
      simp only [Finset.mem_filter, block, Finset.mem_univ, true_and]
      exact ⟨canonPath_mem_block r N g src dst part hpart hu' hlink p hp_mem, hla⟩
  refine le_trans (Finset.sum_le_sum hterm) ?_
  have hfib : (Finset.univ.filter (fun a : Fin r => label a = i)) =
      (Finset.univ : Finset (Fin g)).biUnion (fun j => (block r g part j).filter (fun a => label a = i)) := by
    ext a
    simp [block]
  rw [hfib, Finset.card_biUnion (by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp [block] at h1 h2
    exact hne (h1.1.symm.trans h2.1))]

noncomputable def patShiftRHS (cs : List (Fin N × Fin N)) : ℤ :=
  (cs.map (fun e => (bound e.1 e.2).getD 0)).sum -
    ∑ j : Fin g, match cycPat r N g src dst part cs j with
      | none => 0
      | some uv => pathShift r shift (canonPath r N src dst uv.1 uv.2)

open Classical in
lemma cycle_wt_eq_rhs_sub {E : Finset (Fin N × Fin N)}
    (hpart : ∀ a b, part a = part b ↔ linked r N src dst (src a) (src b))
    {cs : List (Fin N × Fin N)}
    (hcyc : IsSimpleCycle E (fun e => rep r N src dst e.1) (fun e => rep r N src dst e.2) cs)
    {z : Fin n → ℤ} {h : Fin N → ℤ}
    (hreads : ∀ a, z (label a) = shift a + h (dst a) - h (src a)) :
    walkWt (fun e => (bound e.1 e.2).getD 0 - (h e.2 - h e.1)) cs =
      patShiftRHS r N g src dst shift bound part cs -
        ∑ i : Fin n, patW n r N g label src dst (cycPat r N g src dst part cs) i * z i := by
  have hcyc' := hcyc
  rcases hcyc' with ⟨_, ⟨x, hw⟩, _⟩
  have hsplit_wt : ∀ l : List (Fin N × Fin N),
      walkWt (fun e => (bound e.1 e.2).getD 0 - (h e.2 - h e.1)) l =
      (l.map (fun e => (bound e.1 e.2).getD 0)).sum - (l.map (fun e => h e.2 - h e.1)).sum := by
    intro l
    unfold walkWt
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hsplit_wt cs, sub_eq_add_neg, (cycPairs_props r N src dst hw).2.2 h]
  have hrep := (cycPairs_props r N src dst hw).1
  have hsum_vec : ((cycPairs N cs).map (fun p => h p.2.1 - h p.1.2)).sum =
      ∑ j : Fin g, match cycPat r N g src dst part cs j with
        | none => 0
        | some uv => -(∑ i : Fin n, pathVec n r label (canonPath r N src dst uv.1 uv.2) i * z i) -
            pathShift r shift (canonPath r N src dst uv.1 uv.2) := by
    have hf : ((cycPairs N cs).map (fun p => h p.2.1 - h p.1.2)).sum =
        ((cycPairs N cs).map (fun p =>
          if linked r N src dst p.1.2 p.2.1 then
            -(∑ i : Fin n, pathVec n r label (canonPath r N src dst p.1.2 p.2.1) i * z i) -
              pathShift r shift (canonPath r N src dst p.1.2 p.2.1)
          else 0)).sum := by
      congr 1
      apply List.map_congr_left
      intro p hp
      have hlink : linked r N src dst p.1.2 p.2.1 := (rep_eq_iff r N src dst _ _).1 (hrep p hp)
      simp only [hlink, ↓reduceIte]
      exact rWalk_tele_pathVec n r N label src dst shift hreads (canonPath_spec r N src dst hlink).1
    rw [hf]
    have hpat := sum_cycPairs_eq_sum_cycPat r N g src dst part hpart hcyc
      (fun u v => if linked r N src dst u v then
        -(∑ i : Fin n, pathVec n r label (canonPath r N src dst u v) i * z i) -
          pathShift r shift (canonPath r N src dst u v)
        else 0)
      (fun u => by simp [canonPath_self, pathVec, pathShift])
    rw [hpat]
    apply Finset.sum_congr rfl
    intro j _
    cases hc : cycPat r N g src dst part cs j with
    | none => simp
    | some uv =>
      have hmem : cycPat r N g src dst part cs ∈ allPats r N g src dst part :=
        cycPat_mem_allPats r N g src dst part hpart hcyc
      rw [allPats, Fintype.mem_piFinset] at hmem
      have hj := hmem j
      rw [hc] at hj
      simp only [OptPairs, Finset.mem_insert, Finset.mem_image, Pairs, Finset.mem_filter,
        Finset.mem_product, reduceCtorEq, false_or] at hj
      obtain ⟨uv', ⟨⟨hu', hv'⟩, _⟩, huv⟩ := hj
      cases huv
      obtain ⟨a₁, ha₁, hl₁⟩ := mem_Vset_linked r N g src dst part hpart hu'
      obtain ⟨a₂, ha₂, hl₂⟩ := mem_Vset_linked r N g src dst part hpart hv'
      have hlink : linked r N src dst uv.1 uv.2 :=
        linked_trans r N src dst (linked_symm r N src dst hl₁)
          (linked_trans r N src dst ((hpart a₁ a₂).1 (ha₁.trans ha₂.symm)) hl₂)
      simp only [hlink, ↓reduceIte]
  rw [hsum_vec]
  unfold patShiftRHS patW
  have hsum_comm : ∑ i : Fin n, (∑ j : Fin g, match cycPat r N g src dst part cs j with
      | none => 0
      | some uv => pathVec n r label (canonPath r N src dst uv.1 uv.2) i) * z i =
      ∑ j : Fin g, match cycPat r N g src dst part cs j with
      | none => 0
      | some uv => ∑ i : Fin n, pathVec n r label (canonPath r N src dst uv.1 uv.2) i * z i := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    cases cycPat r N g src dst part cs j <;> simp
  rw [hsum_comm]
  have hneg : (∑ j : Fin g, match cycPat r N g src dst part cs j with
      | none => (0 : ℤ)
      | some uv => -(∑ i : Fin n, pathVec n r label (canonPath r N src dst uv.1 uv.2) i * z i) -
          pathShift r shift (canonPath r N src dst uv.1 uv.2)) =
      -(∑ j : Fin g, match cycPat r N g src dst part cs j with
        | none => (0 : ℤ)
        | some uv => ∑ i : Fin n, pathVec n r label (canonPath r N src dst uv.1 uv.2) i * z i) -
      ∑ j : Fin g, match cycPat r N g src dst part cs j with
        | none => (0 : ℤ)
        | some uv => pathShift r shift (canonPath r N src dst uv.1 uv.2) := by
    have hsplit1 : (∑ j : Fin g, match cycPat r N g src dst part cs j with
        | none => (0 : ℤ)
        | some uv => -(∑ i : Fin n, pathVec n r label (canonPath r N src dst uv.1 uv.2) i * z i) -
            pathShift r shift (canonPath r N src dst uv.1 uv.2)) =
        ∑ j : Fin g, ((match cycPat r N g src dst part cs j with
          | none => (0 : ℤ)
          | some uv => -(∑ i : Fin n, pathVec n r label (canonPath r N src dst uv.1 uv.2) i * z i)) -
          (match cycPat r N g src dst part cs j with
          | none => (0 : ℤ)
          | some uv => pathShift r shift (canonPath r N src dst uv.1 uv.2))) := by
      apply Finset.sum_congr rfl
      intro j _
      cases cycPat r N g src dst part cs j <;> simp
    have hsplit2 : (∑ j : Fin g, (match cycPat r N g src dst part cs j with
          | none => (0 : ℤ)
          | some uv => -(∑ i : Fin n, pathVec n r label (canonPath r N src dst uv.1 uv.2) i * z i))) =
        -(∑ j : Fin g, match cycPat r N g src dst part cs j with
          | none => (0 : ℤ)
          | some uv => ∑ i : Fin n, pathVec n r label (canonPath r N src dst uv.1 uv.2) i * z i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      cases cycPat r N g src dst part cs j <;> simp
    rw [hsplit1, Finset.sum_sub_distrib, hsplit2]
  rw [hneg]
  ring

end MainHelpers

end PEqualNP.Outside.L_lib_2396_aux

theorem PEqualNP.Outside.L_lib_2396 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n r N g : ℕ) (label : Fin r → Fin n) (src dst : Fin r → Fin N)
  (shift : Fin r → ℤ) (bound : Fin N → Fin N → Option ℤ) (part : Fin r → Fin g),
  let linked := Relation.EqvGen (fun u v => ∃ a : Fin r, src a = u ∧ dst a = v)
  let reads := fun (z : Fin n → ℤ) (H : Fin N → ℤ) =>
    ∀ a, z (label a) = shift a + H (dst a) - H (src a)
  let ok := fun z => ∃ H, reads z H ∧
    ∀ u v c, bound u v = some c → H v - H u ≤ c
  let block := fun j => Finset.univ.filter (fun a : Fin r => part a = j)
  let size := fun j => (((block j).image src) ∪ ((block j).image dst)).card
  let copies := fun i => (Finset.univ.filter (fun a : Fin r => label a = i)).card
  (∀ a b, part a = part b ↔ linked (src a) (src b)) → (∃ z, ok z) →
  ∃ (L : ℕ) (w : Fin L → Fin n → ℤ) (rhs : Fin L → ℤ),
    1 + L ≤ ∏ j, (1 + size j * (size j - 1)) ∧
    (∀ t i, (w t i).natAbs ≤ copies i) ∧
    ∀ z, (∃ h, reads z h) → (ok z ↔ ∀ t, (∑ i, w t i * z i) ≤ rhs t)) := by
  classical
  intro n r N g label src dst shift bound part linked reads ok block size copies hpart hfeas
  dsimp only [linked, reads, ok, block, size, copies] at *
  set E : Finset (Fin N × Fin N) := Finset.univ.filter (fun e => (bound e.1 e.2).isSome)
  set srcE : Fin N × Fin N → Fin N := fun e => PEqualNP.Outside.L_lib_2396_aux.rep r N src dst e.1
  set dstE : Fin N × Fin N → Fin N := fun e => PEqualNP.Outside.L_lib_2396_aux.rep r N src dst e.2
  let allLists : Finset (List (Fin N × Fin N)) :=
    (Finset.range (N + 1)).biUnion (fun m =>
      (Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset (Fin N × Fin N)))).image List.ofFn)
  let simpleCycles : Finset (List (Fin N × Fin N)) :=
    allLists.filter (fun cs => PEqualNP.Outside.L_lib_2396_aux.IsSimpleCycle E srcE dstE cs)
  have hmem_sc : ∀ cs, PEqualNP.Outside.L_lib_2396_aux.IsSimpleCycle E srcE dstE cs → cs ∈ simpleCycles := by
    intro cs hcs
    rw [Finset.mem_filter]
    refine ⟨?_, hcs⟩
    have hlen : cs.length ≤ N := by
      have h1 : (cs.map srcE).toFinset.card = (cs.map srcE).length := List.toFinset_card_of_nodup hcs.2.2
      have h2 : (cs.map srcE).toFinset.card ≤ Fintype.card (Fin N) := Finset.card_le_univ _
      rw [List.length_map] at h1
      rw [Fintype.card_fin] at h2
      omega
    rw [Finset.mem_biUnion]
    refine ⟨cs.length, Finset.mem_range.2 (by omega), Finset.mem_image.2 ⟨fun i => cs[i], ?_, ?_⟩⟩
    · rw [Fintype.mem_piFinset]; intro _; exact Finset.mem_univ _
    · exact List.ofFn_getElem
  let allPats := PEqualNP.Outside.L_lib_2396_aux.allPats r N g src dst part
  let zeroPat := PEqualNP.Outside.L_lib_2396_aux.zeroPat N g
  let activePats : Finset (Fin g → Option (Fin N × Fin N)) :=
    (allPats.erase zeroPat).filter (fun p => ∃ cs ∈ simpleCycles,
      PEqualNP.Outside.L_lib_2396_aux.cycPat r N g src dst part cs = p)
  let L := activePats.card
  let eqv := activePats.equivFin.symm
  let w : Fin L → Fin n → ℤ := fun t i =>
    PEqualNP.Outside.L_lib_2396_aux.patW n r N g label src dst (eqv t).1 i
  let rhs : Fin L → ℤ := fun t =>
    ((simpleCycles.filter (fun cs => PEqualNP.Outside.L_lib_2396_aux.cycPat r N g src dst part cs = (eqv t).1)).image
      (PEqualNP.Outside.L_lib_2396_aux.patShiftRHS r N g src dst shift bound part)).min' (by
        have hmem := (eqv t).2
        rw [Finset.mem_filter] at hmem
        obtain ⟨cs, hcs, hpat⟩ := hmem.2
        exact ⟨_, Finset.mem_image.2 ⟨cs, Finset.mem_filter.2 ⟨hcs, hpat⟩, rfl⟩⟩)
  refine ⟨L, w, rhs, ?_, ?_, ?_⟩
  · have hsub : activePats ⊆ allPats.erase zeroPat := Finset.filter_subset _ _
    have hcard_le : L ≤ (allPats.erase zeroPat).card := Finset.card_le_card hsub
    have hz_mem : zeroPat ∈ allPats := PEqualNP.Outside.L_lib_2396_aux.zeroPat_mem_allPats r N g src dst part
    have herase : (allPats.erase zeroPat).card + 1 = allPats.card := Finset.card_erase_add_one hz_mem
    have hall := PEqualNP.Outside.L_lib_2396_aux.card_allPats r N g src dst part
    have h1 : 1 + L ≤ allPats.card := by omega
    refine le_trans h1 ?_
    rw [hall]
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro j _
    have hfj : PEqualNP.Outside.L_lib_2396_aux.Vset r N g src dst part j =
        Finset.image src {a | part a = j} ∪ Finset.image dst {a | part a = j} := by
      ext u
      simp [PEqualNP.Outside.L_lib_2396_aux.Vset, PEqualNP.Outside.L_lib_2396_aux.block]
    rw [hfj]
    convert rfl
  · intro t i
    have hmem : (eqv t).1 ∈ allPats := Finset.erase_subset _ _ (Finset.filter_subset _ _ (eqv t).2)
    convert PEqualNP.Outside.L_lib_2396_aux.patW_natAbs_le_copies n r N g label src dst part hpart hmem i
  · have hpart' : ∀ a b, part a = part b ↔ PEqualNP.Outside.L_lib_2396_aux.linked r N src dst (src a) (src b) :=
      hpart
    have hok_imp_nonneg : ∀ (z : Fin n → ℤ) (H : Fin N → ℤ),
        (∀ a, z (label a) = shift a + H (dst a) - H (src a)) →
        (∀ u v c, bound u v = some c → H v - H u ≤ c) →
        ∀ (h : Fin N → ℤ), (∀ a, z (label a) = shift a + h (dst a) - h (src a)) →
        ∀ cs, PEqualNP.Outside.L_lib_2396_aux.IsSimpleCycle E srcE dstE cs →
          0 ≤ PEqualNP.Outside.L_lib_2396_aux.walkWt (fun e => (bound e.1 e.2).getD 0 - (h e.2 - h e.1)) cs := by
      intro z H hreadsH hboundH h hreadsh cs hcs
      have hdiff_link : ∀ u v, PEqualNP.Outside.L_lib_2396_aux.linked r N src dst u v →
          H u - h u = H v - h v := by
        intro u v huv
        induction huv with
        | rel x y hxy =>
          obtain ⟨a, rfl, rfl⟩ := hxy
          have h1 := hreadsH a
          have h2 := hreadsh a
          linarith
        | refl x => rfl
        | symm x y _ ih => exact ih.symm
        | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
      let d : Fin N → ℤ := fun u => H u - h u
      have hd_edge : ∀ e ∈ E, d (dstE e) - d (srcE e) ≤ (bound e.1 e.2).getD 0 - (h e.2 - h e.1) := by
        intro e he
        rw [Finset.mem_filter] at he
        rcases Option.isSome_iff_exists.1 he.2 with ⟨c, hc⟩
        have hb := hboundH e.1 e.2 c hc
        have h1 : d (srcE e) = d e.1 := (hdiff_link _ _ (PEqualNP.Outside.L_lib_2396_aux.linked_rep r N src dst e.1)).symm
        have h2 : d (dstE e) = d e.2 := (hdiff_link _ _ (PEqualNP.Outside.L_lib_2396_aux.linked_rep r N src dst e.2)).symm
        simp only [d] at h1 h2 ⊢
        rw [h1, h2, hc]
        simp only [Option.getD_some]
        linarith
      rcases hcs with ⟨_, ⟨x, hw⟩, _⟩
      have hwalk_le : ∀ {y z' : Fin N} {l : List (Fin N × Fin N)},
          PEqualNP.Outside.L_lib_2396_aux.IsWalk E srcE dstE y z' l →
          d z' - d y ≤ PEqualNP.Outside.L_lib_2396_aux.walkWt (fun e => (bound e.1 e.2).getD 0 - (h e.2 - h e.1)) l := by
        intro y z' l hwl
        induction l generalizing y with
        | nil =>
          simp only [PEqualNP.Outside.L_lib_2396_aux.IsWalk] at hwl
          subst hwl
          simp [PEqualNP.Outside.L_lib_2396_aux.walkWt]
        | cons e rest ih =>
          rcases hwl with ⟨heE, hse, hrest⟩
          have ih' := ih hrest
          have he' := hd_edge e heE
          simp only [PEqualNP.Outside.L_lib_2396_aux.walkWt, List.map_cons, List.sum_cons] at ih' ⊢
          subst hse
          linarith
      have hres := hwalk_le hw
      linarith
    intro z ⟨h, hreadsh⟩
    constructor
    · intro ⟨H, hreadsH, hboundH⟩ t
      apply Finset.le_min'
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨cs, hcs_filt, rfl⟩ := hy
      rw [Finset.mem_filter] at hcs_filt
      have hcs : PEqualNP.Outside.L_lib_2396_aux.IsSimpleCycle E srcE dstE cs :=
        (Finset.mem_filter.1 hcs_filt.1).2
      have hnonneg := hok_imp_nonneg z H hreadsH hboundH h hreadsh cs hcs
      have heq := PEqualNP.Outside.L_lib_2396_aux.cycle_wt_eq_rhs_sub n r N g label src dst shift bound part
        hpart' hcs hreadsh
      rw [hcs_filt.2] at heq
      have hweq : (∑ i, PEqualNP.Outside.L_lib_2396_aux.patW n r N g label src dst (eqv t).1 i * z i) =
          ∑ i, w t i * z i := rfl
      rw [hweq] at heq
      linarith
    · intro hle
      have hsim : ∀ cs, PEqualNP.Outside.L_lib_2396_aux.IsSimpleCycle E srcE dstE cs →
          0 ≤ PEqualNP.Outside.L_lib_2396_aux.walkWt (fun e => (bound e.1 e.2).getD 0 - (h e.2 - h e.1)) cs := by
        intro cs hcs
        rw [PEqualNP.Outside.L_lib_2396_aux.cycle_wt_eq_rhs_sub n r N g label src dst shift bound part
          hpart' hcs hreadsh]
        by_cases hz : PEqualNP.Outside.L_lib_2396_aux.cycPat r N g src dst part cs = zeroPat
        · rw [hz]
          dsimp only [zeroPat]
          simp_rw [PEqualNP.Outside.L_lib_2396_aux.patW_zeroPat]
          simp only [zero_mul, Finset.sum_const_zero, sub_zero]
          obtain ⟨z₀, H₀, hreads₀, hbound₀⟩ := hfeas
          have hnonneg₀ := hok_imp_nonneg z₀ H₀ hreads₀ hbound₀ H₀ hreads₀ cs hcs
          rw [PEqualNP.Outside.L_lib_2396_aux.cycle_wt_eq_rhs_sub n r N g label src dst shift bound part
            hpart' hcs hreads₀, hz] at hnonneg₀
          dsimp only [zeroPat] at hnonneg₀
          simp_rw [PEqualNP.Outside.L_lib_2396_aux.patW_zeroPat] at hnonneg₀
          simpa using hnonneg₀
        · have hmem_all := PEqualNP.Outside.L_lib_2396_aux.cycPat_mem_allPats r N g src dst part hpart' hcs
          have hmem_act : PEqualNP.Outside.L_lib_2396_aux.cycPat r N g src dst part cs ∈ activePats := by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_erase.2 ⟨hz, hmem_all⟩, cs, hmem_sc cs hcs, rfl⟩
          let t : Fin L := activePats.equivFin ⟨_, hmem_act⟩
          have ht_eq : (eqv t).1 = PEqualNP.Outside.L_lib_2396_aux.cycPat r N g src dst part cs := by
            simp [eqv, t]
          have hrhs : rhs t ≤ PEqualNP.Outside.L_lib_2396_aux.patShiftRHS r N g src dst shift bound part cs := by
            apply Finset.min'_le
            exact Finset.mem_image.2 ⟨cs, Finset.mem_filter.2 ⟨hmem_sc cs hcs, ht_eq.symm⟩, rfl⟩
          have hw_le := hle t
          simp only [w, ht_eq] at hw_le
          linarith
      obtain ⟨d, hd⟩ := PEqualNP.Outside.L_lib_2396_aux.exists_potential_of_nonneg_cycles
        E srcE dstE (fun e => (bound e.1 e.2).getD 0 - (h e.2 - h e.1)) hsim
      refine ⟨fun u => h u + d (PEqualNP.Outside.L_lib_2396_aux.rep r N src dst u), ?_, ?_⟩
      · intro a
        have hrep_eq : PEqualNP.Outside.L_lib_2396_aux.rep r N src dst (dst a) =
            PEqualNP.Outside.L_lib_2396_aux.rep r N src dst (src a) :=
          (PEqualNP.Outside.L_lib_2396_aux.rep_eq_iff r N src dst _ _).2
            (PEqualNP.Outside.L_lib_2396_aux.linked_symm r N src dst
              (PEqualNP.Outside.L_lib_2396_aux.linked_edge r N src dst a))
        dsimp only
        rw [hrep_eq, hreadsh a]
        ring
      · intro u v c hc
        have heE : (u, v) ∈ E := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hc]⟩
        have hde := hd (u, v) heE
        simp only [srcE, dstE, hc, Option.getD_some] at hde
        linarith
