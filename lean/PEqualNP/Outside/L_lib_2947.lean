import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2947

abbrev E (n : Nat) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Orient (n : Nat) := E n → Bool

def Indep {n : Nat} (A : Finset (E n)) (S : Finset (Fin n)) :=
  ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S

noncomputable def best {n : Nat} (A : Finset (E n)) := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter (Indep A)).sup Finset.card

def testGraph {n : Nat} (S : Finset (Fin n)) : Finset (E n) :=
  Finset.univ.filter (fun e => e.val.1 ∉ S ∨ e.val.2 ∉ S)

lemma le_test_iff {n : Nat} {A : Finset (E n)} {S : Finset (Fin n)} :
    A ⊆ testGraph S ↔ Indep A S := by
  constructor
  · intro h e he
    exact (Finset.mem_filter.mp (h he)).2
  · intro h e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h e he⟩

lemma subset_of_two {n : Nat} {S T : Finset (Fin n)}
    (hi : Indep (testGraph S) T) (hc : 1 < T.card) : T ⊆ S := by
  intro x hx
  by_contra h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ T, x ≠ y := by
    by_cases hx' : x = a
    · exact ⟨b, hb, hx' ▸ hab⟩
    · exact ⟨a, ha, hx'⟩
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · let e : E n := ⟨(x,y), hlt⟩
    have he : e ∈ testGraph S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩
    exact (hi e he).elim (fun hh => hh hx) (fun hh => hh hy)
  · let e : E n := ⟨(y,x), hgt⟩
    have he : e ∈ testGraph S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩
    exact (hi e he).elim (fun hh => hh hy) (fun hh => hh hx)

lemma best_test {n : Nat} {S : Finset (Fin n)} (hc : 1 ≤ S.card) :
    best (testGraph S) = S.card := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro T hT
    by_cases ht : 1 < T.card
    · exact Finset.card_le_card (subset_of_two (Finset.mem_filter.mp hT).2 ht)
    · omega
  · exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ S, le_test_iff.mp (Finset.Subset.rfl)⟩)

def headV {n : Nat} (o : Orient n) (e : E n) := if o e then e.val.1 else e.val.2

def freeV {n : Nat} (o : Orient n) (A : Finset (E n)) : Finset (Fin n) :=
  (A.image (headV o))ᶜ

lemma card_free {n : Nat} (o : Orient n) (A : Finset (E n)) :
    (freeV o A).card = n - (A.image (headV o)).card := by
  simp [freeV, Finset.card_compl]

lemma free_ind {n : Nat} (o : Orient n) (A : Finset (E n)) : Indep A (freeV o A) := by
  intro e he
  have hm := Finset.mem_image_of_mem (headV o) he
  by_cases h : o e = true
  · left
    simpa [freeV, headV, h] using hm
  · right
    simpa [freeV, headV, h] using hm

lemma free_anti {n : Nat} (o : Orient n) {A A' : Finset (E n)} (h : A ⊆ A') :
    freeV o A' ⊆ freeV o A := by
  exact compl_le_compl (Finset.image_subset_image h)

def Good {n : Nat} (o : Orient n) (S : Finset (Fin n)) :=
  S.card ≤ (freeV o (testGraph S)).card + 1

lemma good_subset {n : Nat} {o : Orient n} {S : Finset (Fin n)} (hc : 3 ≤ S.card)
    (h : Good o S) : freeV o (testGraph S) ⊆ S := by
  apply subset_of_two (free_ind _ _)
  unfold Good at h
  omega

lemma opposite {n : Nat} {o : Orient n} {S T : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ freeV o (testGraph S)) (hxT : x ∉ T)
    (hy : y ∈ freeV o (testGraph T)) (hyS : y ∉ S) (hxy : x ≠ y) : False := by
  have forbid (e : E n) (heS : e ∈ testGraph S) (heT : e ∈ testGraph T)
      (hexy : headV o e = x ∨ headV o e = y) : False := by
    rcases hexy with h | h
    · exact Finset.mem_compl.mp hx (h ▸ Finset.mem_image_of_mem (headV o) heS)
    · exact Finset.mem_compl.mp hy (h ▸ Finset.mem_image_of_mem (headV o) heT)
  rcases lt_or_gt_of_ne hxy with hl | hl
  · let e : E n := ⟨(x,y),hl⟩
    apply forbid e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hyS⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hxT⟩)
    cases h : o e <;> simp [headV, e, ← h]
  · let e : E n := ⟨(y,x),hl⟩
    apply forbid e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hyS⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hxT⟩)
    cases h : o e <;> simp [headV, e, ← h]

lemma good_dist {n : Nat} {o : Orient n} {S T : Finset (Fin n)}
    (hs : 3 ≤ S.card) (hr : S.card = T.card) (gs : Good o S) (gt : Good o T) :
    (S \ T).card ≤ 1 := by
  classical
  have leftWitness (X Y : Finset (Fin n)) (hc : 3 ≤ X.card) (g : Good o X)
      (hd : 1 < (X \ Y).card) : ∃ x ∈ freeV o (testGraph X), x ∉ Y := by
    by_contra! h
    have hi : freeV o (testGraph X) ⊆ X ∩ Y :=
      fun x hx => Finset.mem_inter.mpr ⟨good_subset hc g hx, h x hx⟩
    have := Finset.card_le_card hi
    have := Finset.card_sdiff_add_card_inter X Y
    unfold Good at g
    omega
  by_contra! h
  obtain ⟨x,hx,hxT⟩ := leftWitness S T hs gs h
  obtain ⟨y,hy,hyS⟩ := leftWitness T S (hr ▸ hs) gt (by rwa [Finset.card_sdiff_comm hr.symm])
  exact opposite hx hxT hy hyS (fun he => hyS (he ▸ good_subset hs gs hx))

lemma clique_shape {n r : Nat} (hr : 1 ≤ r) (hrn : r ≤ n)
    (F : Finset (Finset (Fin n))) (rank : ∀ S ∈ F, S.card = r)
    (dist : ∀ S ∈ F, ∀ T ∈ F, (S \ T).card ≤ 1) :
    (∃ U : Finset (Fin n), U.card + 1 = r ∧ ∀ S ∈ F, U ⊆ S) ∨
    (∃ T : Finset (Fin n), T.card = r + 1 ∧ ∀ S ∈ F, S ⊆ T) := by
  classical
  by_cases h : F.card ≤ 1
  · left
    by_cases hF : F.Nonempty
    · obtain ⟨S,hS⟩ := hF
      obtain ⟨U,hU,hc⟩ := Finset.exists_subset_card_eq (s := S) (n := r-1) (by rw [rank S hS]; omega)
      exact ⟨U, by omega, fun T hT => Finset.card_le_one.mp h S hS T hT ▸ hU⟩
    · obtain ⟨U,_,hc⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := Fin n)) (n := r-1) (by simp; omega)
      exact ⟨U, by omega, fun S hS => False.elim (hF ⟨S,hS⟩)⟩
  obtain ⟨A,hA,B,hB,hAB⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge h)
  have ra := rank A hA
  have rb := rank B hB
  have dn := dist A hA B hB
  have hne : (A \ B).Nonempty := by
    by_contra! ha
    exact hAB (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp ha) (by omega))
  have hp := Finset.card_pos.mpr hne
  have hi := Finset.card_sdiff_add_card_inter A B
  have hu := Finset.card_union_add_card_inter A B
  have uniqueDiff (S T : Finset (Fin n)) (hS : S ∈ F) (hT : T ∈ F)
      (x y : Fin n) (hx : x ∈ S) (hx' : x ∉ T) (hy : y ∈ S) (hy' : y ∉ T) :
      x = y := Finset.card_le_one.mp (dist S hS T hT) x (Finset.mem_sdiff.mpr ⟨hx,hx'⟩)
        y (Finset.mem_sdiff.mpr ⟨hy,hy'⟩)
  by_cases hc : ∀ S ∈ F, A ∩ B ⊆ S
  · exact Or.inl ⟨A ∩ B, by omega, hc⟩
  push Not at hc
  obtain ⟨Z,hZ,hZ'⟩ := hc
  obtain ⟨c,hc,cn⟩ := Finset.not_subset.mp hZ'
  have ca := (Finset.mem_inter.mp hc).1
  have cb := (Finset.mem_inter.mp hc).2
  have subZ : (A ∪ B).erase c ⊆ Z := by
    intro x hx
    obtain ⟨hne,hx'⟩ := Finset.mem_erase.mp hx
    by_contra hn
    rcases Finset.mem_union.mp hx' with ha|hb
    · exact hne (uniqueDiff A Z hA hZ x c ha hn ca cn)
    · exact hne (uniqueDiff B Z hB hZ x c hb hn cb cn)
  have eqZ : (A ∪ B).erase c = Z := Finset.eq_of_subset_of_card_le subZ (by
    rw [Finset.card_erase_of_mem (Finset.mem_union_left _ ca), rank Z hZ]; omega)
  right
  refine ⟨A ∪ B, by omega, ?_⟩
  intro W hW w hw
  by_contra hn
  have wn : w ∉ A ∧ w ∉ B := ⟨fun h => hn (Finset.mem_union_left _ h), fun h => hn (Finset.mem_union_right _ h)⟩
  have wZ : w ∉ Z := by rw [← eqZ]; exact fun h => hn (Finset.mem_of_mem_erase h)
  have subW : W.erase w ⊆ A ∩ B := by
    intro y hy
    obtain ⟨hyne,hyW⟩ := Finset.mem_erase.mp hy
    apply Finset.mem_inter.mpr
    constructor
    · by_contra hya
      exact hyne (uniqueDiff W A hW hA y w hyW hya hw wn.1)
    · by_contra hyb
      exact hyne (uniqueDiff W B hW hB y w hyW hyb hw wn.2)
  have eqW := Finset.eq_of_subset_of_card_le subW (by
    rw [Finset.card_erase_of_mem hw, rank W hW]; omega)
  have cw : c ∈ W := Finset.mem_of_mem_erase (eqW.symm ▸ hc)
  exact wn.1 (uniqueDiff W Z hW hZ c w cw cn hw wZ ▸ ca)

lemma missing {n r : Nat} {T S : Finset (Fin n)} (ht : T.card = r+1)
    (hs : S.card = r) (sub : S ⊆ T) : ∃ a ∈ T, S = T.erase a := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show (T \ S).card = 1 by
    rw [Finset.card_sdiff_of_subset sub, ht, hs]; omega)
  have mem : a ∈ T \ S := by simp [ha]
  obtain ⟨haT,haS⟩ := Finset.mem_sdiff.mp mem
  refine ⟨a,haT,Finset.eq_of_subset_of_card_le (fun x hx =>
    Finset.mem_erase.mpr ⟨fun he => haS (he ▸ hx), sub hx⟩) ?_⟩
  rw [Finset.card_erase_of_mem haT, ht, hs]
  omega

def omissions {n : Nat} (C : Finset (Finset (Fin n))) (T : Finset (Fin n)) :=
  T.filter (fun a => T.erase a ∈ C)

lemma erase_inj {n : Nat} {T : Finset (Fin n)} {a b : Fin n} (ha : a ∈ T) (_hb : b ∈ T)
    (h : T.erase a = T.erase b) : a = b := by
  by_contra hn
  have hh : a ∈ T.erase b := Finset.mem_erase.mpr ⟨hn,ha⟩
  exact Finset.notMem_erase _ _ (h.symm ▸ hh)

lemma omissions_card {n r : Nat} {T : Finset (Fin n)} {C : Finset (Finset (Fin n))}
    (ht : T.card = r+1) (hs : ∀ S ∈ C, S.card = r) (sub : ∀ S ∈ C, S ⊆ T) :
    (omissions C T).card = C.card := by
  have hi : (omissions C T).image (fun a => T.erase a) = C := by
    ext S
    constructor
    · rintro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp ha).2
    · intro h
      obtain ⟨a,ha,eq⟩ := missing ht (hs S h) (sub S h)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha,eq ▸ h⟩,eq.symm⟩
  apply Eq.trans _ (congrArg Finset.card hi)
  symm
  apply Finset.card_image_of_injOn
  intro a ha b hb eq
  exact erase_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 eq

lemma top_cap {n r : Nat} {o : Orient n} {T : Finset (Fin n)}
    {C : Finset (Finset (Fin n))} (hr : 3 ≤ r) (ht : T.card = r+1)
    (rank : ∀ S ∈ C, S.card = r) (sub : ∀ S ∈ C, S ⊆ T)
    (good : ∀ S ∈ C, Good o S) : C.card ≤ 3 := by
  rw [← omissions_card ht rank sub]
  by_contra! h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd⟩ := Finset.three_lt_card_iff.mp h
  let bad (i : Fin n) := T.erase i \ freeV o (testGraph (T.erase i))
  have uniqueBad (i : Fin n) (hi : i ∈ omissions C T) : (bad i).card ≤ 1 := by
    obtain ⟨_,hh⟩ := Finset.mem_filter.mp hi
    have gg := good _ hh
    have hsub := good_subset (o := o) (by rw [rank _ hh]; omega) gg
    unfold Good at gg
    dsimp [bad]
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  have pair (i j : Fin n) (hi : i ∈ omissions C T) (hj : j ∈ omissions C T)
      (hne : i ≠ j) : j ∈ bad i ∨ i ∈ bad j := by
    have ii := (Finset.mem_filter.mp hi).1
    have jj := (Finset.mem_filter.mp hj).1
    by_contra! hboth
    have hf (x y : Fin n) (hy : y ∈ T) (hne : y ≠ x) (hn : y ∉ bad x) :
        y ∈ freeV o (testGraph (T.erase x)) := by
      by_contra ht'
      exact hn (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne,hy⟩,ht'⟩)
    exact opposite (hf i j jj hne.symm hboth.1) (Finset.notMem_erase _ _)
      (hf j i ii hne hboth.2) (Finset.notMem_erase _ _) hne.symm
  have unq (i : Fin n) (hi : i ∈ omissions C T) {x y : Fin n}
      (hx : x ∈ bad i) (hy : y ∈ bad i) := Finset.card_le_one.mp (uniqueBad i hi) x hx y hy
  have ua := @unq a ha
  have ub := @unq b hb
  have uc := @unq c hc
  have ud := @unq d hd
  have ab := pair a b ha hb hab
  have ac := pair a c ha hc hac
  have ad := pair a d ha hd had
  have bc := pair b c hb hc hbc
  have bd := pair b d hb hd hbd
  have cd := pair c d hc hd hcd
  clear unq pair uniqueBad
  grind

def Block {n : Nat} (r : Nat) (C : Finset (Finset (Fin n))) :=
  (∃ U : Finset (Fin n), U.card + 1 = r ∧ ∀ S ∈ C, U ⊆ S) ∨
  (C.card ≤ 3 ∧ ∃ T : Finset (Fin n), T.card = r + 1 ∧ ∀ S ∈ C, S ⊆ T)

lemma good_block {n r : Nat} (o : Orient n) {C : Finset (Finset (Fin n))}
    (hr : 3 ≤ r) (hn : r ≤ n) (rank : ∀ S ∈ C, S.card = r)
    (good : ∀ S ∈ C, Good o S) : Block r C := by
  rcases clique_shape (by omega : 1 ≤ r) hn C rank (fun S hs T ht =>
    good_dist (by rw [rank S hs]; omega) ((rank S hs).trans (rank T ht).symm) (good S hs) (good T ht)) with h|⟨T,hT,sub⟩
  · exact Or.inl h
  · exact Or.inr ⟨top_cap hr hT rank sub good,T,hT,sub⟩

lemma free_of_heads {n : Nat} {o : Orient n} {S U : Finset (Fin n)}
    (h : ∀ e : E n, (e.val.1 ∉ S ∨ e.val.2 ∉ S) → headV o e ∉ U) :
    U ⊆ freeV o (testGraph S) := by
  intro x hx
  apply Finset.mem_compl.mpr
  intro hmem
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hmem
  exact h e (Finset.mem_filter.mp he).2 hx

lemma top_orient {n : Nat} (T : Finset (Fin n)) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ o : Orient n, ∀ i ∈ ({a,b,c} : Finset (Fin n)), Good o (T.erase i) := by
  classical
  let win (x y : Fin n) := x = a ∧ y = b ∨ x = b ∧ y = c ∨ x = c ∧ y = a
  let pick (x y : Fin n) := x ∉ T ∨ (y ∈ T ∧ (win x y ∨ (¬win y x ∧ (x = a ∨ x = b ∨ x = c))))
  let o : Orient n := fun e => decide (pick e.val.1 e.val.2)
  refine ⟨o,?_⟩
  have protect (i j : Fin n) (hij : win j i) : Good o (T.erase i) := by
    have keep : (T.erase i).erase j ⊆ freeV o (testGraph (T.erase i)) := by
      apply free_of_heads
      rintro ⟨⟨x,y⟩,hlt⟩ h
      simp only [Finset.mem_erase] at h ⊢
      have hn := ne_of_lt hlt
      change ¬ ((if decide (pick x y) then x else y) ≠ j ∧
        (if decide (pick x y) then x else y) ≠ i ∧ (if decide (pick x y) then x else y) ∈ T)
      by_cases hp : pick x y <;> simp [hp] <;> dsimp [pick,win] at hp hij <;> grind
    have hk := Finset.card_le_card keep
    have hl := Finset.pred_card_le_card_erase (s := T.erase i) (a := j)
    unfold Good
    omega
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact protect _ c (Or.inr (Or.inr ⟨rfl,rfl⟩))
  · exact protect _ a (Or.inl ⟨rfl,rfl⟩)
  · exact protect _ b (Or.inr (Or.inl ⟨rfl,rfl⟩))

lemma block_good {n r : Nat} {C : Finset (Finset (Fin n))} (hr : 3 ≤ r)
    (rank : ∀ S ∈ C, S.card = r) (block : Block r C) :
    ∃ o : Orient n, ∀ S ∈ C, Good o S := by
  classical
  rcases block with ⟨U,hu,sub⟩|⟨lim,T,hT,sub⟩
  · let o : Orient n := fun e => decide (e.val.1 ∉ U)
    refine ⟨o,fun S hS => ?_⟩
    have keep : U ⊆ freeV o (testGraph S) := by
      apply free_of_heads
      intro e he
      by_cases h : e.val.1 ∈ U
      · have h2 : e.val.2 ∉ U := fun h2 => he.elim (fun h1 => h1 (sub _ hS h)) (fun h' => h' (sub _ hS h2))
        simpa [o,headV,h] using h2
      · simp [o,headV,h]
    have hk := Finset.card_le_card keep
    unfold Good
    rw [rank _ hS]
    omega
  · have incl : omissions C T ⊆ T := Finset.filter_subset _ _
    obtain ⟨W,subW,_,hw⟩ := Finset.exists_subsuperset_card_eq incl
      (show (omissions C T).card ≤ 3 by rw [omissions_card hT rank sub]; exact lim) (by omega)
    obtain ⟨a,b,c,hab,hac,hbc,eq⟩ := Finset.card_eq_three.mp hw
    obtain ⟨o,good⟩ := top_orient T a b c hab hac hbc
    refine ⟨o, fun S hS => ?_⟩
    obtain ⟨i,hi,rfl⟩ := missing hT (rank _ hS) (sub _ hS)
    apply good
    rw [←eq]
    exact subW (Finset.mem_filter.mpr ⟨hi,hS⟩)

def Budget {n : Nat} (B : Nat) (F : Finset (Finset (Fin n))) :=
  ∃ M : Finset (Orient n), M.card ≤ B ∧ ∀ A : Finset (E n),
    (∃ S ∈ F, Indep A S ∧ S.card = best A) →
      ∃ o ∈ M, best A ≤ (freeV o A).card + 1

def Cover {n : Nat} (r B : Nat) (F : Finset (Finset (Fin n))) :=
  ∃ D : Finset (Finset (Finset (Fin n))), D.card ≤ B ∧
    (∀ C ∈ D, C ⊆ F ∧ Block r C) ∧ ∀ S ∈ F, ∃ C ∈ D, S ∈ C

lemma budget_cover {n r B : Nat} (hr : 3 ≤ r) (hn : r ≤ n)
    {F : Finset (Finset (Fin n))} (rank : ∀ S ∈ F, S.card = r) :
    Budget B F ↔ Cover r B F := by
  classical
  constructor
  · rintro ⟨M,hm,hits⟩
    let group (o : Orient n) := F.filter (Good o)
    refine ⟨M.image group,Finset.card_image_le.trans hm,?_,?_⟩
    · intro C hC
      obtain ⟨o,_,rfl⟩ := Finset.mem_image.mp hC
      have sub : group o ⊆ F := Finset.filter_subset _ _
      exact ⟨sub,good_block o hr hn (fun S hs => rank S (sub hs))
        (fun _ hs => (Finset.mem_filter.mp hs).2)⟩
    · intro S hs
      have hh := best_test (S := S) (by rw [rank _ hs]; omega)
      obtain ⟨o,ho,ok⟩ := hits (testGraph S) ⟨S,hs,le_test_iff.mp Finset.Subset.rfl,hh.symm⟩
      exact ⟨group o,Finset.mem_image_of_mem _ ho,Finset.mem_filter.mpr ⟨hs,by simpa only [Good,←hh] using ok⟩⟩
  · rintro ⟨D,hd,blocks,cov⟩
    have ex (C : Finset (Finset (Fin n))) : ∃ o : Orient n, C ∈ D → ∀ S ∈ C, Good o S := by
      by_cases h : C ∈ D
      · obtain ⟨o,ho⟩ := block_good hr (fun S hs => rank S ((blocks C h).1 hs)) (blocks C h).2
        exact ⟨o,fun _ => ho⟩
      · exact ⟨fun _ => false,fun hc => False.elim (h hc)⟩
    choose sel hg using ex
    refine ⟨D.image sel,Finset.card_image_le.trans hd,?_⟩
    rintro A ⟨S,hs,hi,heq⟩
    obtain ⟨C,hC,hS⟩ := cov S hs
    refine ⟨sel C,Finset.mem_image_of_mem _ hC,?_⟩
    have gg := hg C hC S hS
    have le := Finset.card_le_card (free_anti (sel C) (le_test_iff.mpr hi))
    unfold Good at gg
    omega

abbrev Rank (n r : Nat) := (Finset.univ : Finset (Fin n)).powersetCard r

lemma rank_mem {n r : Nat} {S : Finset (Fin n)} : S ∈ Rank n r ↔ S.card = r := by
  simp [Rank]

lemma block_card_le {n r : Nat} (hrn : n ≤ r+2)
    {C : Finset (Finset (Fin n))} (sub : C ⊆ Rank n r) (h : Block r C) : C.card ≤ 3 := by
  classical
  rcases h with ⟨U,hu,hs⟩|⟨h,_⟩
  · have incl : C ⊆ Uᶜ.image (fun i => insert i U) := by
      intro S hS
      have cs := rank_mem.mp (sub hS)
      have uu := hs S hS
      have one : (S \ U).card = 1 := by rw [Finset.card_sdiff_of_subset uu]; omega
      obtain ⟨i,hi⟩ := Finset.card_eq_one.mp one
      have mem : i ∈ S \ U := by simp [hi]
      apply Finset.mem_image.mpr
      refine ⟨i,Finset.mem_compl.mpr (Finset.mem_sdiff.mp mem).2,?_⟩
      ext j
      have hh : ∀ j, j ∈ S \ U ↔ j = i := by simp [hi]
      specialize hh j
      simp only [Finset.mem_sdiff] at hh
      simp only [Finset.mem_insert]
      grind
    have bound := (Finset.card_le_card incl).trans Finset.card_image_le
    simp only [Finset.card_compl, Fintype.card_fin] at bound
    omega
  · exact h

lemma cover_lower {n r B : Nat} (hn : n ≤ r+2) (h : Cover r B (Rank n r)) :
    ((Rank n r).card + 2) / 3 ≤ B := by
  classical
  obtain ⟨D,hd,blocks,cov⟩ := h
  have sub : Rank n r ⊆ D.biUnion id := by
    intro S hs
    obtain ⟨C,hC,hS⟩ := cov S hs
    exact Finset.mem_biUnion.mpr ⟨C,hC,hS⟩
  have b₁ := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have b₂ : (∑ C ∈ D, (id C).card) ≤ ∑ _C ∈ D, 3 := by
    exact Finset.sum_le_sum (fun C hc => block_card_le hn (blocks C hc).1 (blocks C hc).2)
  simp only [Finset.sum_const,smul_eq_mul] at b₂
  omega

lemma triple_groups {α : Type} [DecidableEq α] (X : Finset α) :
    ∃ D : Finset (Finset α), D.card ≤ (X.card+2)/3 ∧
      (∀ C ∈ D, C ⊆ X ∧ C.card ≤ 3) ∧ ∀ x ∈ X, ∃ C ∈ D, x ∈ C := by
  classical
  induction X using Finset.strongInduction with
  | H X ih =>
    by_cases he : X = ∅
    · subst X
      exact ⟨∅,by simp,by simp,by simp⟩
    by_cases small : X.card ≤ 3
    · refine ⟨{X},?_,?_,fun x hx => ⟨X,by simp,hx⟩⟩
      · have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
        simp only [Finset.card_singleton]
        omega
      · simpa using small
    obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq (s := X) (n := 3) (by omega)
    have dif := Finset.card_sdiff_of_subset hT
    have lt : X \ T ⊂ X := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.sdiff_subset, fun eq => by rw [eq,ht] at dif; omega⟩
    obtain ⟨D,hd,ok,cov⟩ := ih (X \ T) lt
    refine ⟨insert T D,?_,?_,?_⟩
    · have := Finset.card_insert_le T D
      omega
    · intro C hC
      rcases Finset.mem_insert.mp hC with rfl|hC
      · exact ⟨hT,ht.le⟩
      · exact ⟨(ok _ hC).1.trans Finset.sdiff_subset,(ok _ hC).2⟩
    · intro x hx
      by_cases h : x ∈ T
      · exact ⟨T,Finset.mem_insert_self ..,h⟩
      · obtain ⟨C,hC,hh⟩ := cov x (Finset.mem_sdiff.mpr ⟨hx,h⟩)
        exact ⟨C,Finset.mem_insert_of_mem hC,hh⟩

lemma rank_count (n r : Nat) : (Rank n r).card = n.choose r := by
  simp [Rank,Finset.card_powersetCard]

lemma cover_one {n r : Nat} (h : r+1 = n) : Cover r ((n+2)/3) (Rank n r) := by
  have cnt : (Rank n r).card = n := by rw [rank_count,Nat.choose_symm_of_eq_add h.symm]; simp
  obtain ⟨D,hd,ok,cov⟩ := triple_groups (Rank n r)
  exact ⟨D,by rwa [cnt] at hd,fun C hc => ⟨(ok C hc).1,Or.inr ⟨(ok C hc).2,Finset.univ,by simpa using h.symm,fun _ _ => Finset.subset_univ _⟩⟩,cov⟩

def PairBlock {α : Type} [DecidableEq α] (C : Finset (Finset α)) :=
  (∃ H : Finset α, H.card ≤ 3 ∧ ∀ P ∈ C, P ⊆ H) ∨
  (C.card ≤ 3 ∧ ∃ x : α, ∀ P ∈ C, x ∈ P)

lemma choose_jump (k : Nat) : (k+3).choose 2 = k.choose 2 + 3*k + 3 := by
  have jump (m : Nat) : (m+1).choose 2 = m + m.choose 2 := by
    rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
  rw [jump (k+2),jump (k+1),jump k]
  omega

lemma pair_groups {α : Type} [DecidableEq α] (X : Finset α) :
    ∃ D : Finset (Finset (Finset α)), D.card ≤ (X.card.choose 2 + 2)/3 ∧
      (∀ C ∈ D, C ⊆ X.powersetCard 2 ∧ PairBlock C) ∧
      ∀ P ∈ X.powersetCard 2, ∃ C ∈ D, P ∈ C := by
  classical
  induction X using Finset.strongInduction with
  | H X ih =>
    by_cases tiny : X.card < 2
    · have hem : X.powersetCard 2 = ∅ := Finset.card_eq_zero.mp (by simp [Finset.card_powersetCard, Nat.choose_eq_zero_of_lt tiny])
      exact ⟨∅,by simp,by simp,by simp [hem]⟩
    by_cases two : X.card = 2
    · refine ⟨{X.powersetCard 2},by simp [two],?_,fun P hp => ⟨_,by simp,hp⟩⟩
      intro C hC
      obtain rfl := Finset.mem_singleton.mp hC
      exact ⟨Finset.Subset.rfl,Or.inl ⟨X,by omega,fun _ hp => (Finset.mem_powersetCard.mp hp).1⟩⟩
    obtain ⟨H,hHX,hH⟩ := Finset.exists_subset_card_eq (s := X) (n := 3) (by omega)
    let Y := X \ H
    have ysub : Y ⊆ X := Finset.sdiff_subset
    have eq : X.card = Y.card + 3 := by
      have := Finset.card_le_card hHX
      dsimp [Y]
      rw [Finset.card_sdiff_of_subset hHX,hH]
      omega
    have lt : Y ⊂ X := Finset.ssubset_iff_subset_ne.mpr
      ⟨ysub,fun he => by rw [he] at eq; omega⟩
    obtain ⟨D,hd,ok,cov⟩ := ih Y lt
    let tri := H.powersetCard 2
    let star (y : α) := H.image (fun x => ({x,y} : Finset α))
    let stars := Y.image star
    refine ⟨insert tri (D ∪ stars),?_,?_,?_⟩
    · have h1 := Finset.card_insert_le tri (D ∪ stars)
      have h2 := Finset.card_union_le D stars
      have h3 : stars.card ≤ Y.card := Finset.card_image_le
      rw [eq,choose_jump]
      omega
    · intro C hc
      rcases Finset.mem_insert.mp hc with rfl|hu
      · exact ⟨fun _ hp => Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp hp).1.trans hHX,(Finset.mem_powersetCard.mp hp).2⟩,
          Or.inl ⟨H,hH.le,fun _ hp => (Finset.mem_powersetCard.mp hp).1⟩⟩
      rcases Finset.mem_union.mp hu with hD|hst
      · exact ⟨fun _ hp => Finset.mem_powersetCard.mpr
          ⟨(Finset.mem_powersetCard.mp ((ok _ hD).1 hp)).1.trans ysub,(Finset.mem_powersetCard.mp ((ok _ hD).1 hp)).2⟩,(ok _ hD).2⟩
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hst
      have hyn := (Finset.mem_sdiff.mp hy).2
      constructor
      · intro P hP
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hP
        have hxy : x ≠ y := fun he => hyn (he ▸ hx)
        exact Finset.mem_powersetCard.mpr ⟨by simpa [Finset.insert_subset_iff] using And.intro (hHX hx) (ysub hy),by simp [hxy]⟩
      · exact Or.inr ⟨Finset.card_image_le.trans hH.le,y,fun P hP => by
          obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hP
          simp⟩
    · intro P hP
      obtain ⟨pX,pc⟩ := Finset.mem_powersetCard.mp hP
      obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp pc
      have hxx : x ∈ X ∧ y ∈ X := by simpa [Finset.insert_subset_iff] using pX
      have hstar (a b : α) (ha : a ∈ H) (hb : b ∈ Y) :
          ∃ C ∈ insert tri (D ∪ stars), ({a,b} : Finset α) ∈ C :=
        ⟨star b,Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem star hb)),Finset.mem_image_of_mem _ ha⟩
      by_cases hx : x ∈ H <;> by_cases hy : y ∈ H
      · exact ⟨tri,Finset.mem_insert_self ..,Finset.mem_powersetCard.mpr ⟨by simp [Finset.insert_subset_iff,hx,hy],by simp [hxy]⟩⟩
      · exact hstar x y hx (Finset.mem_sdiff.mpr ⟨hxx.2,hy⟩)
      · simpa only [Finset.pair_comm y x] using hstar y x hy (Finset.mem_sdiff.mpr ⟨hxx.1,hx⟩)
      · have xY : x ∈ Y := Finset.mem_sdiff.mpr ⟨hxx.1,hx⟩
        have yY : y ∈ Y := Finset.mem_sdiff.mpr ⟨hxx.2,hy⟩
        obtain ⟨C,hC,hmem⟩ := cov {x,y} (Finset.mem_powersetCard.mpr ⟨by simp [Finset.insert_subset_iff,xY,yY],by simp [hxy]⟩)
        exact ⟨C,Finset.mem_insert_of_mem (Finset.mem_union_left _ hC),hmem⟩

lemma cover_two {n r : Nat} (h : r+2 = n) (hr : 3 ≤ r) :
    Cover r ((n.choose 2+2)/3) (Rank n r) := by
  classical
  obtain ⟨D,hd,ok,cov⟩ := pair_groups (Finset.univ : Finset (Fin n))
  let flip (C : Finset (Finset (Fin n))) := C.image (fun P => Pᶜ)
  refine ⟨D.image flip,Finset.card_image_le.trans (by simpa using hd),?_,?_⟩
  · intro C hC
    obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hC
    constructor
    · intro S hs
      obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hs
      have hh := (Finset.mem_powersetCard.mp ((ok _ hG).1 hP)).2
      apply rank_mem.mpr
      rw [Finset.card_compl,Fintype.card_fin,hh]
      omega
    · rcases (ok _ hG).2 with ⟨H,hH,sub⟩|⟨cap,x,mem⟩
      · obtain ⟨W,subW,_,hw⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ H) hH
          (show 3 ≤ (Finset.univ : Finset (Fin n)).card by simp; omega)
        left
        refine ⟨Wᶜ,by rw [Finset.card_compl,Fintype.card_fin,hw]; omega,?_⟩
        intro S hs
        obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hs
        exact compl_le_compl ((sub _ hP).trans subW)
      · right
        refine ⟨Finset.card_image_le.trans cap,({x} : Finset (Fin n))ᶜ,by
          rw [Finset.card_compl,Fintype.card_fin,Finset.card_singleton]; omega,?_⟩
        intro S hs
        obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hs
        exact compl_le_compl (Finset.singleton_subset_iff.mpr (mem _ hP))
  · intro S hs
    have hc := rank_mem.mp hs
    have two : Sᶜ ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by rw [Finset.card_compl,Fintype.card_fin,hc]; omega⟩
    obtain ⟨G,hG,hP⟩ := cov _ two
    exact ⟨flip G,Finset.mem_image_of_mem _ hG,Finset.mem_image.mpr ⟨Sᶜ,hP,compl_compl S⟩⟩

lemma result (n r : Nat) (hr : 3 ≤ r) (hn : r ≤ n) :
    (∀ F : Finset (Finset (Fin n)), F ⊆ Rank n r → ∀ B : Nat, Budget B F ↔ Cover r B F) ∧
    (r+1=n → IsLeast {B : Nat | Budget B (Rank n r)} ((n+2)/3)) ∧
    (r+2=n → IsLeast {B : Nat | Budget B (Rank n r)} ((n.choose 2+2)/3)) := by
  have equ (B : Nat) := budget_cover (B := B) hr hn (fun _ h => rank_mem.mp h)
  constructor
  · exact fun _ hs _ => budget_cover hr hn (fun _ h => rank_mem.mp (hs h))
  constructor
  · intro h
    refine ⟨(equ _).mpr (cover_one h),?_⟩
    intro b hb
    have le := cover_lower (by omega : n ≤ r+2) ((equ b).mp hb)
    rwa [rank_count,Nat.choose_symm_of_eq_add h.symm,Nat.choose_one_right] at le
  · intro h
    refine ⟨(equ _).mpr (cover_two h hr),?_⟩
    intro b hb
    have le := cover_lower (by omega : n ≤ r+2) ((equ b).mp hb)
    rwa [rank_count, Nat.choose_symm_of_eq_add h.symm] at le

end PEqualNP.Outside.L_lib_2947

open PEqualNP.Outside.L_lib_2947

theorem PEqualNP.Outside.L_lib_2947 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat,
  let V := Fin n
  let Edge := {ij : V × V // ij.1 < ij.2}
  let O := Edge → Bool
  let ind := fun (A : Finset Edge) (S : Finset V) =>
    ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S
  let alpha := fun (A : Finset Edge) =>
    ((Finset.univ : Finset (Finset V)).filter (ind A)).sup Finset.card
  let sources := fun (o : O) (A : Finset Edge) =>
    n - (A.image (fun e => if o e then e.val.1 else e.val.2)).card
  let budget := fun (loss B : Nat) (F : Finset (Finset V)) =>
    ∃ M : Finset O, M.card ≤ B ∧ ∀ A : Finset Edge,
      (∃ S ∈ F, ind A S ∧ S.card = alpha A) → ∃ o ∈ M, alpha A ≤ sources o A + loss
  ∀ r : Nat, 3 ≤ r → r ≤ n →
    let rank := (Finset.univ : Finset V).powersetCard r
    let block := fun (C : Finset (Finset V)) =>
      (∃ U : Finset V, U.card + 1 = r ∧ ∀ S ∈ C, U ⊆ S) ∨
      (C.card ≤ 3 ∧ ∃ T : Finset V, T.card = r + 1 ∧ ∀ S ∈ C, S ⊆ T)
    (∀ F : Finset (Finset V), F ⊆ rank → ∀ B : Nat, budget 1 B F ↔
      ∃ D : Finset (Finset (Finset V)), D.card ≤ B ∧
        (∀ C ∈ D, C ⊆ F ∧ block C) ∧ ∀ S ∈ F, ∃ C ∈ D, S ∈ C) ∧
    (r + 1 = n → IsLeast {B : Nat | budget 1 B rank} ((n + 2) / 3)) ∧
    (r + 2 = n → IsLeast {B : Nat | budget 1 B rank} ((n.choose 2 + 2) / 3))) := by
  intro n V Edge O ind alpha sources budget r hr hn rank block
  have ha (A : Finset Edge) : alpha A = best A := by
    dsimp only [alpha, best]
    congr 1
  have hs (o : O) (A : Finset Edge) : sources o A = (freeV o A).card := by
    rw [card_free]
    dsimp only [sources,headV]
    congr 2
    ext v
    simp only [Finset.mem_image]
    congr! 3
    split <;> simp_all [headV]
  have hb (B : Nat) (F : Finset (Finset V)) : budget 1 B F ↔ Budget B F := by
    dsimp only [budget, Budget]
    simp only [ha, hs]
    rfl
  simpa only [hb, rank, block, Cover, Block, Rank] using result n r hr hn
