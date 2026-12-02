import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7417

private def nbr {n : ℕ} (adj : Fin n → Fin n → Bool) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => adj v u = true)

@[simp] private lemma memNbr {n : ℕ} {adj : Fin n → Fin n → Bool} {v u : Fin n} :
    u ∈ nbr adj v ↔ adj v u = true := by simp [nbr]

private lemma cardFour {α : Type*} [DecidableEq α] {s : Finset α} {a b c d : α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    4 ≤ s.card := by
  have hsub : ({a,b,c,d} : Finset α) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h := Finset.card_le_card hsub
  have h₁ : a ∉ ({b,c,d} : Finset α) := by simp [hab,hac,had]
  have h₂ : b ∉ ({c,d} : Finset α) := by simp [hbc,hbd]
  have h₃ : c ∉ ({d} : Finset α) := by simp [hcd]
  simpa only [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
    Finset.card_insert_of_notMem h₃, Finset.card_singleton] using h

private lemma greedy {n : ℕ} (adj : Fin n → Fin n → Bool)
    (loop : ∀ u, adj u u = false) (sym : ∀ u v, adj u v = adj v u)
    (low : ∀ u, (nbr adj u).card ≤ 2) :
    ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v := by
  induction n with
  | zero =>
      exact ⟨fun u => u.elim0, fun u => u.elim0⟩
  | succ n ih =>
      let g (u v : Fin n) := adj u.castSucc v.castSucc
      have low' (u : Fin n) : (nbr g u).card ≤ 2 := by
        apply le_trans _ (low u.castSucc)
        apply Finset.card_le_card_of_injOn Fin.castSucc
        · intro w hw
          have h : g u w = true := (memNbr (adj := g)).mp hw
          exact memNbr.mpr h
        · exact (Fin.castSucc_injective n).injOn
      obtain ⟨c,hc⟩ := ih g (fun u => loop u.castSucc) (fun u v => sym u.castSucc v.castSucc) low'
      let used := (nbr adj (Fin.last n)).image (Fin.lastCases (0 : Fin 3) c)
      have hused : used.card ≤ 2 := Finset.card_image_le.trans (low _)
      have havail : ∃ a : Fin 3, a ∉ used := by
        by_contra! h
        have hsub : (Finset.univ : Finset (Fin 3)) ⊆ used := fun a _ => h a
        have hh := Finset.card_le_card hsub
        simp at hh
        omega
      obtain ⟨a,ha⟩ := havail
      have hne (u : Fin n) (hu : adj (Fin.last n) u.castSucc = true) : a ≠ c u := by
        intro he
        apply ha
        apply Finset.mem_image.mpr
        exact ⟨u.castSucc, memNbr.mpr hu, by simpa using he.symm⟩
      refine ⟨Fin.lastCases a c, ?_⟩
      intro u v
      refine Fin.lastCases ?_ (fun u => ?_) u <;> refine Fin.lastCases ?_ (fun v => ?_) v
      · intro h
        rw [loop] at h
        contradiction
      · intro h
        simpa using hne v h
      · intro h
        rw [sym] at h
        simpa using (hne u h).symm
      · intro h
        simpa using hc u v h

private lemma alignOnSmall {n : ℕ} [Nonempty (Fin n)] (adj : Fin n → Fin n → Bool)
    (loop : ∀ u, adj u u = false)
    (D S : Finset (Fin n)) (small : D.card ≤ 3) (sub : S ⊆ D)
    (indep : ∀ a ∈ S, ∀ b ∈ S, adj a b = false)
    (col : Fin n → Bool)
    (good : ∀ a ∈ D, ∀ b ∈ D, adj a b = true → col a ≠ col b) :
    ∃ f : Fin n → Bool,
      (∀ a ∈ D, ∀ b ∈ D, adj a b = true → f a ≠ f b) ∧ (∀ a ∈ S, f a = false) := by
  by_cases hs : S.card ≤ 1
  · rcases Finset.card_le_one_iff_subset_singleton.mp hs with ⟨a,ha⟩
    refine ⟨fun u => if col a then !col u else col u, ?_, ?_⟩
    · intro u hu v hv e
      have h := good u hu v hv e
      cases ha' : col a <;> cases hu' : col u <;> cases hv' : col v <;> simp_all
    · intro u hu
      have he : u = a := Finset.mem_singleton.mp (ha hu)
      subst u
      cases h : col a <;> simp [h]
  · have hsmall : (D \ S).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset sub]
      omega
    refine ⟨fun u => decide (u ∉ S), ?_, fun u hu => by simp [hu]⟩
    intro u hu v hv huv
    by_cases hus : u ∈ S <;> by_cases hvs : v ∈ S
    · rw [indep u hus v hvs] at huv
      contradiction
    · simp [hus,hvs]
    · simp [hus,hvs]
    · have h : u = v := Finset.card_le_one_iff.mp hsmall
        (Finset.mem_sdiff.mpr ⟨hu,hus⟩) (Finset.mem_sdiff.mpr ⟨hv,hvs⟩)
      subst v
      rw [loop] at huv
      contradiction

private def raised (b : Bool) : Fin 3 := if b then 2 else 1

private lemma raised_ne_zero (b : Bool) : raised b ≠ 0 := by cases b <;> decide

private lemma raised_inj : Function.Injective raised := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

private theorem colorFromVertex {n : ℕ} (adj : Fin n → Fin n → Bool)
    (small : n ≤ 6) (loop : ∀ u, adj u u = false) (sym : ∀ u v, adj u v = adj v u)
    (v : Fin n) (deg : 3 ≤ (nbr adj v).card)
    (highOrBounded : 4 ≤ (nbr adj v).card ∨ ∀ u, (nbr adj u).card ≤ 3)
    (bip : ∃ col : Fin n → Bool,
      ∀ a b, adj v a = true → adj v b = true → adj a b = true → col a ≠ col b) :
    ∃ c : Fin n → Fin 3, ∀ u w, adj u w = true → c u ≠ c w := by
  let D := nbr adj v
  let E := Finset.univ \ insert v D
  have hvD : v ∉ D := by simp [D,loop v]
  have eInfo {u : Fin n} (hu : u ∈ E) : u ≠ v ∧ u ∉ D := by
    simpa [E] using hu
  have outside {u : Fin n} (hu : u ∉ D) : u = v ∨ u ∈ E := by
    by_cases e : u = v
    · exact Or.inl e
    · exact Or.inr (by simp [E,e,hu])
  have noEdgeV {u : Fin n} (hu : u ∉ D) : adj v u = false :=
    Bool.eq_false_of_not_eq_true (fun h => hu (memNbr.mpr h))
  have cardE : E.card ≤ 2 := by
    change 3 ≤ D.card at deg
    simp only [E, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hvD]
    omega
  obtain ⟨col,hbip⟩ := bip
  have good (a : Fin n) (ha : a ∈ D) (b : Fin n) (hb : b ∈ D) (e : adj a b = true) : col a ≠ col b :=
    hbip a b (memNbr.mp ha) (memNbr.mp hb) e
  by_cases adjacentOut : ∃ x ∈ E, ∃ y ∈ E, adj x y = true
  · obtain ⟨x,hx,y,hy,hxy⟩ := adjacentOut
    have hne : x ≠ y := by
      intro he
      subst y
      rw [loop] at hxy
      contradiction
    have two : 2 ≤ E.card := by
      have hsub : ({x,y} : Finset (Fin n)) ⊆ E := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have he := Finset.card_le_card hsub
      simpa [Finset.card_insert_of_notMem, hne] using he
    have bounded : ∀ u, (nbr adj u).card ≤ 3 := by
      rcases highOrBounded with large | bound
      · have he : E.card ≤ 1 := by
          change 4 ≤ D.card at large
          simp only [E, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hvD]
          omega
        omega
      · exact bound
    have dsize : D.card ≤ 3 := bounded v
    let bad (w : Fin n) := ∃ a ∈ D, ∃ b ∈ D,
      adj w a = true ∧ adj w b = true ∧ adj a b = true
    have cannotBoth : ¬ (bad x ∧ bad y) := by
      rintro ⟨⟨a,ha,b,hb,hxa,hxb,hab⟩,⟨c,hc,d,hd,hyc,hyd,hcd⟩⟩
      have hab' : a ≠ b := by
        intro he
        subst b
        rw [loop] at hab
        contradiction
      have hcd' : c ≠ d := by
        intro he
        subst d
        rw [loop] at hcd
        contradiction
      have common : ∃ z, (z = a ∨ z = b) ∧ (z = c ∨ z = d) := by
        by_contra! h
        have h₄ := cardFour ha hb hc hd hab'
          (h a (Or.inl rfl)).1 (h a (Or.inl rfl)).2
          (h b (Or.inr rfl)).1 (h b (Or.inr rfl)).2 hcd'
        omega
      obtain ⟨z,hz,hz'⟩ := common
      have hzD : z ∈ D := by rcases hz with rfl | rfl <;> assumption
      have hxz : adj x z = true := by rcases hz with rfl | rfl <;> assumption
      have hyz : adj y z = true := by rcases hz' with rfl | rfl <;> assumption
      have canPick : ∃ t ∈ D, adj z t = true := by
        rcases hz with hza | hzb
        · exact ⟨b,hb,by simpa only [hza] using hab⟩
        · exact ⟨a,ha,by simpa only [hzb] using (sym b a).trans hab⟩
      obtain ⟨t,htD,hzt⟩ := canPick
      have h₄ := cardFour (memNbr.mpr ((sym z v).trans (memNbr.mp hzD)))
        (memNbr.mpr ((sym z x).trans hxz)) (memNbr.mpr ((sym z y).trans hyz)) (memNbr.mpr hzt)
        (eInfo hx).1.symm (eInfo hy).1.symm (fun e => hvD (e.symm ▸ htD))
        hne (fun e => (eInfo hx).2 (e.symm ▸ htD)) (fun e => (eInfo hy).2 (e.symm ▸ htD))
      have h := bounded z
      omega
    have chooseGood : ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ ¬ bad y := by
      by_cases goodY : bad y
      · exact ⟨y,hy,x,hx,hne.symm,fun bx => cannotBoth ⟨bx,goodY⟩⟩
      · exact ⟨x,hx,y,hy,hne,goodY⟩
    clear hx hy hne hxy cannotBoth x y
    obtain ⟨x,hx,y,hy,hne,hgood⟩ := chooseGood
    have covers {u : Fin n} (hu : u ∈ E) : u = x ∨ u = y := by
      by_contra! h
      have hsub : ({u,x,y} : Finset (Fin n)) ⊆ E := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have h₃ := Finset.card_le_card hsub
      have h₁ : u ∉ ({x,y} : Finset (Fin n)) := by simp [h.1,h.2]
      have h₂ : x ∉ ({y} : Finset (Fin n)) := by simp [hne]
      rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
        Finset.card_singleton] at h₃
      omega
    let S := D.filter (fun u => adj y u = true)
    have hS (u : Fin n) : u ∈ S ↔ u ∈ D ∧ adj y u = true := by simp [S]
    have indep (a : Fin n) (ha : a ∈ S) (b : Fin n) (hb : b ∈ S) : adj a b = false := by
      obtain ⟨ha',ea⟩ := (hS a).mp ha
      obtain ⟨hb',eb⟩ := (hS b).mp hb
      exact Bool.eq_false_of_not_eq_true (fun e => hgood ⟨a,ha',b,hb',ea,eb,e⟩)
    let _ : Nonempty (Fin n) := ⟨v⟩
    obtain ⟨f,hf,hflat⟩ := alignOnSmall adj loop D S dsize (Finset.filter_subset _ _) indep col good
    have hxyColor (u : Fin n) (he : adj y u = true) : u ≠ y ∧
        (if u ∈ D then raised (f u) else 0) ≠ (2 : Fin 3) := by
      have hn : u ≠ y := by
        intro e
        subst u
        rw [loop] at he
        contradiction
      refine ⟨hn, ?_⟩
      by_cases hu : u ∈ D
      · simp [hu, hflat u ((hS u).mpr ⟨hu,he⟩), raised]
      · simp [hu]
    let c (u : Fin n) : Fin 3 := if u = y then 2 else if u ∈ D then raised (f u) else 0
    refine ⟨c, ?_⟩
    intro u w hw
    by_cases huy : u = y
    · subst u
      obtain ⟨hne',hcol⟩ := hxyColor w hw
      simpa [c,hne'] using hcol.symm
    by_cases hwy : w = y
    · subst w
      obtain ⟨hne',hcol⟩ := hxyColor u ((sym y u).trans hw)
      simpa [c,hne'] using hcol
    by_cases hu : u ∈ D <;> by_cases hwi : w ∈ D
    · simpa [c,huy,hwy,hu,hwi] using fun e => hf u hu w hwi hw (raised_inj e)
    · simpa [c,huy,hwy,hu,hwi] using raised_ne_zero (f u)
    · simpa [c,huy,hwy,hu,hwi] using (raised_ne_zero (f w)).symm
    · exfalso
      have uType := outside hu
      have wType := outside hwi
      rcases uType with rfl | h
      · rw [noEdgeV hwi] at hw
        contradiction
      · rcases wType with rfl | h'
        · rw [sym, noEdgeV hu] at hw
          contradiction
        · rcases covers h with rfl | rfl
          · rcases covers h' with rfl | rfl
            · rw [loop] at hw
              contradiction
            · exact hwy rfl
          · exact huy rfl
  · let c (u : Fin n) : Fin 3 := if u ∈ D then raised (col u) else 0
    refine ⟨c, ?_⟩
    intro u w hw
    by_cases hu : u ∈ D <;> by_cases hwi : w ∈ D
    · simpa [c,hu,hwi] using fun e => good u hu w hwi hw (raised_inj e)
    · simpa [c,hu,hwi] using raised_ne_zero (col u)
    · simpa [c,hu,hwi] using (raised_ne_zero (col w)).symm
    · exfalso
      rcases outside hu with rfl | h
      · rw [noEdgeV hwi] at hw
        contradiction
      · rcases outside hwi with rfl | h'
        · rw [sym, noEdgeV hu] at hw
          contradiction
        · exact adjacentOut ⟨u,h,w,h',hw⟩

end PEqualNP.Outside.L_lib_7417

open PEqualNP.Outside.L_lib_7417 in
theorem PEqualNP.Outside.L_lib_7417 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  n ≤ 6 →
  (∀ u : Fin n, adj u u = false) →
  (∀ u v : Fin n, adj u v = adj v u) →
  (∀ v : Fin n, ∃ col : Fin n → Bool,
    ∀ u w : Fin n, adj v u = true → adj v w = true → adj u w = true → col u ≠ col w) →
  ∃ c : Fin n → Fin 3, ∀ u v : Fin n, adj u v = true → c u ≠ c v := by
  intro n adj small loop sym bip
  by_cases high : ∃ u, 4 ≤ (nbr adj u).card
  · obtain ⟨v,hv⟩ := high
    exact colorFromVertex adj small loop sym v (by omega) (Or.inl hv) (bip v)
  · have bound (u : Fin n) : (nbr adj u).card ≤ 3 := by
      have h : ¬ 4 ≤ (nbr adj u).card := fun h => high ⟨u,h⟩
      omega
    by_cases medium : ∃ u, 3 ≤ (nbr adj u).card
    · obtain ⟨v,hv⟩ := medium
      exact colorFromVertex adj small loop sym v hv (Or.inr bound) (bip v)
    · apply greedy adj loop sym
      intro u
      have h : ¬ 3 ≤ (nbr adj u).card := fun h => medium ⟨u,h⟩
      omega
