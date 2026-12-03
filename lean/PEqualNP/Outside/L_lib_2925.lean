import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2925_aux

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Shore (n : ℕ) := Fin n ⊕ Fin n

def pos {n : ℕ} (s : Shore n) (u : Fin n) : Cell n := s.elim (fun i => (i,u)) (fun j => (u,j))

theorem posInj {n : ℕ} (s : Shore n) : Function.Injective (pos s) := by
  cases s <;> intro x y e <;> simpa [pos] using e

def coords {n : ℕ} (A : Finset (Cell n)) (s : Shore n) :=
  Finset.univ.filter (fun u => pos s u ∈ A)

theorem geom {n : ℕ} (s t : Shore n) (hne : s ≠ t) (x y u w : Fin n)
    (h : pos s x = pos t u) (g : pos s y = pos t w) : pos s x = pos s y := by
  cases s <;> cases t <;> simp_all [pos]

theorem lineCount {n : ℕ} (R : Finset (Cell n)) (s t : Shore n) (hne : s ≠ t) :
    (coords R s).card + (coords R t).card ≤ R.card + 1 := by
  classical
  let A := (coords R s).image (pos s)
  let B := (coords R t).image (pos t)
  have sub (z : Shore n) : (coords R z).image (pos z) ⊆ R := by
    rintro p hp
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hu).2
  have le := Finset.card_le_card (Finset.union_subset (sub s) (sub t))
  have small : (A ∩ B).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨ps,pt⟩ := Finset.mem_inter.mp hp
    obtain ⟨qs,qt⟩ := Finset.mem_inter.mp hq
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ps
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp qs
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp pt
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp qt
    exact geom s t hne x y u w hu.symm hw.symm
  change (A ∪ B).card ≤ _ at le
  have eq := Finset.card_union_add_card_inter A B
  have ha : A.card = (coords R s).card := Finset.card_image_of_injective _ (posInj s)
  have hb : B.card = (coords R t).card := Finset.card_image_of_injective _ (posInj t)
  omega

theorem rectCount {n d : ℕ} (E : Finset (Cell n)) (I J : Finset (Fin n))
    (miss : ∀ i : Fin n, (Finset.univ.filter fun j => (i,j) ∉ E).card ≤ d) :
    I.card * (J.card-d) ≤ ((I ×ˢ J).filter (fun p => p ∈ E)).card := by
  classical
  calc
    _ = ∑ _i ∈ I, (J.card-d) := by simp
    _ ≤ ∑ i ∈ I, (J.filter (fun j => (i,j) ∈ E)).card := by
      apply Finset.sum_le_sum
      intro i _
      have eq := Finset.card_filter_add_card_filter_not (s := J) (fun j => (i,j) ∈ E)
      have le : (J.filter (fun j => (i,j) ∉ E)).card ≤ d :=
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ J))).trans (miss i)
      omega
    _ = _ := by simp only [Finset.card_filter,Finset.sum_product]

theorem lineFull {n d : ℕ} (hn : 2*d+1 < n)
    (E R : Fin n → Fin n → Prop) [DecidableRel E]
    (miss : ∀ j, (Finset.univ.filter (fun i => ¬ E i j)).card ≤ d)
    (rect : ∀ i u j w, i ≠ u → j ≠ w → E i j → E i w → E u j → E u w →
      ¬ R i w → ¬ R u j → ¬ R u w → ¬ R i j)
    (i j : Fin n) (hp : E i j) (hr : R i j) (onlyRow : ∀ u w, R u w → u = i) :
    ∀ w, E i w → R i w := by
  classical
  intro w hw
  by_contra h
  have hjw : j ≠ w := fun e => h (e ▸ hr)
  let M := (Finset.univ.filter fun u => ¬ E u j) ∪ (Finset.univ.filter fun u => ¬ E u w)
  have le : M.card ≤ 2*d := (Finset.card_union_le ..).trans (by have := miss j; have := miss w; omega)
  have hu : (insert i M)ᶜ.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_compl,Fintype.card_fin]; have := Finset.card_insert_le i M; omega)
  obtain ⟨u,hu⟩ := hu
  have hy : u ≠ i ∧ E u j ∧ E u w := by simpa [M,not_or] using hu
  exact rect i u j w hy.1.symm hjw hp hw hy.2.1 hy.2.2 h
    (fun e => hy.1 (onlyRow u j e)) (fun e => hy.1 (onlyRow u w e)) hr

theorem locate {n d D t : ℕ} (hDt : D ≤ t*t) (hD : D+2+4*d+2*t ≤ 2*n)
    (hn : 3*d+2*t+2 ≤ n) (E R : Finset (Cell n)) (hRE : R ⊆ E) (hcR : R.card ≤ D)
    (miss : ∀ s : Shore n, (Finset.univ.filter fun u => pos s u ∉ E).card ≤ d)
    (rect : ∀ i i' j j' : Fin n, i ≠ i' → j ≠ j' →
      (i,j) ∈ E → (i,j') ∈ E → (i',j) ∈ E → (i',j') ∈ E →
      (i,j') ∉ R → (i',j) ∉ R → (i',j') ∉ R → (i,j) ∉ R) :
    ∀ p ∈ R, ∃ s : Shore n, (s = Sum.inl p.1 ∨ s = Sum.inr p.2) ∧
      (∀ u, pos s u ∈ E → pos s u ∈ R) ∧
      (∀ z : Shore n, (∀ u, pos z u ∈ E → pos z u ∈ R) → z = s) := by
  classical
  let good := fun s : Shore n => coords (E \ R) s
  let heavy := fun s => (good s).card ≤ d+t
  have big (s : Shore n) (hs : heavy s) : n ≤ (coords R s).card + 2*d + t := by
    have eq := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun u => pos s u ∈ E)
    have eq' := Finset.card_filter_add_card_filter_not (s := coords E s) (fun u => pos s u ∈ R)
    have aa : (coords E s).filter (fun u => pos s u ∈ R) = coords R s := by
      ext u; simp [coords]; exact fun h => hRE h
    have bb : (coords E s).filter (fun u => pos s u ∉ R) = good s := by ext u; simp [good,coords]
    rw [aa,bb] at eq'
    change (coords E s).card + _ = _ at eq
    simp only [Finset.card_univ,Fintype.card_fin] at eq
    have := miss s
    change (good s).card ≤ d+t at hs
    omega
  have uniq (s z : Shore n) (hs : heavy s) (hz : heavy z) : s = z := by
    by_contra ne
    have := lineCount R s z ne
    have := big s hs
    have := big z hz
    omega
  have own (i j : Fin n) (hp : (i,j) ∈ R) : heavy (.inl i) ∨ heavy (.inr j) := by
    by_contra! h
    let I := good (.inr j)
    let J := good (.inl i)
    have hi : d+t < I.card := Nat.lt_of_not_ge h.2
    have hj : d+t < J.card := Nat.lt_of_not_ge h.1
    have sub : ((I ×ˢ J).filter (fun p => p ∈ E)) ⊆ R := by
      rintro ⟨u,w⟩ mem
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp mem
      obtain ⟨hu,hw⟩ := Finset.mem_product.mp hm
      have eu := Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).2
      have ew := Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).2
      change (u,j) ∈ E ∧ (u,j) ∉ R at eu
      change (i,w) ∈ E ∧ (i,w) ∉ R at ew
      by_contra no
      exact rect i u j w (fun e => eu.2 (e ▸ hp)) (fun e => ew.2 (e ▸ hp))
        (hRE hp) ew.1 eu.1 he ew.2 eu.2 no hp
    have count := (rectCount E I J (fun i => miss (.inl i))).trans (Finset.card_le_card sub)
    have strict := Nat.mul_self_lt_mul_self (show t < t+1 by omega)
    have low := Nat.mul_le_mul (show t+1 ≤ I.card by omega) (show t+1 ≤ J.card-d by omega)
    omega
  have heavyFull (s : Shore n) (h : ∀ u, pos s u ∈ E → pos s u ∈ R) : heavy s := by
    have e : good s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have g := Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).2
      exact g.2 (h u g.1)
    change (good s).card ≤ _
    simp [e]
  intro p hp
  obtain ⟨i,j⟩ := p
  rcases own i j hp with hs | hs
  · refine ⟨.inl i, Or.inl rfl, ?_,fun z hz => uniq z _ (heavyFull z hz) hs⟩
    apply lineFull (by omega : 2*d+1 < n) (fun u w => (u,w) ∈ E) (fun u w => (u,w) ∈ R)
      (fun j => miss (.inr j)) rect i j (hRE hp) hp
    intro u w hu
    rcases own u w hu with h | h
    · exact Sum.inl.inj (uniq _ _ h hs)
    · cases uniq _ _ h hs
  · refine ⟨.inr j, Or.inr rfl, ?_,fun z hz => uniq z _ (heavyFull z hz) hs⟩
    apply lineFull (by omega : 2*d+1 < n) (fun u w => (w,u) ∈ E) (fun u w => (w,u) ∈ R)
      (fun i => miss (.inl i)) (fun i u j w hi hj p q r s a b c => rect j w i u hj hi p r q s b a c)
      j i (hRE hp) hp
    intro w u hu
    rcases own u w hu with h | h
    · cases uniq _ _ h hs
    · exact Sum.inr.inj (uniq _ _ h hs)

theorem labeling :
∀ n m d D t : ℕ, D ≤ t*t → D+2+4*d+2*t ≤ 2*n → 3*d+2*t+2 ≤ n →
  ∀ (E : Finset (Fin n × Fin n)) (L : Fin n × Fin n → Finset (Fin m)),
    (∀ p ∈ E, (L p).card = 2) →
    (∀ p ∈ E, ∀ q ∈ E, L p = L q → p = q) →
    (∀ i : Fin n, ((Finset.univ : Finset (Fin n)).filter (fun j => (i,j) ∉ E)).card ≤ d) →
    (∀ j : Fin n, ((Finset.univ : Finset (Fin n)).filter (fun i => (i,j) ∉ E)).card ≤ d) →
    (∀ h : Fin m, (E.filter (fun p => h ∈ L p)).card ≤ D) →
    (∀ (h : Fin m) (i i' j j' : Fin n), i ≠ i' → j ≠ j' →
      (i,j) ∈ E → (i,j') ∈ E → (i',j) ∈ E → (i',j') ∈ E →
      h ∉ L (i,j') → h ∉ L (i',j) → h ∉ L (i',j') → h ∉ L (i,j)) →
    ∃ name : (Fin n ⊕ Fin n) ↪ Fin m, ∀ p ∈ E,
      L p = {name (Sum.inl p.1), name (Sum.inr p.2)} := by
  classical
  intro n m d D t hDt hD hn E L hc hin mr mc hocc hrect
  let full := fun (s : Shore n) (h : Fin m) => ∀ u, pos s u ∈ E → h ∈ L (pos s u)
  have miss (s : Shore n) : (Finset.univ.filter fun u => pos s u ∉ E).card ≤ d := by
    cases s with
    | inl i => exact mr i
    | inr j => exact mc j
  have dense (s : Shore n) : 1 < (coords E s).card := by
    have eq := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun u => pos s u ∈ E)
    change (coords E s).card + _ = _ at eq
    simp only [Finset.card_univ,Fintype.card_fin] at eq
    have := miss s
    omega
  have owner (p : Cell n) (hp : p ∈ E) (h : Fin m) (hh : h ∈ L p) :
      ∃ s : Shore n, (s = Sum.inl p.1 ∨ s = Sum.inr p.2) ∧ full s h ∧ ∀ z, full z h → z = s := by
    let R := E.filter fun q => h ∈ L q
    have eq (s : Shore n) : full s h ↔ ∀ u, pos s u ∈ E → pos s u ∈ R := by
      exact ⟨fun hf u hu => Finset.mem_filter.mpr ⟨hu,hf u hu⟩,fun hr u hu => (Finset.mem_filter.mp (hr u hu)).2⟩
    obtain ⟨s,hs,hf,hu⟩ := locate hDt hD hn E R (Finset.filter_subset ..) (hocc h) miss (by
      intro i u j w hi hj p q r s a b c
      simpa only [R,Finset.mem_filter,p,true_and] using
        hrect h i u j w hi hj p q r s (fun e => a (Finset.mem_filter.mpr ⟨q,e⟩))
          (fun e => b (Finset.mem_filter.mpr ⟨r,e⟩)) (fun e => c (Finset.mem_filter.mpr ⟨s,e⟩))) p
      (Finset.mem_filter.mpr ⟨hp,hh⟩)
    exact ⟨s,hs,(eq s).2 hf,fun z hz => hu z ((eq z).1 hz)⟩
  have unique (s : Shore n) (x y : Fin m) (hx : full s x) (hy : full s y) : x = y := by
    by_contra ne
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (dense s)
    have eq (u : Fin n) (hu : u ∈ coords E s) : ({x,y} : Finset _) = L (pos s u) := by
      have mem := (Finset.mem_filter.mp hu).2
      exact Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,hx u mem,hy u mem])
        (by simp [hc _ mem,ne])
    exact hab (posInj s (hin _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 ((eq a ha).symm.trans (eq b hb))))
  have existsName (s : Shore n) : ∃ x, full s x := by
    obtain ⟨u,hu,_,_,_⟩ := Finset.one_lt_card.mp (dense s)
    let p := pos s u
    have hp : p ∈ E := (Finset.mem_filter.mp hu).2
    obtain ⟨x,y,ne,hl⟩ := Finset.card_eq_two.mp (hc p hp)
    obtain ⟨sx,ex,hx,_⟩ := owner p hp x (by simp [hl])
    obtain ⟨sy,ey,hy,_⟩ := owner p hp y (by simp [hl])
    have diff : sx ≠ sy := fun e => ne (unique sy x y (e ▸ hx) hy)
    have e : s = sx ∨ s = sy := by
      cases s <;> dsimp [p,pos] at ex ey <;> rcases ex with rfl | rfl <;> rcases ey with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (diff rfl)
    rcases e with rfl | rfl
    · exact ⟨x,hx⟩
    · exact ⟨y,hy⟩
  choose f hf using existsName
  have inj : Function.Injective f := by
    intro s z eq
    obtain ⟨u,hu,_,_,_⟩ := Finset.one_lt_card.mp (dense s)
    have hp := (Finset.mem_filter.mp hu).2
    obtain ⟨o,_,_,ho⟩ := owner (pos s u) hp (f s) (hf s u hp)
    exact (ho s (hf s)).trans (ho z (eq ▸ hf z)).symm
  refine ⟨⟨f,inj⟩,fun p hp => ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨s,hs,h,_⟩ := owner p hp x hx
    rcases hs with rfl | rfl
    · exact Finset.mem_insert.mpr (Or.inl (unique _ _ _ h (hf _)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (unique _ _ _ h (hf _))))
  · rw [hc p hp]
    simpa using Finset.card_insert_le (f (.inl p.1)) {f (.inr p.2)}

end PEqualNP.Outside.L_lib_2925_aux

theorem PEqualNP.Outside.L_lib_2925 :
∀ n m d D t : ℕ, D ≤ t*t → D+2+4*d+2*t ≤ 2*n → 3*d+2*t+2 ≤ n →
  ∀ (E : Finset (Fin n × Fin n)) (L : Fin n × Fin n → Finset (Fin m)),
    (∀ p ∈ E, (L p).card = 2) →
    (∀ p ∈ E, ∀ q ∈ E, L p = L q → p = q) →
    (∀ i : Fin n, ((Finset.univ : Finset (Fin n)).filter (fun j => (i,j) ∉ E)).card ≤ d) →
    (∀ j : Fin n, ((Finset.univ : Finset (Fin n)).filter (fun i => (i,j) ∉ E)).card ≤ d) →
    (∀ h : Fin m, (E.filter (fun p => h ∈ L p)).card ≤ D) →
    (∀ (h : Fin m) (i i' j j' : Fin n), i ≠ i' → j ≠ j' →
      (i,j) ∈ E → (i,j') ∈ E → (i',j) ∈ E → (i',j') ∈ E →
      h ∉ L (i,j') → h ∉ L (i',j) → h ∉ L (i',j') → h ∉ L (i,j)) →
    ∃ name : (Fin n ⊕ Fin n) ↪ Fin m, ∀ p ∈ E,
      L p = {name (Sum.inl p.1), name (Sum.inr p.2)} := by
  exact L_lib_2925_aux.labeling
