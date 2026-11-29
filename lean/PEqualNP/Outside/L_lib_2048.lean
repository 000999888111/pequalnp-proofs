import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2048

abbrev Ctx (q : Nat) := Fin q × Fin q × Fin q
abbrev Row (q : Nat) := Fin q × Ctx q
abbrev Dir (q : Nat) := Fin q × Fin q

abbrev Hit {q : Nat} (b : Fin q) (c : Ctx q) : Prop :=
  c.2.2.val = (c.1.val * c.2.1.val + b.val) % q

abbrev Rel {q : Nat} (Y Z : Finset (Row q)) (p : Dir q) : Prop :=
  ∃ c : Ctx q, (p.1,c) ∈ Y ∧ (p.2,c) ∈ Z

abbrev Samples (q r P N : Nat) (cuts : Finset (Finset (Fin q))) : Prop :=
  ∃ Y Z : Finset (Row q), Y.card ≤ P ∧ Z.card ≤ N ∧
    (∀ w ∈ Y, Hit w.1 w.2) ∧ (∀ w ∈ Z, ¬ Hit w.1 w.2) ∧
    (∀ i j : Fin q, i ≠ j → Rel Y Z (i,j) ∨ Rel Y Z (j,i)) ∧
    ∀ U ∈ cuts, ∃ V : Finset (Fin q), V ⊆ U ∧ V.card = r ∧
      ∃ f : Fin q → Ctx q, ∀ i ∈ V, (i,f i) ∈ Y ∧
        ∀ j ∈ V, j ≠ i → (j,f i) ∈ Z

abbrev Budget (q r P N : Nat) (cuts : Finset (Finset (Fin q))) : Prop :=
  ∃ (A : Finset (Fin q)) (E : Finset (Finset (Fin q))),
    q ≤ A.card+1 ∧ A.card ≤ P ∧ Nat.choose q 2 + E.card ≤ N ∧
    (∀ edge ∈ E, edge.card = 2 ∧ edge ⊆ A) ∧
    ∀ U ∈ cuts, ∃ V : Finset (Fin q), V ⊆ U ∧ V ⊆ A ∧ V.card = r ∧
      ∀ i ∈ V, ∀ j ∈ V, i ≠ j → ({i,j} : Finset (Fin q)) ∈ E

def ends {q : Nat} (p : Dir q) : Finset (Fin q) := {p.1,p.2}

def edges (q : Nat) : Finset (Finset (Fin q)) := Finset.univ.powersetCard 2

lemma in_edges {q : Nat} {e : Finset (Fin q)} : e ∈ edges q ↔ e.card = 2 := by
  simp [edges, Finset.mem_powersetCard]

lemma edges_card (q : Nat) : (edges q).card = Nat.choose q 2 := by
  simp [edges, Finset.card_powersetCard]

lemma ends_swap {q : Nat} (p : Dir q) : ends p.swap = ends p :=
  Finset.pair_comm _ _

lemma ends_ne {q : Nat} {p : Dir q} {e : Finset (Fin q)}
    (he : e ∈ edges q) (hp : ends p = e) : p.1 ≠ p.2 := by
  have hc := in_edges.mp he
  rw [← hp] at hc
  intro h
  simp [ends,h] at hc

lemma ends_cases {q : Nat} {p : Dir q} {i j : Fin q}
    (h : ends p = {i,j}) : p = (i,j) ∨ p = (j,i) := by
  obtain ⟨x,y⟩ := p
  have hs : ({x,y} : Set (Fin q)) = {i,j} := by
    simpa [ends] using congrArg (fun s : Finset (Fin q) => (s : Set (Fin q))) h
  rcases Set.pair_eq_pair_iff.mp hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

lemma orient {q : Nat} (hq : 0 < q) (R : Dir q → Prop)
    (hR : ∀ i j : Fin q, i ≠ j → R (i,j) ∨ R (j,i)) :
    ∃ pick : Finset (Fin q) → Dir q, ∀ e ∈ edges q, ends (pick e) = e ∧ R (pick e) := by
  classical
  have H (e : Finset (Fin q)) : ∃ p : Dir q, e ∈ edges q → ends p = e ∧ R p := by
    by_cases he : e ∈ edges q
    · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (in_edges.mp he)
      rcases hR i j hij with h | h
      · exact ⟨(i,j), fun _ => ⟨rfl,h⟩⟩
      · exact ⟨(j,i), fun _ => ⟨Finset.pair_comm _ _,h⟩⟩
    · exact ⟨(⟨0,hq⟩,⟨0,hq⟩), fun h => (he h).elim⟩
  choose pick hp using H
  exact ⟨pick,hp⟩

def arcs {q : Nat} (pick : Finset (Fin q) → Dir q) (E : Finset (Finset (Fin q))) :
    Finset (Dir q) := ((edges q).image pick) ∪ E.image (fun e => (pick e).swap)

lemma double_count {q : Nat} {pick : Finset (Fin q) → Dir q}
    (hp : ∀ e ∈ edges q, ends (pick e) = e)
    (E : Finset (Finset (Fin q))) (he : E ⊆ edges q) :
    (arcs pick E).card = (edges q).card + E.card := by
  classical
  have hj : Set.InjOn pick (↑(edges q) : Set _) := by
    intro e he₁ f hf₁ h
    exact (hp e he₁).symm.trans ((congrArg ends h).trans (hp f hf₁))
  have hk : Set.InjOn (fun e => (pick e).swap) (↑E : Set _) := by
    intro e he₁ f hf₁ h
    exact hj (he he₁) (he hf₁) (Prod.swap_injective h)
  have hd : Disjoint ((edges q).image pick) (E.image (fun e => (pick e).swap)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z h₁ h₂
    obtain ⟨e,he₁,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨f,hf₁,hf⟩ := Finset.mem_image.mp h₂
    have hfe : f = e := calc
      f = ends (pick f) := (hp f (he hf₁)).symm
      _ = ends (pick f).swap := (ends_swap _).symm
      _ = ends (pick e) := congrArg ends hf
      _ = e := hp e he₁
    subst f
    exact ends_ne he₁ (hp e he₁) (congrArg Prod.fst hf).symm
  rw [arcs, Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn hj,
    Finset.card_image_of_injOn hk]

lemma directions {q : Nat} {pick : Finset (Fin q) → Dir q}
    (hp : ∀ e ∈ edges q, ends (pick e) = e)
    (E : Finset (Finset (Fin q))) {i j : Fin q} (hij : i ≠ j) :
    ((i,j) ∈ arcs pick E ∨ (j,i) ∈ arcs pick E) ∧
      ({i,j} ∈ E → (i,j) ∈ arcs pick E) := by
  classical
  let e : Finset (Fin q) := {i,j}
  have he : e ∈ edges q := in_edges.mpr (Finset.card_pair hij)
  have h₁ : pick e ∈ arcs pick E := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
  have h₂ (h : e ∈ E) : (pick e).swap ∈ arcs pick E :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,h,rfl⟩)
  rcases ends_cases (i := i) (j := j) (hp e he) with h | h
  · exact ⟨Or.inl (h ▸ h₁), fun _ => h ▸ h₁⟩
  · refine ⟨Or.inr (h ▸ h₁), fun heE => ?_⟩
    have ht := h₂ heE
    rw [h] at ht
    exact ht

lemma near_full {q : Nat} (A : Finset (Fin q)) :
    q ≤ A.card+1 ↔ ∀ i j : Fin q, i ≠ j → i ∈ A ∨ j ∈ A := by
  classical
  have hc : Aᶜ.card + A.card = q := by simp
  constructor
  · intro hn i j hij
    by_contra! h
    have h1 : Aᶜ.card ≤ 1 := by omega
    exact hij ((Finset.card_le_one.mp h1) i (Finset.mem_compl.mpr h.1)
      j (Finset.mem_compl.mpr h.2))
  · intro h
    have h1 : Aᶜ.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra hij
      rcases h i j hij with h₀ | h₀
      · exact (Finset.mem_compl.mp hi) h₀
      · exact (Finset.mem_compl.mp hj) h₀
    omega

lemma hit_unique {q : Nat} {i j : Fin q} {c : Ctx q}
    (hi : Hit i c) (hj : Hit j c) : i = j := by
  have h : (c.1.val*c.2.1.val+i.val) ≡ (c.1.val*c.2.1.val+j.val) [MOD q] :=
    hi.symm.trans hj
  exact Fin.ext ((Nat.ModEq.add_left_cancel' _ h).eq_of_lt_of_lt i.isLt j.isLt)

lemma witnesses_le {q : Nat} {Y Z : Finset (Row q)}
    (hY : ∀ w ∈ Y, Hit w.1 w.2) (D : Finset (Dir q))
    (hD : ∀ p ∈ D, Rel Y Z p) : D.card ≤ Z.card := by
  classical
  let c (p : Dir q) : Ctx q := if h : p ∈ D then (hD p h).choose else (p.1,p.1,p.1)
  have hc (p : Dir q) (hp : p ∈ D) : (p.1,c p) ∈ Y ∧ (p.2,c p) ∈ Z := by
    simpa [c,hp] using (hD p hp).choose_spec
  refine Finset.card_le_card_of_injOn (fun p => (p.2,c p)) (fun p hp => (hc p hp).2) ?_
  intro p hp v hv hh
  have ht : c p = c v := congrArg Prod.snd hh
  have hy : Hit v.1 (c p) := ht ▸ hY _ (hc v hv).1
  exact Prod.ext (hit_unique (hY _ (hc p hp).1) hy) (congrArg Prod.fst hh)

def canon {q : Nat} (i : Fin q) : Ctx q :=
  let z : Fin q := ⟨0,lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  (z,z,i)

lemma canon_hit {q : Nat} (i j : Fin q) : Hit j (canon i) ↔ j = i := by
  change (i.val = (0*0+j.val) % q) ↔ j = i
  rw [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt j.isLt]
  exact ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩

lemma forward {q r P N : Nat} {cuts : Finset (Finset (Fin q))}
    (hq : 2 ≤ q) : Samples q r P N cuts → Budget q r P N cuts := by
  classical
  rintro ⟨Y,Z,hP,hN,hY,_,hsep,hcut⟩
  let A := Y.image Prod.fst
  have pos {i : Fin q} {c : Ctx q} (h : (i,c) ∈ Y) : i ∈ A :=
    Finset.mem_image.mpr ⟨(i,c),h,rfl⟩
  obtain ⟨pick,hpick⟩ := orient (by omega : 0 < q) (Rel Y Z) hsep
  have hp (e) (he : e ∈ edges q) := (hpick e he).1
  let E := (edges q).filter (fun e => Rel Y Z (pick e).swap)
  have hsub : E ⊆ edges q := Finset.filter_subset _ _
  have hD (p) (hpD : p ∈ arcs pick E) : Rel Y Z p := by
    rcases Finset.mem_union.mp hpD with h | h
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact (hpick e he).2
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp he).2
  refine ⟨A,E,(near_full A).mpr ?_,Finset.card_image_le.trans hP,?_,?_,?_⟩
  · intro i j hij
    rcases hsep i j hij with ⟨c,hc,_⟩ | ⟨c,hc,_⟩
    · exact Or.inl (pos hc)
    · exact Or.inr (pos hc)
  · calc
      Nat.choose q 2 + E.card = (arcs pick E).card := by rw [double_count hp E hsub,edges_card]
      _ ≤ Z.card := witnesses_le hY _ hD
      _ ≤ N := hN
  · intro e he
    have hb := hpick e (hsub he)
    obtain ⟨c₁,hy₁,_⟩ := hb.2
    obtain ⟨c₂,hy₂,_⟩ := (Finset.mem_filter.mp he).2
    refine ⟨in_edges.mp (hsub he),?_⟩
    rw [← hb.1]
    exact Finset.insert_subset_iff.mpr ⟨pos hy₁,Finset.singleton_subset_iff.mpr (pos hy₂)⟩
  · intro U hU
    obtain ⟨V,hVU,hr,f,hf⟩ := hcut U hU
    refine ⟨V,hVU,(fun i hi => pos (hf i hi).1),hr,?_⟩
    intro i hi j hj hij
    let e : Finset (Fin q) := {i,j}
    have he : e ∈ edges q := in_edges.mpr (Finset.card_pair hij)
    refine Finset.mem_filter.mpr ⟨he,?_⟩
    change Rel Y Z (pick e).swap
    rcases ends_cases (i := i) (j := j) (hp e he) with h | h
    · rw [h]
      exact ⟨f j,(hf j hj).1,(hf j hj).2 i hi hij⟩
    · rw [h]
      exact ⟨f i,(hf i hi).1,(hf i hi).2 j hj hij.symm⟩

lemma backward {q r P N : Nat} {cuts : Finset (Finset (Fin q))}
    (hq : 2 ≤ q) : Budget q r P N cuts → Samples q r P N cuts := by
  classical
  rintro ⟨A,E,ha,hP,hN,hE,hcut⟩
  obtain ⟨pick,hpick⟩ := orient (by omega : 0 < q) (fun p => p.1 ∈ A) ((near_full A).mp ha)
  have hp (e) (he : e ∈ edges q) := (hpick e he).1
  have hsub : E ⊆ edges q := fun e he => in_edges.mpr (hE e he).1
  have hD (p) (hpD : p ∈ arcs pick E) : p.1 ≠ p.2 ∧ p.1 ∈ A := by
    rcases Finset.mem_union.mp hpD with h | h
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact ⟨ends_ne he (hp e he),(hpick e he).2⟩
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      have hh := hp e (hsub he)
      have hs : (pick e).2 ∈ ends (pick e) := by simp [ends]
      rw [hh] at hs
      exact ⟨(ends_ne (hsub he) hh).symm,(hE e he).2 hs⟩
  let Y : Finset (Row q) := A.image (fun i => (i,canon i))
  let Z : Finset (Row q) := (arcs pick E).image (fun p => (p.2,canon p.1))
  have ymem {i} (hi : i ∈ A) : (i,canon i) ∈ Y := Finset.mem_image.mpr ⟨i,hi,rfl⟩
  have zmem {i j} (hij : (i,j) ∈ arcs pick E) : (j,canon i) ∈ Z :=
    Finset.mem_image.mpr ⟨(i,j),hij,rfl⟩
  have wit {i j} (hij : (i,j) ∈ arcs pick E) : Rel Y Z (i,j) :=
    ⟨canon i,ymem (hD _ hij).2,zmem hij⟩
  refine ⟨Y,Z,Finset.card_image_le.trans hP,?_,?_,?_,?_,?_⟩
  · calc
      Z.card ≤ (arcs pick E).card := Finset.card_image_le
      _ = Nat.choose q 2 + E.card := by rw [double_count hp E hsub,edges_card]
      _ ≤ N := hN
  · intro w hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    exact (canon_hit i i).mpr rfl
  · intro w hw
    obtain ⟨p,hpD,rfl⟩ := Finset.mem_image.mp hw
    exact fun hh => (hD p hpD).1 ((canon_hit p.1 p.2).mp hh).symm
  · intro i j hij
    exact ((directions hp E hij).1).imp wit wit
  · intro U hU
    obtain ⟨V,hVU,hVA,hr,hV⟩ := hcut U hU
    refine ⟨V,hVU,hr,canon,?_⟩
    intro i hi
    refine ⟨ymem (hVA hi),?_⟩
    intro j hj hji
    exact zmem ((directions hp E hji.symm).2 (hV i hi j hj hji.symm))

end PEqualNP.Outside.L_lib_2048

theorem PEqualNP.Outside.L_lib_2048 : (∀ (q r P N : Nat) (cuts : Finset (Finset (Fin q))), 2 ≤ q → 2 ≤ r →
  let ctx := Fin q × Fin q × Fin q
  let row := Fin q × ctx
  let hit := fun (b : Fin q) (c : ctx) =>
    c.2.2.val = (c.1.val*c.2.1.val+b.val) % q
  (∃ Y Z : Finset row, Y.card ≤ P ∧ Z.card ≤ N ∧
    (∀ w ∈ Y, hit w.1 w.2) ∧ (∀ w ∈ Z, ¬ hit w.1 w.2) ∧
    (∀ i j : Fin q, i ≠ j →
      (∃ c : ctx, (i,c) ∈ Y ∧ (j,c) ∈ Z) ∨ (∃ c : ctx, (j,c) ∈ Y ∧ (i,c) ∈ Z)) ∧
    ∀ U ∈ cuts, ∃ V : Finset (Fin q), V ⊆ U ∧ V.card = r ∧
      ∃ f : Fin q → ctx, ∀ i ∈ V, (i,f i) ∈ Y ∧
        ∀ j ∈ V, j ≠ i → (j,f i) ∈ Z) ↔
  ∃ (A : Finset (Fin q)) (E : Finset (Finset (Fin q))),
    q ≤ A.card+1 ∧ A.card ≤ P ∧ Nat.choose q 2 + E.card ≤ N ∧
    (∀ edge ∈ E, edge.card = 2 ∧ edge ⊆ A) ∧
    ∀ U ∈ cuts, ∃ V : Finset (Fin q), V ⊆ U ∧ V ⊆ A ∧ V.card = r ∧
      ∀ i ∈ V, ∀ j ∈ V, i ≠ j → ({i,j} : Finset (Fin q)) ∈ E) := by
  intro q r P N cuts hq _
  exact ⟨PEqualNP.Outside.L_lib_2048.forward hq,PEqualNP.Outside.L_lib_2048.backward hq⟩
