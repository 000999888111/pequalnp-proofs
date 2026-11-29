import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61157

open scoped BigOperators

abbrev Free {A P : Type} (f : P ↪ A) := { a : A // a ∉ Set.range f }

noncomputable def splitAt {A P : Type} (f : P ↪ A) : P ⊕ Free f ≃ A := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range f))

theorem split_inl {A P : Type} (f : P ↪ A) (x : P) : splitAt f (.inl x) = f x := by
  classical
  rfl

theorem split_inr {A P : Type} (f : P ↪ A) (x : Free f) : splitAt f (.inr x) = x.val := by
  classical
  rfl

noncomputable def restrictPins {A B P : Type} {f : P ↪ A} {g : P ↪ B}
    (π : {e : A ≃ B // ∀ p, e (f p) = g p}) : Free f ≃ Free g where
  toFun x := ⟨π.val x.val,by
    rintro ⟨p,hp⟩
    exact x.property ⟨p,π.val.injective ((π.property p).trans hp)⟩⟩
  invFun y := ⟨π.val.symm y.val,by
    rintro ⟨p,hp⟩
    have eq := congrArg π.val hp
    rw [π.val.apply_symm_apply,π.property] at eq
    exact y.property ⟨p,eq⟩⟩
  left_inv x := Subtype.ext (π.val.symm_apply_apply x.val)
  right_inv y := Subtype.ext (π.val.apply_symm_apply y.val)

noncomputable def extendPins {A B P : Type} (f : P ↪ A) (g : P ↪ B)
    (e : Free f ≃ Free g) : {π : A ≃ B // ∀ p, π (f p) = g p} := by
  let π := (splitAt f).symm.trans ((Equiv.sumCongr (Equiv.refl P) e).trans (splitAt g))
  refine ⟨π,?_⟩
  intro p
  have h : (splitAt f).symm (f p) = .inl p := by rw [← split_inl,Equiv.symm_apply_apply]
  change splitAt g (Equiv.sumCongr (Equiv.refl P) e ((splitAt f).symm (f p))) = g p
  rw [h]
  exact split_inl g p

theorem extend_free {A B P : Type} (f : P ↪ A) (g : P ↪ B) (e : Free f ≃ Free g) (a : Free f) :
    (extendPins f g e).val a.val = (e a).val := by
  have h : (splitAt f).symm a.val = Sum.inr a := by rw [← split_inr,Equiv.symm_apply_apply]
  change splitAt g (Equiv.sumCongr (Equiv.refl P) e ((splitAt f).symm a.val)) = _
  rw [h]
  exact split_inr g (e a)

noncomputable def pinEquiv {A B P : Type} (f : P ↪ A) (g : P ↪ B) :
    {π : A ≃ B // ∀ p, π (f p) = g p} ≃ (Free f ≃ Free g) where
  toFun := restrictPins
  invFun := extendPins f g
  left_inv π := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    obtain ⟨u,rfl⟩ := (splitAt f).surjective a
    cases u with
    | inl p => rw [split_inl,(extendPins f g _).property,π.property]
    | inr a => rw [split_inr,extend_free]; rfl
  right_inv e := by
    apply Equiv.ext
    intro a
    apply Subtype.ext
    exact extend_free f g e a

theorem card_free {A P : Type} [Fintype A] [Fintype P] (f : P ↪ A) [Fintype (Free f)] :
    Fintype.card P+Fintype.card (Free f) = Fintype.card A := by
  simpa only [Fintype.card_sum] using Fintype.card_congr (splitAt f)

noncomputable def rankPins {A P : Type} [Fintype A] [Fintype P] (f : P ↪ A)
    [Fintype (Free f)] {s : ℕ} (hs : Fintype.card A = s) : A ≃ Fin s :=
  (splitAt f).symm.trans
    ((Equiv.sumCongr (Fintype.equivFin P) (Fintype.equivFin (Free f))).trans
      (finSumFinEquiv.trans (finCongr ((card_free f).trans hs))))

theorem rank_at_pin {A P : Type} [Fintype A] [Fintype P] (f : P ↪ A)
    [Fintype (Free f)] {s : ℕ} (hs : Fintype.card A = s) (p : P) :
    (rankPins f hs (f p)).val = (Fintype.equivFin P p).val := by
  have h : (splitAt f).symm (f p) = .inl p := by rw [← split_inl,Equiv.symm_apply_apply]
  change (finCongr ((card_free f).trans hs) (finSumFinEquiv (Equiv.sumCongr (Fintype.equivFin P)
    (Fintype.equivFin (Free f)) ((splitAt f).symm (f p))))).val = _
  rw [h]
  rfl

theorem ranks_cover {A P : Type} [Fintype A] [Fintype P] (f : P ↪ A)
    [Fintype (Free f)] {s : ℕ} (hs : Fintype.card A = s) (i : Fin s)
    (h : i.val < Fintype.card P) : ∃ p, rankPins f hs (f p) = i := by
  let p := (Fintype.equivFin P).symm ⟨i.val,h⟩
  exact ⟨p,Fin.ext (by rw [rank_at_pin]; simp [p])⟩

def Avoid {A B P : Type} (f : P ↪ A) (g : P ↪ B) (π : A ≃ B) : Prop :=
  ∀ p, π (f p) ≠ g p

def FixedAvoid (s d : ℕ) (π : Equiv.Perm (Fin s)) : Prop :=
  ∀ i : Fin s, i.val < d → π i ≠ i

noncomputable def counted {X : Type} [Fintype X] (P : X → Prop) : ℕ :=
  (@Finset.filter X P (fun x => Classical.propDecidable _) Finset.univ).card

noncomputable def count (s d : ℕ) : ℕ := counted (FixedAvoid s d)

noncomputable def cardsEquiv {A B : Type} {s : ℕ}
    (e : A ≃ Fin s) (f : B ≃ Fin s) : (A ≃ B) ≃ Equiv.Perm (Fin s) where
  toFun π := e.symm.trans (π.trans f)
  invFun π := e.trans (π.trans f.symm)
  left_inv π := by ext a; simp
  right_inv π := by ext a; simp

theorem avoids_rank {A B P : Type} [Fintype A] [Fintype B] [Fintype P]
    (f : P ↪ A) (g : P ↪ B) [Fintype (Free f)] [Fintype (Free g)]
    {s : ℕ} (ha : Fintype.card A = s) (hb : Fintype.card B = s) (π : A ≃ B) :
    Avoid f g π ↔ FixedAvoid s (Fintype.card P) (cardsEquiv (rankPins f ha) (rankPins g hb) π) := by
  constructor
  · intro H i hi
    obtain ⟨p,rfl⟩ := ranks_cover f ha i hi
    intro eq
    apply H p
    apply (rankPins g hb).injective
    have ranks : rankPins f ha (f p) = rankPins g hb (g p) := Fin.ext (by rw [rank_at_pin,rank_at_pin])
    change rankPins g hb (π ((rankPins f ha).symm (rankPins f ha (f p)))) = rankPins f ha (f p) at eq
    rw [Equiv.symm_apply_apply] at eq
    exact eq.trans ranks
  · intro H p eq
    apply H (rankPins f ha (f p)) (by rw [rank_at_pin]; exact ((Fintype.equivFin P) p).isLt)
    have ranks : rankPins f ha (f p) = rankPins g hb (g p) := Fin.ext (by rw [rank_at_pin,rank_at_pin])
    change rankPins g hb (π ((rankPins f ha).symm (rankPins f ha (f p)))) = rankPins f ha (f p)
    rw [Equiv.symm_apply_apply,eq]
    exact ranks.symm

theorem card_avoid {A B P : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype P]
    (f : P ↪ A) (g : P ↪ B) [Fintype (Free f)] [Fintype (Free g)]
    {s : ℕ} (ha : Fintype.card A = s) (hb : Fintype.card B = s) :
    counted (Avoid f g) = count s (Fintype.card P) := by
  classical
  let e := (cardsEquiv (rankPins f ha) (rankPins g hb)).subtypeEquiv (avoids_rank f g ha hb)
  have h := Fintype.card_congr e
  simpa [count,counted,Fintype.card_subtype] using h

theorem rotate_fixed_free {s : ℕ} (hs : 2 ≤ s) (i : Fin s) : finRotate s i ≠ i := by
  obtain ⟨n,rfl⟩ : ∃ n,s=n+1 := ⟨s-1,by omega⟩
  intro e
  by_cases last : i = Fin.last n
  · subst i
    simp only [finRotate_last] at e
    have h := congrArg Fin.val e
    change 0 = n at h
    omega
  · have h := congrArg Fin.val e
    rw [coe_finRotate_of_ne_last last] at h
    omega

theorem count_positive {s d : ℕ} (hs : 2 ≤ s) : 0 < count s d := by
  unfold count counted
  apply Finset.card_pos.mpr
  refine ⟨finRotate s,?_⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact fun i _ => rotate_fixed_free hs i

theorem count_strict {s d e : ℕ} (hs : 3 ≤ s) (he : e ≤ s) (lt : d < e) :
    count s e < count s d := by
  unfold count counted
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  have sub : ∀ π : Equiv.Perm (Fin s), FixedAvoid s e π → FixedAvoid s d π :=
    fun π h i hi => h i (hi.trans lt)
  refine ⟨?_,?_⟩
  · intro π h
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
    exact sub π h
  · intro eq
    let x : Fin s := ⟨d,by omega⟩
    let pin : Fin 1 ↪ Fin s := ⟨fun _ => x,fun a b _ => Subsingleton.elim a b⟩
    have hC := card_free pin
    simp only [Fintype.card_fin] at hC
    let c := Fintype.equivFin (Free pin)
    have hn : 2 ≤ Fintype.card (Free pin) := by omega
    let dp : Equiv.Perm (Free pin) := c.trans ((finRotate _).trans c.symm)
    let π := (extendPins pin pin dp).val
    have hp : FixedAvoid s d π := by
      intro i hi hh
      have ni : i ∉ Set.range pin := by
        rintro ⟨p,hp⟩
        have h := congrArg Fin.val hp
        change d = i.val at h
        omega
      let z : Free pin := ⟨i,ni⟩
      have dz : (dp z).val = z.val := (extend_free pin pin dp z).symm.trans hh
      have eqz : dp z = z := Subtype.ext dz
      have eqc : finRotate _ (c z) = c z := by simpa [dp] using congrArg c eqz
      exact rotate_fixed_free hn _ eqc
    have hm : π ∈ @Finset.filter _ (FixedAvoid s d) (fun q => Classical.propDecidable _) Finset.univ :=
      (@Finset.mem_filter _ (FixedAvoid s d) (fun q => Classical.propDecidable _) Finset.univ π).mpr
        ⟨Finset.mem_univ _,hp⟩
    have hm' : π ∈ @Finset.filter _ (FixedAvoid s e) (fun q => Classical.propDecidable _) Finset.univ := by
      rw [eq]
      exact hm
    have bad := (@Finset.mem_filter _ (FixedAvoid s e) (fun q => Classical.propDecidable _) Finset.univ π).mp hm'
    have fixed : π x = x := (extendPins pin pin dp).property 0
    exact bad.2 x lt fixed

def Rook {A B : Type} (D : Finset (A × B)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x.1 = y.1 ∨ x.2 = y.2 → x = y

def Ban {A B : Type} (D : Finset (A × B)) (π : A ≃ B) : Prop :=
  ∀ p ∈ D, π p.1 ≠ p.2

noncomputable def freeHoles {A B P : Type} (D : Finset (A × B)) (f : P ↪ A) (g : P ↪ B) :
    Finset (A × B) :=
  @Finset.filter _ (fun p => p.1 ∉ Set.range f ∧ p.2 ∉ Set.range g)
    (fun p => Classical.propDecidable _) D

theorem mem_freeHoles {A B P : Type} (D : Finset (A × B)) (f : P ↪ A) (g : P ↪ B) (p : A × B) :
    p ∈ freeHoles D f g ↔ p ∈ D ∧ p.1 ∉ Set.range f ∧ p.2 ∉ Set.range g := by
  exact @Finset.mem_filter _ _ (fun p => Classical.propDecidable _) D p

def leftHole {A B P : Type} {D : Finset (A × B)} (hD : Rook D) (f : P ↪ A) (g : P ↪ B) :
    (freeHoles D f g) ↪ Free f where
  toFun := fun p => ⟨p.val.1,((mem_freeHoles D f g p.val).mp p.property).2.1⟩
  inj' := fun p q h => Subtype.ext (hD _ ((mem_freeHoles _ _ _ _).mp p.property).1 _
    ((mem_freeHoles _ _ _ _).mp q.property).1 (Or.inl (congrArg Subtype.val h)))

def rightHole {A B P : Type} {D : Finset (A × B)} (hD : Rook D) (f : P ↪ A) (g : P ↪ B) :
    (freeHoles D f g) ↪ Free g where
  toFun := fun p => ⟨p.val.2,((mem_freeHoles D f g p.val).mp p.property).2.2⟩
  inj' := fun p q h => Subtype.ext (hD _ ((mem_freeHoles _ _ _ _).mp p.property).1 _
    ((mem_freeHoles _ _ _ _).mp q.property).1 (Or.inr (congrArg Subtype.val h)))

theorem freeHoles_card {A B P : Type} [Fintype (A × B)] {D : Finset (A × B)}
    (hD : Rook D) (f : P ↪ A) (g : P ↪ B) [Fintype (Free f)] :
    (freeHoles D f g).card ≤ Fintype.card (Free f) := by
  classical
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective (leftHole hD f g) (leftHole hD f g).injective

theorem ban_restrict {A B P : Type} {D : Finset (A × B)} (hD : Rook D) {f : P ↪ A} {g : P ↪ B}
    (noPin : ∀ p, (f p,g p) ∉ D) (π : {e : A ≃ B // ∀ p, e (f p) = g p}) :
    Ban D π.val ↔ Avoid (leftHole hD f g) (rightHole hD f g) (restrictPins π) := by
  constructor
  · intro h p hp
    exact h p.val ((mem_freeHoles D f g p.val).mp p.property).1 (congrArg Subtype.val hp)
  · intro h z hz eq
    have left : z.1 ∉ Set.range f := by
      rintro ⟨p,hp⟩
      have hq : g p = z.2 := by rw [← π.property p,hp,eq]
      have e : (f p,g p) = z := Prod.ext hp hq
      exact noPin p (e ▸ hz)
    have right : z.2 ∉ Set.range g := by
      rintro ⟨p,hp⟩
      have hq : f p = z.1 := π.val.injective ((π.property p).trans (hp.trans eq.symm))
      have e : (f p,g p) = z := Prod.ext hq hp
      exact noPin p (e ▸ hz)
    let u : freeHoles D f g := ⟨z,(mem_freeHoles D f g z).mpr ⟨hz,left,right⟩⟩
    exact h u (Subtype.ext eq)

def ForceAvoid {A B P : Type} (D : Finset (A × B)) (f : P ↪ A) (g : P ↪ B)
    (π : A ≃ B) : Prop := Ban D π ∧ ∀ p, π (f p) = g p

noncomputable def forceEquiv {A B P : Type} {D : Finset (A × B)} (hD : Rook D) (f : P ↪ A) (g : P ↪ B)
    (noPin : ∀ p, (f p,g p) ∉ D) :
    {e : A ≃ B // ForceAvoid D f g e} ≃
      {e : Free f ≃ Free g // Avoid (leftHole hD f g) (rightHole hD f g) e} where
  toFun p :=
    ⟨restrictPins ⟨p.val,p.property.2⟩,(ban_restrict hD noPin ⟨p.val,p.property.2⟩).1 p.property.1⟩
  invFun e :=
    let p := extendPins f g e.val
    ⟨p.val,⟨(ban_restrict hD noPin p).2 (by
      have eq := (pinEquiv f g).right_inv e.val
      change restrictPins (extendPins f g e.val) = e.val at eq
      rw [eq]
      exact e.property),p.property⟩⟩
  left_inv p := by
    apply Subtype.ext
    change (extendPins f g (restrictPins ⟨p.val,p.property.2⟩)).val = p.val
    exact congrArg (fun q : {π : A ≃ B // ∀ i, π (f i) = g i} => q.val)
      ((pinEquiv f g).left_inv ⟨p.val,p.property.2⟩)
  right_inv e := Subtype.ext ((pinEquiv f g).right_inv e.val)

theorem forced_count {A B P : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {D : Finset (A × B)}
    (hD : Rook D) (f : P ↪ A) (g : P ↪ B) (noPin : ∀ p, (f p,g p) ∉ D)
    [Fintype (Free f)] [Fintype (Free g)] {s : ℕ}
    (hf : Fintype.card (Free f) = s) (hg : Fintype.card (Free g) = s) :
    counted (ForceAvoid D f g) = count s (freeHoles D f g).card := by
  classical
  have he := Fintype.card_congr (forceEquiv hD f g noPin)
  have h := card_avoid (leftHole hD f g) (rightHole hD f g) hf hg
  simpa [counted,Fintype.card_subtype] using (he.trans (by simpa [counted,Fintype.card_subtype] using h))

abbrev Board (n : ℕ) := Finset (Fin n × Fin n)
abbrev Probe (n : ℕ) := Option (Fin n × Fin n)

def addMargin {n : ℕ} : (Fin n × Fin n) ↪ (Fin (n+1) × Fin (n+1)) :=
  Function.Embedding.prodMap Fin.castSuccEmb Fin.castSuccEmb

def interior {n : ℕ} (D : Board n) : Finset (Fin (n+1) × Fin (n+1)) := D.map addMargin

theorem rook_interior {n : ℕ} {D : Board n} (h : Rook D) : Rook (interior D) := by
  rintro _ hx _ hy eq
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
  apply congrArg addMargin
  apply h a ha b hb
  rcases eq with eq|eq
  · exact Or.inl (Fin.castSuccEmb.injective eq)
  · exact Or.inr (Fin.castSuccEmb.injective eq)

theorem ban_interior {n : ℕ} (D : Board n) (π : Equiv.Perm (Fin (n+1))) :
    Ban (interior D) π ↔ ∀ p ∈ D, π p.1.castSucc ≠ p.2.castSucc := by
  constructor
  · intro h p hp
    exact h _ (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact h _ hq

def basePin (n : ℕ) : Fin 1 ↪ Fin (n+1) :=
  ⟨fun _ => Fin.last n,fun a b _ => Subsingleton.elim a b⟩

def crossPin {n : ℕ} (x : Fin n) (side : Bool) : Bool ↪ Fin (n+1) where
  toFun b := if b = side then x.castSucc else Fin.last n
  inj' := by
    intro a b e
    cases side <;> cases a <;> cases b <;> simp_all [Fin.castSucc_ne_last] <;>
      exact (Fin.castSucc_ne_last x) e.symm

theorem free_base_pin {n : ℕ} (x : Fin n) : x.castSucc ∉ Set.range (basePin n) := by
  rintro ⟨b,hb⟩
  exact Fin.castSucc_ne_last x hb.symm

theorem free_cross_pin {n : ℕ} (x z : Fin n) (side : Bool) :
    x.castSucc ∉ Set.range (crossPin z side) ↔ x ≠ z := by
  constructor
  · intro h eq
    subst z
    exact h ⟨side,by change (if side = side then x.castSucc else Fin.last n) = x.castSucc; simp⟩
  · intro h
    rintro ⟨b,hb⟩
    change (if b = side then z.castSucc else Fin.last n) = x.castSucc at hb
    split at hb
    · exact h (Fin.castSuccEmb.injective hb.symm)
    · exact Fin.castSucc_ne_last x hb.symm

theorem base_forbidden {n : ℕ} (D : Board n) (x : Fin 1) :
    (basePin n x,basePin n x) ∉ interior D := by
  intro h
  obtain ⟨p,_,e⟩ := Finset.mem_map.mp h
  exact Fin.castSucc_ne_last p.1 (congrArg Prod.fst e)

theorem cross_forbidden {n : ℕ} (D : Board n) (z : Fin n × Fin n) (b : Bool) :
    (crossPin z.1 false b,crossPin z.2 true b) ∉ interior D := by
  intro h
  obtain ⟨p,_,e⟩ := Finset.mem_map.mp h
  cases b
  · apply Fin.castSucc_ne_last p.2
    exact congrArg Prod.snd e
  · apply Fin.castSucc_ne_last p.1
    exact congrArg Prod.fst e

noncomputable def remaining {n : ℕ} (D : Board n) (z : Probe n) : Board n :=
  match z with
  | none => D
  | some p => @Finset.filter _ (fun u => u.1 ≠ p.1 ∧ u.2 ≠ p.2)
      (fun u => Classical.propDecidable _) D

theorem base_freeHoles {n : ℕ} (D : Board n) :
    freeHoles (interior D) (basePin n) (basePin n) = interior D := by
  ext p
  rw [mem_freeHoles]
  constructor
  · exact And.left
  · intro h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h
    exact ⟨Finset.mem_map.mpr ⟨q,hq,rfl⟩,free_base_pin q.1,free_base_pin q.2⟩

theorem cross_freeHoles {n : ℕ} (D : Board n) (z : Fin n × Fin n) :
    freeHoles (interior D) (crossPin z.1 false) (crossPin z.2 true) = interior (remaining D (some z)) := by
  ext p
  rw [mem_freeHoles]
  constructor
  · rintro ⟨hp,hl,hr⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hp
    apply Finset.mem_map.mpr
    refine ⟨u,?_,rfl⟩
    exact (@Finset.mem_filter _ _ (fun u => Classical.propDecidable _) D u).mpr
      ⟨hu,(free_cross_pin _ _ _).mp hl,(free_cross_pin _ _ _).mp hr⟩
  · intro h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
    have ha := @Finset.mem_filter _ (fun v => v.1 ≠ z.1 ∧ v.2 ≠ z.2) (fun v => Classical.propDecidable _) D u
    obtain ⟨he,hl,hr⟩ := ha.mp hu
    exact ⟨Finset.mem_map.mpr ⟨u,he,rfl⟩,(free_cross_pin _ _ _).mpr hl,(free_cross_pin _ _ _).mpr hr⟩

noncomputable def probe {n : ℕ} (D : Board n) (k : Probe n) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun π : Equiv.Perm (Fin (n+1)) =>
    (∀ p ∈ D, π p.1.castSucc ≠ p.2.castSucc) ∧
    ((k = none ∧ π (Fin.last n) = Fin.last n) ∨
      ∃ z : Fin n × Fin n, k = some z ∧ π z.1.castSucc = Fin.last n ∧
        π (Fin.last n) = z.2.castSucc))).card

def probeSize {n : ℕ} : Probe n → ℕ
  | none => n
  | some _ => n-1

theorem base_force {n : ℕ} (D : Board n) :
    probe D none = counted (ForceAvoid (interior D) (basePin n) (basePin n)) := by
  unfold probe counted
  apply congrArg Finset.card
  ext π
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  simp [ForceAvoid,ban_interior,basePin]
  intro _
  rfl

theorem cross_force {n : ℕ} (D : Board n) (z : Fin n × Fin n) :
    probe D (some z) = counted (ForceAvoid (interior D) (crossPin z.1 false) (crossPin z.2 true)) := by
  unfold probe counted
  apply congrArg Finset.card
  ext π
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  simp only [ForceAvoid,ban_interior,Option.some_ne_none,false_and,false_or,Option.some.injEq]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨z,rfl,h₁,h₂⟩ b
    cases b
    · exact h₁
    · exact h₂
  · intro h
    exact ⟨z,rfl,h false,h true⟩

theorem probe_formula {n : ℕ} {D : Board n} (hD : Rook D) (k : Probe n) :
    probe D k = count (probeSize k) (remaining D k).card := by
  classical
  cases k with
  | none =>
    have h := card_free (basePin n)
    simp only [Fintype.card_fin] at h
    have card : Fintype.card (Free (basePin n)) = n := by omega
    have e := forced_count (rook_interior hD) (basePin n) (basePin n) (base_forbidden D) card card
    rw [base_force,e,base_freeHoles,interior,Finset.card_map]
    rfl
  | some z =>
    have hr := card_free (crossPin z.1 false)
    have hc := card_free (crossPin z.2 true)
    simp only [Fintype.card_bool,Fintype.card_fin] at hr hc
    have cr : Fintype.card (Free (crossPin z.1 false)) = n-1 := by omega
    have cc : Fintype.card (Free (crossPin z.2 true)) = n-1 := by omega
    have e := forced_count (rook_interior hD) _ _ (cross_forbidden D z) cr cc
    rw [cross_force,e,cross_freeHoles,interior,Finset.card_map]
    rfl

theorem probeBound {n : ℕ} {D : Board n} (hD : Rook D) (k : Probe n) :
    (remaining D k).card ≤ probeSize k := by
  classical
  cases k with
  | none =>
    have h := card_free (basePin n)
    simp only [Fintype.card_fin] at h
    have card : Fintype.card (Free (basePin n)) = n := by omega
    have h := freeHoles_card (rook_interior hD) (basePin n) (basePin n)
    rwa [base_freeHoles,interior,Finset.card_map,card] at h
  | some z =>
    have h := card_free (crossPin z.1 false)
    simp only [Fintype.card_bool,Fintype.card_fin] at h
    have card : Fintype.card (Free (crossPin z.1 false)) = n-1 := by omega
    have h := freeHoles_card (rook_interior hD) (crossPin z.1 false) (crossPin z.2 true)
    rwa [cross_freeHoles,interior,Finset.card_map,card] at h

theorem probe_eq_rem {n : ℕ} (hn : 4 ≤ n) {D E : Board n} (hd : Rook D) (he : Rook E) (k : Probe n) :
    probe D k = probe E k ↔ (remaining D k).card = (remaining E k).card := by
  rw [probe_formula hd,probe_formula he]
  have hs : 3 ≤ probeSize k := by cases k <;> simp [probeSize] <;> omega
  constructor
  · intro eq
    rcases lt_trichotomy (remaining D k).card (remaining E k).card with lt|eq'|gt
    · exact False.elim ((ne_of_gt (count_strict hs (probeBound he k) lt)) eq)
    · exact eq'
    · exact False.elim ((ne_of_lt (count_strict hs (probeBound hd k) gt)) eq)
  · exact fun eq => congrArg (count _) eq

open scoped BigOperators

noncomputable def select {X : Type} (S : Finset X) (P : X → Prop) : Finset X :=
  @Finset.filter X P (fun x => Classical.propDecidable _) S

theorem mem_select {X : Type} (S : Finset X) (P : X → Prop) (x : X) :
    x ∈ select S P ↔ x ∈ S ∧ P x :=
  @Finset.mem_filter X P (fun x => Classical.propDecidable _) S x

noncomputable def flag {X : Type} (S : Finset X) (x : X) : ℤ :=
  @ite ℤ (x ∈ S) (Classical.propDecidable _) 1 0

theorem flag_bounds {X : Type} (S : Finset X) (x : X) : 0 ≤ flag S x ∧ flag S x ≤ 1 := by
  by_cases h : x ∈ S <;> simp [flag,h]

theorem flag_sums {X : Type} [Fintype X] (S : Finset X) : ∑ x : X, flag S x = S.card := by
  classical
  have e : select Finset.univ (fun x => x ∈ S) = S := by ext; simp [mem_select]
  have hh : ((select Finset.univ (fun x => x ∈ S)).card : ℤ) = ∑ x : X, flag S x := by
    letI : DecidablePred (fun x => x ∈ S) := fun x => Classical.propDecidable _
    exact Finset.natCast_card_filter (R:=ℤ) _ _
  rw [e] at hh
  exact hh.symm

noncomputable def rowSet {n : ℕ} (D : Board n) := D.image Prod.fst
noncomputable def colSet {n : ℕ} (D : Board n) := D.image Prod.snd

theorem row_card {n : ℕ} {D : Board n} (hD : Rook D) : (rowSet D).card = D.card := by
  unfold rowSet
  exact Finset.card_image_of_injOn (fun x hx y hy e => hD x hx y hy (Or.inl e))

theorem col_card {n : ℕ} {D : Board n} (hD : Rook D) : (colSet D).card = D.card := by
  unfold colSet
  exact Finset.card_image_of_injOn (fun x hx y hy e => hD x hx y hy (Or.inr e))

theorem row_present {n : ℕ} {D : Board n} {r c : Fin n} (h : (r,c) ∈ D) : r ∈ rowSet D :=
  Finset.mem_image.mpr ⟨(r,c),h,rfl⟩

theorem col_present {n : ℕ} {D : Board n} {r c : Fin n} (h : (r,c) ∈ D) : c ∈ colSet D :=
  Finset.mem_image.mpr ⟨(r,c),h,rfl⟩

theorem row_cell_unique {n : ℕ} {D : Board n} (hD : Rook D) {r c : Fin n} (h : (r,c) ∈ D) :
    ∀ z, (r,z) ∈ D ↔ z = c := by
  intro z
  constructor
  · intro hz
    exact congrArg Prod.snd (hD (r,z) hz (r,c) h (Or.inl rfl))
  · rintro rfl
    exact h

theorem col_cell_unique {n : ℕ} {D : Board n} (hD : Rook D) {r c : Fin n} (h : (r,c) ∈ D) :
    ∀ z, (z,c) ∈ D ↔ z = r := by
  intro z
  constructor
  · intro hz
    exact congrArg Prod.fst (hD (z,c) hz (r,c) h (Or.inr rfl))
  · rintro rfl
    exact h

theorem row_cell_sum {n : ℕ} {D : Board n} (hD : Rook D) (r : Fin n) :
    ∑ c : Fin n, flag D (r,c) = flag (rowSet D) r := by
  classical
  by_cases hr : r ∈ rowSet D
  · obtain ⟨⟨r',c⟩,hc,e⟩ := Finset.mem_image.mp hr
    change r' = r at e
    subst r'
    simp [flag,row_cell_unique hD hc,hr]
  · have no (c : Fin n) : (r,c) ∉ D := fun h => hr (row_present h)
    simp [flag,no,hr]

theorem col_cell_sum {n : ℕ} {D : Board n} (hD : Rook D) (c : Fin n) :
    ∑ r : Fin n, flag D (r,c) = flag (colSet D) c := by
  classical
  by_cases hc : c ∈ colSet D
  · obtain ⟨⟨r,c'⟩,hr,e⟩ := Finset.mem_image.mp hc
    change c' = c at e
    subst c'
    simp [flag,col_cell_unique hD hr,hc]
  · have no (r : Fin n) : (r,c) ∉ D := fun h => hc (col_present h)
    simp [flag,no,hc]

noncomputable def rowPart {n : ℕ} (D : Board n) (r : Fin n) : Board n :=
  select D (fun p => p.1 = r)

noncomputable def colPart {n : ℕ} (D : Board n) (c : Fin n) : Board n :=
  select D (fun p => p.2 = c)

theorem row_part_card {n : ℕ} {D : Board n} (hd : Rook D) (r : Fin n) :
    ((rowPart D r).card : ℤ) = flag (rowSet D) r := by
  by_cases hr : r ∈ rowSet D
  · obtain ⟨p,hp,e⟩ := Finset.mem_image.mp hr
    have eq : rowPart D r = {p} := by
      ext q
      simp only [rowPart,mem_select,Finset.mem_singleton]
      exact ⟨fun h => hd q h.1 p hp (Or.inl (h.2.trans e.symm)),
        fun e' => e'.symm ▸ ⟨hp,e⟩⟩
    simp [eq,flag,hr]
  · have eq : rowPart D r = ∅ := by
      ext q
      simp only [rowPart,mem_select,Finset.notMem_empty,iff_false]
      exact fun h => hr (Finset.mem_image.mpr ⟨q,h.1,h.2⟩)
    simp [eq,flag,hr]

theorem col_part_card {n : ℕ} {D : Board n} (hd : Rook D) (c : Fin n) :
    ((colPart D c).card : ℤ) = flag (colSet D) c := by
  by_cases hc : c ∈ colSet D
  · obtain ⟨p,hp,e⟩ := Finset.mem_image.mp hc
    have eq : colPart D c = {p} := by
      ext q
      simp only [colPart,mem_select,Finset.mem_singleton]
      exact ⟨fun h => hd q h.1 p hp (Or.inr (h.2.trans e.symm)),
        fun e' => e'.symm ▸ ⟨hp,e⟩⟩
    simp [eq,flag,hc]
  · have eq : colPart D c = ∅ := by
      ext q
      simp only [colPart,mem_select,Finset.notMem_empty,iff_false]
      exact fun h => hc (Finset.mem_image.mpr ⟨q,h.1,h.2⟩)
    simp [eq,flag,hc]

theorem part_inter {n : ℕ} (D : Board n) (r c : Fin n) :
    (((rowPart D r) ∩ (colPart D c)).card : ℤ) = flag D (r,c) := by
  have eq : rowPart D r ∩ colPart D c = select {(r,c)} (fun p => p ∈ D) := by
    ext p
    simp only [rowPart,colPart,mem_select,Finset.mem_inter,Finset.mem_singleton,Prod.ext_iff]
    tauto
  rw [eq]
  by_cases h : (r,c) ∈ D
  · have eq : select {(r,c)} (fun p => p ∈ D) = {(r,c)} := by
      ext p
      simp only [mem_select,Finset.mem_singleton]
      exact ⟨And.left,fun e => ⟨e,e.symm ▸ h⟩⟩
    simp [eq,flag,h]
  · have eq : select {(r,c)} (fun p => p ∈ D) = ∅ := by
      ext p
      simp only [mem_select,Finset.mem_singleton,Finset.notMem_empty,iff_false]
      rintro ⟨rfl,hp⟩
      exact h hp
    simp [eq,flag,h]

theorem rem_card {n : ℕ} {D : Board n} (hd : Rook D) (r c : Fin n) :
    ((remaining D (some (r,c))).card : ℤ) =
      D.card - flag (rowSet D) r - flag (colSet D) c + flag D (r,c) := by
  let U := rowPart D r ∪ colPart D c
  have hsub : U ⊆ D := by
    intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact ((mem_select _ _ _).mp h).1
    · exact ((mem_select _ _ _).mp h).1
  have eq : remaining D (some (r,c)) = D \ U := by
    ext p
    simp only [remaining,Finset.mem_filter,Finset.mem_sdiff,U,Finset.mem_union,rowPart,colPart,mem_select]
    tauto
  rw [eq]
  have hu := Finset.card_sdiff_add_card_eq_card hsub
  have hInt := Finset.card_union_add_card_inter (rowPart D r) (colPart D c)
  change U.card + ((rowPart D r) ∩ (colPart D c)).card = _ at hInt
  have hu' := congrArg (fun k : ℕ => (k : ℤ)) hu
  have hi' := congrArg (fun k : ℕ => (k : ℤ)) hInt
  simp only [Nat.cast_add,row_part_card hd,col_part_card hd,part_inter] at hu' hi'
  omega

noncomputable def mass {n : ℕ} (D E : Board n) : ℤ := (D.card : ℤ)-E.card
noncomputable def rowDiff {n : ℕ} (D E : Board n) (r : Fin n) : ℤ := flag (rowSet D) r-flag (rowSet E) r
noncomputable def colDiff {n : ℕ} (D E : Board n) (c : Fin n) : ℤ := flag (colSet D) c-flag (colSet E) c
noncomputable def cellDiff {n : ℕ} (D E : Board n) (r c : Fin n) : ℤ := flag D (r,c)-flag E (r,c)

noncomputable def delta {n : ℕ} (D E : Board n) (r c : Fin n) : ℤ :=
  mass D E-rowDiff D E r-colDiff D E c+cellDiff D E r c

theorem delta_eq {n : ℕ} {D E : Board n} (hd : Rook D) (he : Rook E) (r c : Fin n) :
    delta D E r c = (remaining D (some (r,c))).card - ((remaining E (some (r,c))).card : ℤ) := by
  rw [rem_card hd,rem_card he]
  simp only [delta,mass,rowDiff,colDiff,cellDiff]
  ring

theorem row_diff_sum {n : ℕ} {D E : Board n} (hd : Rook D) (he : Rook E) :
    ∑ r : Fin n, rowDiff D E r = mass D E := by
  simp [rowDiff,Finset.sum_sub_distrib,flag_sums,row_card hd,row_card he,mass]

theorem col_diff_sum {n : ℕ} {D E : Board n} (hd : Rook D) (he : Rook E) :
    ∑ c : Fin n, colDiff D E c = mass D E := by
  simp [colDiff,Finset.sum_sub_distrib,flag_sums,col_card hd,col_card he,mass]

theorem row_delta_sum {n : ℕ} {D E : Board n} (hd : Rook D) (he : Rook E) (r : Fin n) :
    ∑ c : Fin n, delta D E r c = (n-1 : ℤ)*(mass D E-rowDiff D E r) := by
  simp only [delta,Finset.sum_add_distrib,Finset.sum_sub_distrib,col_diff_sum hd he]
  have eq : ∑ c : Fin n, cellDiff D E r c = rowDiff D E r := by
    simp [cellDiff,Finset.sum_sub_distrib,row_cell_sum hd,row_cell_sum he,rowDiff]
  rw [eq]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem col_delta_sum {n : ℕ} {D E : Board n} (hd : Rook D) (he : Rook E) (c : Fin n) :
    ∑ r : Fin n, delta D E r c = (n-1 : ℤ)*(mass D E-colDiff D E c) := by
  have eq : ∑ r : Fin n, cellDiff D E r c = colDiff D E c := by
    simp [cellDiff,Finset.sum_sub_distrib,col_cell_sum hd,col_cell_sum he,colDiff]
  have eq' (r : Fin n) : delta D E r c = (mass D E-colDiff D E c)-rowDiff D E r+cellDiff D E r c := by
    unfold delta
    ring
  simp only [eq',Finset.sum_add_distrib,Finset.sum_sub_distrib,row_diff_sum hd he]
  rw [eq]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem total_delta {n : ℕ} {D E : Board n} (hd : Rook D) (he : Rook E) :
    ∑ p : Fin n × Fin n, delta D E p.1 p.2 = (n-1 : ℤ)^2*mass D E := by
  rw [Fintype.sum_prod_type]
  simp only [row_delta_sum hd he,← Finset.mul_sum,Finset.sum_sub_distrib,row_diff_sum hd he,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

open scoped BigOperators

theorem flags_dom {n : ℕ} (D : Board n) (r c : Fin n) :
    flag D (r,c) ≤ flag (rowSet D) r ∧ flag D (r,c) ≤ flag (colSet D) c := by
  by_cases h : (r,c) ∈ D
  · have hr := row_present h
    have hc := col_present h
    simp [flag,h,hr,hc]
  · exact ⟨by simpa [flag,h] using (flag_bounds (rowSet D) r).1,
      by simpa [flag,h] using (flag_bounds (colSet D) c).1⟩

theorem delta_bound {n : ℕ} (D E : Board n) (r c : Fin n) :
    |delta D E r c| ≤ |mass D E|+2 := by
  have aux (S : Board n) :
      0 ≤ flag (rowSet S) r+flag (colSet S) c-flag S (r,c) ∧
      flag (rowSet S) r+flag (colSet S) c-flag S (r,c) ≤ 2 := by
    have h := flags_dom S r c
    have h1 := flag_bounds (rowSet S) r
    have h2 := flag_bounds (colSet S) c
    have h3 := flag_bounds S (r,c)
    omega
  have hD := aux D
  have hE := aux E
  have hu := le_abs_self (mass D E)
  have hl := neg_abs_le (mass D E)
  rw [abs_le]
  simp only [delta,rowDiff,colDiff,cellDiff]
  omega

theorem rowDiff_bounds {n : ℕ} (D E : Board n) (r : Fin n) :
    -1 ≤ rowDiff D E r ∧ rowDiff D E r ≤ 1 := by
  have hD := flag_bounds (rowSet D) r
  have hE := flag_bounds (rowSet E) r
  unfold rowDiff
  omega

theorem colDiff_bounds {n : ℕ} (D E : Board n) (c : Fin n) :
    -1 ≤ colDiff D E c ∧ colDiff D E c ≤ 1 := by
  have hD := flag_bounds (colSet D) c
  have hE := flag_bounds (colSet E) c
  unfold colDiff
  omega

theorem delta_double {n : ℕ} {D E : Board n} (ha : mass D E = 0) (r c : Fin n) :
    (delta D E r c = 2 → rowDiff D E r = -1 ∧ colDiff D E c = -1) ∧
    (delta D E r c = -2 → rowDiff D E r = 1 ∧ colDiff D E c = 1) := by
  have hD := flags_dom D r c
  have hE := flags_dom E r c
  have h := rowDiff_bounds D E r
  have h' := colDiff_bounds D E c
  have h1 := flag_bounds (rowSet D) r
  have h2 := flag_bounds (colSet D) c
  have h3 := flag_bounds D (r,c)
  have h4 := flag_bounds (rowSet E) r
  have h5 := flag_bounds (colSet E) c
  have h6 := flag_bounds E (r,c)
  simp only [delta,ha,rowDiff,colDiff,cellDiff]
  omega

noncomputable def nonzero {X : Type} [Fintype X] (f : X → ℤ) : Finset X := select Finset.univ (fun x => f x ≠ 0)

@[simp] theorem mem_nonzero {X : Type} [Fintype X] (f : X → ℤ) (x : X) :
    x ∈ nonzero f ↔ f x ≠ 0 := by simp [nonzero,mem_select]

theorem sum_nonzero {X : Type} [Fintype X] (f : X → ℤ) :
    ∑ x ∈ nonzero f, f x = ∑ x : X, f x := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ h
  simpa using h

theorem abs_sum_nonzero {X : Type} [Fintype X] (f : X → ℤ) (b : ℤ)
    (hf : ∀ x, |f x| ≤ b) : |∑ x : X, f x| ≤ (nonzero f).card*b := by
  rw [← sum_nonzero f]
  calc
    _ ≤ ∑ x ∈ nonzero f, |f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ nonzero f, b := Finset.sum_le_sum (fun x _ => hf x)
    _ = _ := by simp [nsmul_eq_mul]

noncomputable def changes {n : ℕ} (D E : Board n) : Board n :=
  nonzero (fun p : Fin n × Fin n => delta D E p.1 p.2)

noncomputable def changesRow {n : ℕ} (D E : Board n) (r : Fin n) : Board n :=
  (nonzero (delta D E r)).map ⟨fun c => (r,c),fun _ _ e => congrArg Prod.snd e⟩

theorem mem_changesRow {n : ℕ} (D E : Board n) (r : Fin n) (p : Fin n × Fin n) :
    p ∈ changesRow D E r ↔ p.1 = r ∧ p ∈ changes D E := by
  simp only [changesRow,changes,Finset.mem_map,mem_nonzero]
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨rfl,hc⟩
  · rintro ⟨e,h⟩
    exact ⟨p.2,by simpa [e] using h,Prod.ext e.symm rfl⟩

theorem row_abs_bound {n : ℕ} {D E : Board n} (hd : Rook D) (he : Rook E)
    (ha : mass D E = 0) (r : Fin n) :
    |((n : ℤ)-1)*(-rowDiff D E r)| ≤ 2*(changesRow D E r).card := by
  have e := abs_sum_nonzero (delta D E r) 2 (fun c => by simpa [ha] using delta_bound D E r c)
  rw [row_delta_sum hd he r,ha,zero_sub] at e
  simpa [changesRow,mul_comm] using e

theorem mass_many {n : ℕ} (hn : 4 ≤ n) {D E : Board n} (hd : Rook D) (he : Rook E)
    (ha : mass D E ≠ 0) :
    3 ≤ (changes D E).card ∧ (5 ≤ n → 4 ≤ (changes D E).card) := by
  have h := abs_sum_nonzero (fun p : Fin n × Fin n => delta D E p.1 p.2)
    (|mass D E|+2) (fun p => delta_bound D E p.1 p.2)
  rw [total_delta hd he,abs_mul,abs_of_nonneg (sq_nonneg _)] at h
  change ((n : ℤ)-1)^2*|mass D E| ≤ ((changes D E).card : ℤ)*(|mass D E|+2) at h
  have hpos : 1 ≤ |mass D E| := by
    have hne := abs_ne_zero.mpr ha
    have hn := abs_nonneg (mass D E)
    omega
  have scalar (b : ℤ) (hb : 0 ≤ b) (hn' : b ≤ (n : ℤ)-1) :
      b^2*|mass D E| ≤ ((n : ℤ)-1)^2*|mass D E| :=
    mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  constructor
  · by_contra! hsmall
    have h' : ((changes D E).card : ℤ) ≤ 2 := by exact_mod_cast (by omega : (changes D E).card ≤ 2)
    have a := (scalar 3 (by decide) (by omega)).trans h
    have b := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ |mass D E|+2)
    linarith [a.trans b]
  · intro hn'
    by_contra! hsmall
    have h' : ((changes D E).card : ℤ) ≤ 3 := by exact_mod_cast (by omega : (changes D E).card ≤ 3)
    have a := (scalar 4 (by decide) (by omega)).trans h
    have b := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ |mass D E|+2)
    linarith [a.trans b]

theorem row_opposites {n : ℕ} {D E : Board n} (hd : Rook D) (he : Rook E)
    (ha : mass D E = 0) (hr : ∃ r, rowDiff D E r ≠ 0) :
    ∃ r s, rowDiff D E r = 1 ∧ rowDiff D E s = -1 := by
  have hs := row_diff_sum hd he
  rw [ha] at hs
  have positive : (∃ r, rowDiff D E r = 1) := by
    by_contra! none
    obtain ⟨r,hr⟩ := hr
    have all (s : Fin n) : rowDiff D E s ≤ 0 := by have h := rowDiff_bounds D E s; have := none s; omega
    have neg : rowDiff D E r = -1 := by have := rowDiff_bounds D E r; have := all r; omega
    have h := Finset.single_le_sum (f:=fun i => -rowDiff D E i) (s:=Finset.univ)
      (fun i _ => neg_nonneg.mpr (all i)) (Finset.mem_univ r)
    rw [Finset.sum_neg_distrib,hs,neg] at h
    omega
  have negative : (∃ r, rowDiff D E r = -1) := by
    by_contra! none
    obtain ⟨r,hr⟩ := positive
    have all (s : Fin n) : 0 ≤ rowDiff D E s := by have h := rowDiff_bounds D E s; have := none s; omega
    have h := Finset.single_le_sum (f:=rowDiff D E) (s:=Finset.univ)
      (fun i _ => all i) (Finset.mem_univ r)
    rw [hs,hr] at h
    omega
  obtain ⟨r,hr⟩ := positive
  obtain ⟨s,hs⟩ := negative
  exact ⟨r,s,hr,hs⟩

theorem two_rows {n : ℕ} {D E : Board n} {r s : Fin n} (ne : r ≠ s) :
    (changesRow D E r).card + (changesRow D E s).card ≤ (changes D E).card := by
  have dis : Disjoint (changesRow D E r) (changesRow D E s) := by
    rw [Finset.disjoint_left]
    intro p hr hs
    exact ne (((mem_changesRow _ _ _ _).mp hr).1.symm.trans ((mem_changesRow _ _ _ _).mp hs).1)
  rw [← Finset.card_union_of_disjoint dis]
  apply Finset.card_le_card
  intro p hp
  rcases Finset.mem_union.mp hp with hp|hp
  · exact ((mem_changesRow _ _ _ _).mp hp).2
  · exact ((mem_changesRow _ _ _ _).mp hp).2

theorem split_small_rows {n : ℕ} (hn : 4 ≤ n) {D E : Board n} (hd : Rook D) (he : Rook E)
    (ha : mass D E = 0) (r s : Fin n) (hr : rowDiff D E r = 1) (hs : rowDiff D E s = -1) :
    2 ≤ (changesRow D E r).card ∧ 2 ≤ (changesRow D E s).card ∧
    (changesRow D E r).card+(changesRow D E s).card ≤ (changes D E).card := by
  have npos : 0 ≤ (n : ℤ)-1 := by omega
  have h1 := row_abs_bound hd he ha r
  rw [hr,abs_mul,abs_of_nonneg npos] at h1
  have h2 := row_abs_bound hd he ha s
  rw [hs,abs_mul,abs_of_nonneg npos] at h2
  norm_num at h1 h2
  have ne : r ≠ s := by
    rintro rfl
    rw [hr] at hs
    omega
  exact ⟨by omega,by omega,two_rows ne⟩

theorem row_changes_many {n : ℕ} (hn : 4 ≤ n) {D E : Board n} (hd : Rook D) (he : Rook E)
    (ha : mass D E = 0) (hr : ∃ r, rowDiff D E r ≠ 0) : 4 ≤ (changes D E).card := by
  obtain ⟨r,s,hr,hs⟩ := row_opposites hd he ha hr
  obtain ⟨h1,h2,h3⟩ := split_small_rows hn hd he ha r s hr hs
  omega

open scoped BigOperators

theorem small_rows_fixed {n : ℕ} (hn : 5 ≤ n) {D E : Board n} (hd : Rook D) (he : Rook E)
    (ha : mass D E = 0) (hsmall : (changes D E).card ≤ 4) : ∀ r, rowDiff D E r = 0 := by
  by_contra! hnon
  obtain ⟨r,s,hr,hs⟩ := row_opposites hd he ha hnon
  obtain ⟨lr,ls,hboth⟩ := split_small_rows (by omega) hd he ha r s hr hs
  have cr : (changesRow D E r).card = 2 := by omega
  have cs : (changesRow D E s).card = 2 := by omega
  have nr : r ≠ s := by rintro rfl; rw [hr] at hs; omega
  have dis : Disjoint (changesRow D E r) (changesRow D E s) := by
    rw [Finset.disjoint_left]
    intro p h₁ h₂
    exact nr (((mem_changesRow _ _ _ _).mp h₁).1.symm.trans ((mem_changesRow _ _ _ _).mp h₂).1)
  have all : changesRow D E r ∪ changesRow D E s = changes D E := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      rcases Finset.mem_union.mp hp with h|h
      · exact ((mem_changesRow _ _ _ _).mp h).2
      · exact ((mem_changesRow _ _ _ _).mp h).2
    · rw [Finset.card_union_of_disjoint dis,cr,cs]
      exact hsmall
  have npos : 0 ≤ (n : ℤ)-1 := by omega
  have size := row_abs_bound hd he ha r
  rw [hr,cr,abs_mul,abs_of_nonneg npos] at size
  norm_num at size
  have n5 : (n : ℤ) = 5 := by omega
  have saturate {u : Fin n} (hc : (changesRow D E u).card = 2)
      (hu : rowDiff D E u = 1 ∨ rowDiff D E u = -1)
      (v : Fin n) (hv : delta D E u v ≠ 0) :
      delta D E u v = -2*rowDiff D E u := by
    have c2 : (nonzero (delta D E u)).card = 2 := by simpa [changesRow] using hc
    obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp c2
    have hsum := row_delta_sum hd he u
    rw [← sum_nonzero (delta D E u),eq,Finset.sum_pair ne,ha,n5] at hsum
    norm_num at hsum
    have da : |delta D E u a| ≤ 2 := by simpa [ha] using delta_bound D E u a
    have db : |delta D E u b| ≤ 2 := by simpa [ha] using delta_bound D E u b
    rw [abs_le] at da db
    have hv' := (mem_nonzero (delta D E u) v).mpr hv
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at hv'
    rcases hv' with rfl|rfl <;> rcases hu with h|h <;> rw [h] at hsum ⊢ <;> omega
  have live : (nonzero (delta D E r)).Nonempty := by
    apply Finset.card_pos.mp
    simpa [changesRow] using (show 0 < (changesRow D E r).card by omega)
  obtain ⟨c,hc⟩ := live
  have hrc := (mem_nonzero (delta D E r) c).1 hc
  have drc : delta D E r c = -2 := by simpa [hr] using saturate cr (Or.inl hr) c hrc
  have colSign : colDiff D E c = 1 := ((delta_double ha r c).2 drc).2
  have only (u : Fin n) (hne : u ≠ r) : delta D E u c = 0 := by
    by_contra hne'
    have hp : (u,c) ∈ changes D E := (mem_nonzero _ _).mpr hne'
    rw [← all,Finset.mem_union] at hp
    rcases hp with h|h
    · exact hne ((mem_changesRow _ _ _ _).mp h).1
    · have e : u = s := ((mem_changesRow _ _ _ _).mp h).1
      subst u
      have dsc : delta D E s c = 2 := by simpa [hs] using saturate cs (Or.inr hs) c hne'
      have contra := ((delta_double ha s c).1 dsc).2
      omega
  have hsum : ∑ u : Fin n, delta D E u c = delta D E r c := by
    apply Finset.sum_eq_single r (fun u _ => only u)
    simp
  rw [col_delta_sum hd he,ha,n5,colSign,drc] at hsum
  norm_num at hsum

noncomputable def flipBoard {n : ℕ} (D : Board n) : Board n :=
  D.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding

@[simp] theorem mem_flip {n : ℕ} (D : Board n) (r c : Fin n) :
    (r,c) ∈ flipBoard D ↔ (c,r) ∈ D := by
  simp [flipBoard,Finset.mem_map]

theorem flip_rook {n : ℕ} {D : Board n} (hd : Rook D) : Rook (flipBoard D) := by
  rintro ⟨r,c⟩ h ⟨u,v⟩ h' e
  have h₁ := (mem_flip D r c).1 h
  have h₂ := (mem_flip D u v).1 h'
  have e' : c = v ∨ r = u := e.elim Or.inr Or.inl
  exact congrArg Prod.swap (hd _ h₁ _ h₂ e')

theorem row_flip {n : ℕ} (D : Board n) : rowSet (flipBoard D) = colSet D := by
  ext c
  simp only [rowSet,colSet,Finset.mem_image]
  constructor
  · rintro ⟨⟨r,c'⟩,h,e⟩
    exact ⟨(c',r),(mem_flip _ _ _).mp h,e⟩
  · rintro ⟨⟨r,c'⟩,h,e⟩
    exact ⟨(c',r),(mem_flip _ _ _).mpr h,e⟩

theorem col_flip {n : ℕ} (D : Board n) : colSet (flipBoard D) = rowSet D := by
  ext c
  simp only [rowSet,colSet,Finset.mem_image]
  constructor
  · rintro ⟨⟨r,c'⟩,h,e⟩
    exact ⟨(c',r),(mem_flip _ _ _).mp h,e⟩
  · rintro ⟨⟨r,c'⟩,h,e⟩
    exact ⟨(c',r),(mem_flip _ _ _).mpr h,e⟩

@[simp] theorem mass_flip {n : ℕ} (D E : Board n) :
    mass (flipBoard D) (flipBoard E) = mass D E := by simp [mass,flipBoard]

@[simp] theorem rowDiff_flip {n : ℕ} (D E : Board n) (c : Fin n) :
    rowDiff (flipBoard D) (flipBoard E) c = colDiff D E c := by simp [rowDiff,colDiff,row_flip]

theorem delta_flip {n : ℕ} (D E : Board n) (r c : Fin n) :
    delta (flipBoard D) (flipBoard E) r c = delta D E c r := by
  simp [delta,rowDiff,colDiff,cellDiff,row_flip,col_flip,flag]
  ring

@[simp] theorem changes_flip_card {n : ℕ} (D E : Board n) :
    (changes (flipBoard D) (flipBoard E)).card = (changes D E).card := by
  have eq : changes (flipBoard D) (flipBoard E) = flipBoard (changes D E) := by
    ext p
    obtain ⟨r,c⟩ := p
    simp [changes,delta_flip]
  rw [eq]
  simp [flipBoard]

theorem small_cols_fixed {n : ℕ} (hn : 5 ≤ n) {D E : Board n} (hd : Rook D) (he : Rook E)
    (ha : mass D E = 0) (hsmall : (changes D E).card ≤ 4) : ∀ c, colDiff D E c = 0 := by
  intro c
  have h := small_rows_fixed hn (flip_rook hd) (flip_rook he)
    (by simpa using ha) (by simpa using hsmall) c
  simpa using h

theorem col_changes_many {n : ℕ} (hn : 4 ≤ n) {D E : Board n} (hd : Rook D) (he : Rook E)
    (ha : mass D E = 0) (hr : ∃ c, colDiff D E c ≠ 0) : 4 ≤ (changes D E).card := by
  have h := row_changes_many hn (flip_rook hd) (flip_rook he)
    (by simpa using ha) (by simpa using hr)
  simpa using h

theorem flag_zero_diff {X : Type} (A B : Finset X) (x : X) :
    flag A x - flag B x = 0 ↔ (x ∈ A ↔ x ∈ B) := by
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [flag,hA,hB]

theorem rows_fixed {n : ℕ} (D E : Board n) :
    rowSet D = rowSet E ↔ ∀ r, rowDiff D E r = 0 := by
  constructor
  · intro h r
    simp [rowDiff,h]
  · intro h
    ext r
    exact (flag_zero_diff _ _ _).mp (h r)

theorem cols_fixed {n : ℕ} (D E : Board n) :
    colSet D = colSet E ↔ ∀ c, colDiff D E c = 0 := by
  constructor
  · intro h c
    simp [colDiff,h]
  · intro h
    ext c
    exact (flag_zero_diff _ _ _).mp (h c)

theorem mass_fixed {n : ℕ} {D E : Board n} (hd : Rook D) (he : Rook E)
    (hr : rowSet D = rowSet E) : mass D E = 0 := by
  have h := congrArg Finset.card hr
  rw [row_card hd,row_card he] at h
  simp [mass,h]

theorem changes_sdiff {n : ℕ} {D E : Board n} (hd : Rook D) (he : Rook E)
    (hr : rowSet D = rowSet E) (hc : colSet D = colSet E) :
    changes D E = (D \ E) ∪ (E \ D) := by
  have a := mass_fixed hd he hr
  have r := (rows_fixed D E).1 hr
  have c := (cols_fixed D E).1 hc
  ext p
  rcases p with ⟨x,y⟩
  simp only [changes,mem_nonzero,delta,a,r,c,zero_sub,neg_zero,zero_add,cellDiff]
  by_cases hD : (x,y) ∈ D <;> by_cases hE : (x,y) ∈ E <;> simp [flag,hD,hE]

theorem same_sdiff_card {X : Type} [DecidableEq X] {D E : Finset X} (h : D.card = E.card) :
    (D \ E).card = (E \ D).card := by
  have h₁ := Finset.card_sdiff_add_card_inter D E
  have h₂ := Finset.card_sdiff_add_card_inter E D
  rw [Finset.inter_comm E D] at h₂
  omega

theorem sdiff_disjoint {X : Type} [DecidableEq X] (D E : Finset X) : Disjoint (D \ E) (E \ D) := by
  rw [Finset.disjoint_left]
  intro a h₁ h₂
  exact (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1

theorem changes_card_eq {n : ℕ} {D E : Board n} (hd : Rook D) (he : Rook E)
    (hr : rowSet D = rowSet E) (hc : colSet D = colSet E) :
    (changes D E).card = (D \ E).card + (E \ D).card := by
  rw [changes_sdiff hd he hr hc,Finset.card_union_of_disjoint (sdiff_disjoint _ _)]

theorem diff_ge_two {n : ℕ} {D E : Board n} (hd : Rook D) (he : Rook E)
    (hne : D ≠ E) (hr : rowSet D = rowSet E) (hc : colSet D = colSet E) :
    2 ≤ (D \ E).card := by
  have hcard := congrArg Finset.card hr
  rw [row_card hd,row_card he] at hcard
  have same := same_sdiff_card hcard
  have h0 : (D \ E).card ≠ 0 := by
    intro h
    have h' : D \ E = ∅ := Finset.card_eq_zero.mp h
    have hsub : D ⊆ E := Finset.sdiff_eq_empty_iff_subset.mp h'
    exact hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)
  by_contra! lt
  have h1 : (D \ E).card = 1 := by omega
  have h2 : (E \ D).card = 1 := by omega
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp h1
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp h2
  have hpD : p ∈ D ∧ p ∉ E := Finset.mem_sdiff.mp (by rw [hp]; simp)
  have hqE : q ∈ E ∧ q ∉ D := Finset.mem_sdiff.mp (by rw [hq]; simp)
  have er : p.1 ∈ rowSet E := hr ▸ Finset.mem_image.mpr ⟨p,hpD.1,rfl⟩
  have ec : p.2 ∈ colSet E := hc ▸ Finset.mem_image.mpr ⟨p,hpD.1,rfl⟩
  obtain ⟨r,hrE,hrp⟩ := Finset.mem_image.mp er
  obtain ⟨s,hsE,hsp⟩ := Finset.mem_image.mp ec
  have rnot : r ∉ D := fun h => hpD.2 ((hd r h p hpD.1 (Or.inl hrp)) ▸ hrE)
  have snot : s ∉ D := fun h => hpD.2 ((hd s h p hpD.1 (Or.inr hsp)) ▸ hsE)
  have hrq : r = q := by
    have h := Finset.mem_sdiff.mpr ⟨hrE,rnot⟩
    rwa [hq,Finset.mem_singleton] at h
  have hsq : s = q := by
    have h := Finset.mem_sdiff.mpr ⟨hsE,snot⟩
    rwa [hq,Finset.mem_singleton] at h
  rw [hrq] at hrp
  rw [hsq] at hsp
  exact hqE.2 ((Prod.ext hrp hsp).symm ▸ hpD.1)

noncomputable def distance {n : ℕ} (D E : Board n) : ℕ :=
  counted (fun k : Probe n => probe D k ≠ probe E k)

theorem dist_card {n : ℕ} (hn : 4 ≤ n) {D E : Board n} (hd : Rook D) (he : Rook E) :
    distance D E = (changes D E).card + if mass D E = 0 then 0 else 1 := by
  classical
  unfold distance counted
  let X := (changes D E).map Function.Embedding.some
  have xc : X.card = (changes D E).card := Finset.card_map _
  have nX : (none : Probe n) ∉ X := by simp [X,Finset.mem_map]
  have eq : @Finset.filter (Probe n) (fun k => probe D k ≠ probe E k)
      (fun k => Classical.propDecidable _) Finset.univ =
      if mass D E = 0 then X else insert none X := by
    ext k
    have probe_eq := probe_eq_rem hn hd he k
    cases k with
    | none =>
      have e : probe D none = probe E none ↔ mass D E = 0 := by
        rw [probe_eq]
        simp [remaining,mass,sub_eq_zero]
      by_cases h : mass D E = 0 <;> simp [e,h,nX]
    | some p =>
      have pe : probe D (some p) ≠ probe E (some p) ↔ p ∈ changes D E := by
        apply (not_congr probe_eq).trans
        rcases p with ⟨r,c⟩
        simp [changes,delta_eq hd he,sub_eq_zero]
      by_cases h : mass D E = 0 <;> simp [pe,h,X,Finset.mem_map]
  rw [eq]
  by_cases h : mass D E = 0 <;> simp [h,xc,Finset.card_insert_of_notMem nX]

theorem distance_lower {n : ℕ} (hn : 4 ≤ n) {D E : Board n} (hd : Rook D) (he : Rook E)
    (hne : D ≠ E) : 4 ≤ distance D E := by
  rw [dist_card hn hd he]
  by_cases h : mass D E = 0
  · rw [ite_eq_left h,Nat.add_zero]
    by_cases r : rowSet D = rowSet E
    · by_cases c : colSet D = colSet E
      · have eq := changes_card_eq hd he r c
        have h₁ := diff_ge_two hd he hne r c
        have h₂ := diff_ge_two he hd hne.symm r.symm c.symm
        omega
      · have e : ∃ x, colDiff D E x ≠ 0 := by simpa [cols_fixed D E] using c
        exact col_changes_many hn hd he h e
    · have e : ∃ x, rowDiff D E x ≠ 0 := by simpa [rows_fixed D E] using r
      exact row_changes_many hn hd he h e
  · have hm := (mass_many hn hd he h).1
    simp [h]
    omega

theorem dist_four_iff {n : ℕ} (hn : 5 ≤ n) {D E : Board n} (hd : Rook D) (he : Rook E) :
    distance D E = 4 ↔ rowSet D = rowSet E ∧ colSet D = colSet E ∧
      (D \ E).card = 2 ∧ (E \ D).card = 2 := by
  have n4 : 4 ≤ n := by omega
  rw [dist_card n4 hd he]
  constructor
  · intro h
    have h0 : mass D E = 0 := by
      by_contra hm
      have lb := (mass_many n4 hd he hm).2 hn
      simp [hm] at h
      omega
    simp [h0] at h
    have r := (rows_fixed D E).2 (small_rows_fixed hn hd he h0 h.le)
    have c := (cols_fixed D E).2 (small_cols_fixed hn hd he h0 h.le)
    rw [changes_card_eq hd he r c] at h
    have hcard := congrArg Finset.card r
    rw [row_card hd,row_card he] at hcard
    have same := same_sdiff_card hcard
    exact ⟨r,c,by omega,by omega⟩
  · rintro ⟨r,c,p,q⟩
    simp [mass_fixed hd he r,changes_card_eq hd he r c,p,q]

theorem square_switch {n : ℕ} (hn : 4 ≤ n) :
    ∃ D E : Board n, Rook D ∧ Rook E ∧ D ≠ E ∧ distance D E = 4 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have ne : a ≠ b := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  let D : Board n := {(a,a),(b,b)}
  let E : Board n := {(a,b),(b,a)}
  have hd : Rook D := by
    intro p hp q hq h
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> simp_all [ne,ne.symm]
  have he : Rook E := by
    intro p hp q hq h
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> simp_all [ne,ne.symm]
  have aD : (a,a) ∈ D := by simp [D]
  have aE : (a,a) ∉ E := by simp [E,ne,ne.symm]
  have neq : D ≠ E := fun eq => aE (eq ▸ aD)
  have hr : rowSet D = rowSet E := by simp [rowSet,D,E]
  have hc : colSet D = colSet E := by simp [colSet,D,E,Finset.pair_comm]
  have hdis : Disjoint D E := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ hx hy
    simp only [D,E,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with h|h <;> rcases hy with j|j <;> simp_all [ne,ne.symm]
  have e₁ : D \ E = D := Finset.sdiff_eq_self_iff_disjoint.mpr hdis
  have e₂ : E \ D = E := Finset.sdiff_eq_self_iff_disjoint.mpr hdis.symm
  refine ⟨D,E,hd,he,neq,?_⟩
  rw [dist_card hn hd he,changes_card_eq hd he hr hc,e₁,e₂]
  simp [mass_fixed hd he hr,D,E,ne]

theorem probe_positive {n : ℕ} (hn : 4 ≤ n) {D : Board n} (hd : Rook D) (k : Probe n) :
    0 < probe D k := by
  rw [probe_formula hd]
  apply count_positive
  cases k <;> simp [probeSize] <;> omega

def boardDiff {n : ℕ} (D E : Board n) : Board n := D \ E

end PEqualNP.Outside.L_meta_61157
open PEqualNP.Outside.L_meta_61157 in
theorem PEqualNP.Outside.L_meta_61157 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 4 ≤ n →
  let I := Fin n
  let B := Finset (I × I)
  let K := Option (I × I)
  let rook := fun (D : B) => ∀ x ∈ D, ∀ y ∈ D, x.1 = y.1 ∨ x.2 = y.2 → x = y
  let probe := fun (D : B) (k : K) => (Finset.univ.filter
    (fun π : Equiv.Perm (Fin (n+1)) =>
      (∀ p ∈ D, π p.1.castSucc ≠ p.2.castSucc) ∧
      ((k = none ∧ π (Fin.last n) = Fin.last n) ∨
       ∃ z : I × I, k = some z ∧ π z.1.castSucc = Fin.last n ∧
         π (Fin.last n) = z.2.castSucc))).card
  let dist := fun (D E : B) => (Finset.univ.filter (fun k : K => probe D k ≠ probe E k)).card
  (∀ D, rook D → ∀ k, 0 < probe D k) ∧
  (∀ D E, rook D → rook E → D ≠ E → 4 ≤ dist D E) ∧
  (∃ D E, rook D ∧ rook E ∧ D ≠ E ∧ dist D E = 4) ∧
  (5 ≤ n → ∀ D E, rook D → rook E →
    (dist D E = 4 ↔ D.image Prod.fst = E.image Prod.fst ∧
      D.image Prod.snd = E.image Prod.snd ∧ (D \ E).card = 2 ∧ (E \ D).card = 2))) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n hn I B K rawRook rawProbe rawDist
  have pp : rawProbe = probe := rfl
  have dd : rawDist = distance := by
    funext D E
    unfold rawDist distance counted
    apply congrArg Finset.card
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,pp]
  rw [pp,dd]
  refine ⟨?_,?_,square_switch hn,?_⟩
  · intro D hD k
    exact probe_positive hn hD k
  · intro D E hd he hne
    exact distance_lower hn hd he hne
  · intro h D E hd he
    have rows (X : B) : X.image Prod.fst = rowSet X := by
      unfold rowSet
      ext i
      simp only [Finset.mem_image]
      rfl
    have cols (X : B) : X.image Prod.snd = colSet X := by
      unfold colSet
      ext i
      simp only [Finset.mem_image]
      rfl
    have diffs (X Y : B) : X \ Y = boardDiff X Y := by
      unfold boardDiff
      ext i
      simp only [Finset.mem_sdiff]
      exact @Finset.mem_sdiff _ (fun a b => Classical.propDecidable (a = b)) X Y i
    simp only [rows,cols,diffs]
    exact dist_four_iff h hd he
