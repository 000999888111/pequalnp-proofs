import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3192_aux

open Classical

abbrev V (k : Nat) := Fin (k+2)
abbrev Pair (k : Nat) := {e : V k × V k // e.1 < e.2}
abbrev Edge (k : Nat) := Bool × Pair k

variable {k : Nat}

abbrev s : V k := 0
abbrev t : V k := 1

theorem terminals : (s : V k) ≠ t := by
  intro h
  have z := congrArg Fin.val h
  have a : (s : V k).val=0 := rfl
  have b : (t : V k).val=1 := by change 1 % (k+2)=1; exact Nat.mod_eq_of_lt (by omega)
  omega

def Link (f : Option (V k)→Equiv.Perm (ZMod 3)) (i j : Option (V k)) (a : ZMod 3) : Prop :=
  ∀ b : ZMod 3,b ≠ 0 → f i a ≠ f j b

theorem link_eq (f : Option (V k)→Equiv.Perm (ZMod 3)) (i j : Option (V k)) (a : ZMod 3) :
    Link f i j a ↔ f i a=f j 0 := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := (f j).surjective (f i a)
    by_cases e : b=0
    · exact hb.symm.trans (congrArg (f j) e)
    · exact (h b e hb.symm).elim
  · intro h b hb e
    exact hb ((f j).injective (e.symm.trans h))

def Target (x : Edge k→Bool) : Prop :=
  ∃ f : Option (V k)→Equiv.Perm (ZMod 3),
    Link f none (some s) 0 ∧ Link f none (some t) 1 ∧
      ∀ e,x e=false → Link f (some e.2.val.1) (some e.2.val.2) 0

def Active (x : Edge k→Bool) (u v : V k) : Prop :=
  ∃ e : Edge k,x e=false ∧ e.2.val.1=u ∧ e.2.val.2=v

def Closed (x : Edge k→Bool) := Relation.EqvGen (Active x)

theorem respects_close {A B : Type*} {r : A→A→Prop} (f : A→B)
    (h : ∀ a b,r a b → f a=f b) {a b : A} (e : Relation.EqvGen r a b) : f a=f b := by
  induction e with
  | rel a b e => exact h a b e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem target_conn (x : Edge k→Bool) : Target x ↔ ¬Closed x s t := by
  constructor
  · rintro ⟨f,hs,ht,h⟩ e
    let c (i : V k) := f (some i) 0
    have ee : c s=c t := respects_close c (fun a b h' => by
      obtain ⟨e,z,rfl,rfl⟩ := h'
      exact (link_eq ..).mp (h e z)) e
    have a := (link_eq ..).mp hs
    have b := (link_eq ..).mp ht
    exact (by decide : (0:ZMod 3) ≠ 1) ((f none).injective (a.trans (ee.trans b.symm)))
  · intro h
    let c : V k→ZMod 3 := fun i => if Closed x s i then 0 else 1
    let f : Option (V k)→Equiv.Perm (ZMod 3) := fun a => Option.elim a (Equiv.refl _) (fun i => Equiv.addRight (c i))
    have e : Equivalence (Closed x) := Relation.EqvGen.is_equivalence _
    refine ⟨f,?_,?_,?_⟩
    · apply (link_eq ..).mpr
      change (0:ZMod 3)=0+c s
      simp [c,e.refl s]
    · apply (link_eq ..).mpr
      change (1:ZMod 3)=0+c t
      simp [c,h]
    · intro a ha
      apply (link_eq ..).mpr
      change 0+c a.2.val.1=0+c a.2.val.2
      have he := Relation.EqvGen.rel _ _ (show Active x a.2.val.1 a.2.val.2 from ⟨a,ha,rfl,rfl⟩)
      have eq : Closed x s a.2.val.1 ↔ Closed x s a.2.val.2 :=
        ⟨fun h' => e.trans h' he,fun h' => e.trans h' (e.symm he)⟩
      simp [c,eq]

abbrev Partition (k : Nat) := Setoid (V k)
abbrev Separated (k : Nat) := {p : Partition k // ¬ p.r s t}

theorem setoid_eq {A : Type*} {p q : Setoid A} (h : ∀ a b,p.r a b ↔ q.r a b) : p=q :=
  Setoid.ext h

noncomputable def encode (p : Partition k) : Finset (V k × V k) :=
  @Finset.filter _ (fun e => p.r e.1 e.2) (fun _ => Classical.propDecidable _) Finset.univ

theorem mem_encode {p : Partition k} {a b : V k} : (a,b)∈encode p ↔ p.r a b := by simp [encode]

noncomputable def rels (k : Nat) : Finset (Finset (V k × V k)) :=
  @Finset.filter _ (fun R => Equivalence (fun i j : V k => (i,j)∈R))
    (fun _ => Classical.propDecidable _) Finset.univ

noncomputable def split (k : Nat) : Finset (Finset (V k × V k)) :=
  @Finset.filter _ (fun R => (s,t)∉R) (fun _ => Classical.propDecidable _) (rels k)

theorem split_mem {R : Finset (V k × V k)} :
    R∈split k ↔ Equivalence (fun i j : V k => (i,j)∈R) ∧ (s,t)∉R := by simp [split,rels]

noncomputable def partsEquiv (k : Nat) : Separated k ≃ ↥(split k) := by
  let f : Separated k→↥(split k) := fun p =>
    ⟨encode p.val,split_mem.mpr ⟨
      ⟨fun x => mem_encode.mpr (p.val.refl x),fun h => mem_encode.mpr (p.val.symm (mem_encode.mp h)),
        fun h j => mem_encode.mpr (p.val.trans (mem_encode.mp h) (mem_encode.mp j))⟩,
      fun h => p.property (mem_encode.mp h)⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q eq
    apply Subtype.ext
    apply setoid_eq
    intro a b
    have h : encode p.val=encode q.val := congrArg Subtype.val eq
    rw [← mem_encode (p:=p.val),h,mem_encode]
  · intro Q
    let r : Setoid (V k) := ⟨fun i j => (i,j)∈Q.val,(split_mem.mp Q.property).1⟩
    refine ⟨⟨r,(split_mem.mp Q.property).2⟩,Subtype.ext ?_⟩
    ext e
    obtain ⟨a,b⟩ := e
    exact mem_encode

theorem separated_card (k : Nat) : Nat.card (Separated k)=(split k).card :=
  (Nat.card_congr (partsEquiv k)).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))

noncomputable def Parents {d : Nat} (leaf : Fin d→Option (Edge k)) (l r : Fin d→Fin d) (a : Fin d) : Finset (Fin d) :=
  @Finset.filter _ (fun b => leaf b=none ∧ (l b=a ∨ r b=a))
    (fun _ => Classical.propDecidable _) Finset.univ

theorem mem_parents {d : Nat} {leaf : Fin d→Option (Edge k)} {l r : Fin d→Fin d} {a b : Fin d} :
    b∈Parents leaf l r a ↔ leaf b=none ∧ (l b=a ∨ r b=a) := by simp [Parents]

def Ordered {d : Nat} (leaf : Fin d→Option (Edge k)) (l r : Fin d→Fin d) : Prop :=
  ∀ a,leaf a=none → l a < a ∧ r a < a ∧ l a ≠ r a

def ParentRule {d : Nat} (root : Fin d) (leaf : Fin d→Option (Edge k)) (l r : Fin d→Fin d) : Prop :=
  ∀ a,(Parents leaf l r a).card = @ite Nat (a=root) (Classical.propDecidable _) 0 1

def Leaves {d : Nat} (leaf : Fin d→Option (Edge k)) : Prop :=
  ∀ e : Edge k,∃! a,leaf a=some e

theorem towards_root {d : Nat} {root : Fin d} {leaf : Fin d→Option (Edge k)} {l r : Fin d→Fin d}
    (ord : Ordered leaf l r) (par : ParentRule root leaf l r) (p : Fin d→Prop) (h : p root)
    (step : ∀ a b,b∈Parents leaf l r a → p b → p a) : ∀ a,p a := by
  have up (j : Nat) : ∀ a : Fin d,d-a.val=j → p a := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro a ha
      by_cases eq : a=root
      · exact eq.symm ▸ h
      have card : (Parents leaf l r a).card=1 := by simpa only [eq,ite_false] using par a
      obtain ⟨b,hb⟩ := Finset.card_pos.mp (by omega : 0 < (Parents leaf l r a).card)
      have m := mem_parents.mp hb
      have w := ord b m.1
      have e : a < b := by
        rcases m.2 with e|e
        · exact e ▸ w.1
        · exact e ▸ w.2.1
      have e' : a.val < b.val := e
      exact step a b hb (ih (d-b.val) (by have := b.isLt; omega) b rfl)
  exact fun a => up (d-a.val) a rfl

def Run {d w : Nat} (root : Fin d) (leaf : Fin d→Option (Edge k)) (l r : Fin d→Fin d)
    (read : Fin d→Bool→Fin w→Prop) (join : Fin d→Fin w→Fin w→Fin w→Prop)
    (accept : Fin w→Prop) (x : Edge k→Bool) (lab : Fin d→Fin w) : Prop :=
  accept (lab root) ∧ ∀ a,
    (∀ e,leaf a=some e → read a (x e) (lab a)) ∧
    (leaf a=none → join a (lab (l a)) (lab (r a)) (lab a))

noncomputable def numRuns {d w : Nat} (root : Fin d) (leaf : Fin d→Option (Edge k)) (l r : Fin d→Fin d)
    (read : Fin d→Bool→Fin w→Prop) (join : Fin d→Fin w→Fin w→Fin w→Prop)
    (accept : Fin w→Prop) (x : Edge k→Bool) : Nat :=
  (@Finset.filter _ (Run root leaf l r read join accept x)
    (fun _ => Classical.propDecidable _) Finset.univ).card

theorem card_runs {d w : Nat} (root : Fin d) (leaf : Fin d→Option (Edge k)) (l r : Fin d→Fin d)
    (read : Fin d→Bool→Fin w→Prop) (join : Fin d→Fin w→Fin w→Fin w→Prop)
    (accept : Fin w→Prop) (x : Edge k→Bool) :
    numRuns root leaf l r read join accept x =
      Nat.card {lab : Fin d→Fin w // Run root leaf l r read join accept x lab} := by
  let S := @Finset.filter _ (Run root leaf l r read join accept x)
    (fun _ => Classical.propDecidable _) Finset.univ
  have e : ↥S ≃ {lab : Fin d→Fin w // Run root leaf l r read join accept x lab} :=
    Equiv.subtypeEquivRight (by intro a; simp [S])
  exact (Nat.card_eq_fintype_card.trans (Fintype.card_coe S)).symm.trans (Nat.card_congr e)

def Semantics (mode : Nat) (n : Nat) (p : Prop) : Prop :=
  if mode=0 then (0 < n ↔ p)
  else if mode=1 then n % 2 = @ite Nat p (Classical.propDecidable _) 1 0
  else n = @ite Nat p (Classical.propDecidable _) 1 0

def AllTrees (k mode w : Nat) : Prop :=
  ∀ (d : Nat) (root : Fin d) (leaf : Fin d→Option (Edge k)) (l r : Fin d→Fin d),
    Ordered leaf l r → ParentRule root leaf l r → Leaves leaf →
    ∃ (read : Fin d→Bool→Fin w→Prop) (join : Fin d→Fin w→Fin w→Fin w→Prop) (accept : Fin w→Prop),
      ∀ x,Semantics mode (numRuns root leaf l r read join accept x) (Target x)

abbrev Except {A : Type} (a b : A) := {x : A // x ≠ a ∧ x ≠ b}

theorem except_card {A : Type} [Fintype A] (a b : A) (h : a ≠ b) :
    Nat.card (Except a b)=Fintype.card A-2 := by
  classical
  let S : Finset A := {a,b}
  have e (x : A) : x ≠ a ∧ x ≠ b ↔ x∈Sᶜ := by simp [S]
  rw [Nat.card_congr (Equiv.subtypeEquivRight e),Nat.card_eq_fintype_card,Fintype.card_coe,
    Finset.card_compl]
  simp [S,h]

abbrev Pins {A B : Type} (a b : A) (c d : B) :=
  {f : A→B // f a=c ∧ f b=d}

noncomputable def freePins {A B : Type} {a b : A} (h : a ≠ b) (c d : B) :
    (Except a b→B) ≃ Pins a b c d := by
  let f (g : Except a b→B) (x : A) : B :=
    if ha : x=a then c else if hb : x=b then d else g ⟨x,ha,hb⟩
  let F : (Except a b→B)→Pins a b c d := fun g => ⟨f g,by simp [f,h.symm]⟩
  apply Equiv.ofBijective F
  constructor
  · intro g g' eq
    funext x
    have e := congrArg (fun p : Pins a b c d => p.val x.val) eq
    simpa [F,f,x.property.1,x.property.2] using e
  · intro g
    refine ⟨fun x => g.val x.val,Subtype.ext ?_⟩
    funext x
    by_cases ha : x=a
    · subst x
      simp [F,f,g.property.1]
    · by_cases hb : x=b
      · subst x
        simpa [F,f,ha] using g.property.2.symm
      · simp [F,f,ha,hb]

theorem pins_card {A B : Type} [Fintype A] [Fintype B] {a b : A} (h : a ≠ b) (c d : B) :
    Nat.card (Pins a b c d)=(Fintype.card B)^(Fintype.card A-2) := by
  have e : Fintype.card (Except a b)=Fintype.card A-2 := Nat.card_eq_fintype_card.symm.trans (except_card a b h)
  rw [Nat.card_congr (freePins h c d).symm,Nat.card_eq_fintype_card,Fintype.card_fun,e]

abbrev PinsInj {A B : Type} (a b : A) (c d : B) :=
  {f : A ↪ B // f a=c ∧ f b=d}

noncomputable def freeEmb {A B : Type} {a b : A} {c d : B} (h : a ≠ b) (h' : c ≠ d) :
    PinsInj a b c d ≃ (Except a b ↪ Except c d) := by
  let extend (g : Except a b ↪ Except c d) : Pins a b c d := freePins h c d (fun x => (g x).val)
  have inject (g : Except a b ↪ Except c d) : Function.Injective (extend g).val := by
    intro x y e
    change (freePins h c d _).val x=(freePins h c d _).val y at e
    have onA (z : A) : z=a → (extend g).val z=c := fun ez => ez.symm ▸ (extend g).property.1
    have onB (z : A) : z=b → (extend g).val z=d := fun ez => ez.symm ▸ (extend g).property.2
    have onOther (z : A) (hz : z ≠ a ∧ z ≠ b) : (extend g).val z=(g ⟨z,hz⟩).val := by
      simp [extend,freePins,Equiv.ofBijective,hz.1,hz.2]
    by_cases xa : x=a <;> by_cases xb : x=b <;> by_cases ya : y=a <;> by_cases yb : y=b
    all_goals try first
      | exact (h (xa.symm.trans xb)).elim
      | exact (h (ya.symm.trans yb)).elim
      | exact xa.trans ya.symm
      | exact xb.trans yb.symm
    · exact (h' ((onA _ xa).symm.trans (e.trans (onB _ yb)))).elim
    · exact (((g ⟨y,ya,yb⟩).property.1) ((onOther y ⟨ya,yb⟩).symm.trans (e.symm.trans (onA _ xa)))).elim
    · exact (h' ((onA _ ya).symm.trans (e.symm.trans (onB _ xb)))).elim
    · exact (((g ⟨y,ya,yb⟩).property.2) ((onOther y ⟨ya,yb⟩).symm.trans (e.symm.trans (onB _ xb)))).elim
    · exact (((g ⟨x,xa,xb⟩).property.1) ((onOther x ⟨xa,xb⟩).symm.trans (e.trans (onA _ ya)))).elim
    · exact (((g ⟨x,xa,xb⟩).property.2) ((onOther x ⟨xa,xb⟩).symm.trans (e.trans (onB _ yb)))).elim
    · exact congrArg Subtype.val (g.injective (Subtype.ext
        ((onOther x ⟨xa,xb⟩).symm.trans (e.trans (onOther y ⟨ya,yb⟩)))))
  let F (g : PinsInj a b c d) : Except a b ↪ Except c d :=
    ⟨fun x => ⟨g.val x.val,⟨fun e => x.property.1 (g.val.injective (e.trans g.property.1.symm)),
      fun e => x.property.2 (g.val.injective (e.trans g.property.2.symm))⟩⟩,
      fun x y e => Subtype.ext (g.val.injective (congrArg Subtype.val e))⟩
  apply Equiv.ofBijective F
  constructor
  · intro g g' eq
    apply Subtype.ext
    apply Function.Embedding.ext
    intro x
    by_cases ha : x=a
    · subst x
      exact g.property.1.trans g'.property.1.symm
    · by_cases hb : x=b
      · subst x
        exact g.property.2.trans g'.property.2.symm
      · exact congrArg (fun e : Except a b ↪ Except c d => (e ⟨x,ha,hb⟩).val) eq
  · intro g
    refine ⟨⟨⟨(extend g).val,inject g⟩,(extend g).property⟩,?_⟩
    apply Function.Embedding.ext
    intro x
    apply Subtype.ext
    simp [F,extend,freePins,Equiv.ofBijective,x.property.1,x.property.2]

theorem pinEmb_card {A B : Type} [Fintype A] [Fintype B] {a b : A} {c d : B}
    (h : a ≠ b) (j : c ≠ d) :
    Nat.card (PinsInj a b c d)=(Fintype.card B-2).descFactorial (Fintype.card A-2) := by
  have ea : Fintype.card (Except a b)=Fintype.card A-2 := Nat.card_eq_fintype_card.symm.trans (except_card a b h)
  have eb : Fintype.card (Except c d)=Fintype.card B-2 := Nat.card_eq_fintype_card.symm.trans (except_card c d j)
  rw [Nat.card_congr (freeEmb h j),Nat.card_eq_fintype_card,Fintype.card_embedding_eq,ea,eb]

abbrev Pinned (k q : Nat) := Pins (s : V k) t (s : V q) t

abbrev Coloring (p : Partition k) (q : Nat) := {f : Pinned k q // p ≤ Setoid.ker f.val}

abbrev ExactColoring (p : Partition k) (q : Nat) :=
  {f : Pinned k q // Setoid.ker f.val=p}

noncomputable def freeCount (p : Partition k) : Nat := Nat.card (Quotient p)-2

theorem repr_distinct {p : Partition k} (h : ¬p.r s t) :
    (Quotient.mk p s : Quotient p) ≠ Quotient.mk p t := fun e => h (Quotient.exact e)

noncomputable def quotientPins (p : Partition k) (q : Nat) :
    Pins (Quotient.mk p s) (Quotient.mk p t) (s : V q) t ≃ Coloring p q := by
  let f (g : Pins (Quotient.mk p s) (Quotient.mk p t) (s : V q) t) : Coloring p q :=
    ⟨⟨fun a => g.val (Quotient.mk p a),g.property⟩,
      fun a b h => congrArg g.val (Quotient.sound h)⟩
  apply Equiv.ofBijective f
  constructor
  · intro g h eq
    apply Subtype.ext
    funext a
    obtain ⟨b,rfl⟩ := Quotient.exists_rep a
    exact congrArg (fun a : Coloring p q => a.val.val b) eq
  · intro g
    refine ⟨⟨Quotient.lift g.val.val g.property,g.val.property⟩,?_⟩
    apply Subtype.ext
    exact Subtype.ext rfl

theorem color_card {p : Partition k} (h : ¬p.r s t) (q : Nat) :
    Nat.card (Coloring p q)=(q+2)^freeCount p := by
  let _ : Fintype (Quotient p) := Fintype.ofFinite _
  rw [Nat.card_congr (quotientPins p q).symm,pins_card (repr_distinct h),Fintype.card_fin,freeCount,
    Nat.card_eq_fintype_card]

theorem exactColor_card {p : Partition k} (h : ¬p.r s t) (q : Nat) :
    Nat.card (ExactColoring p q)=q.descFactorial (freeCount p) := by
  classical
  let e := quotientPins p q
  have hE (g : Pins (Quotient.mk p s) (Quotient.mk p t) (s : V q) t) :
      Function.Injective g.val ↔ Setoid.ker (e g).val.val=p := by
    constructor
    · intro h'
      apply setoid_eq
      intro a b
      exact ⟨fun eq => Quotient.exact (h' eq),fun h => (e g).property h⟩
    · intro eq a b ee
      obtain ⟨x,rfl⟩ := Quotient.exists_rep a
      obtain ⟨y,rfl⟩ := Quotient.exists_rep b
      apply Quotient.sound
      rw [← eq]
      exact ee
  let f (g : PinsInj (Quotient.mk p s) (Quotient.mk p t) (s : V q) t) : ExactColoring p q :=
    ⟨(e ⟨g.val,g.property⟩).val,(hE _).mp g.val.injective⟩
  have inj : Function.Injective f := by
    intro a b eq
    have hf := congrArg (fun x : ExactColoring p q => x.val) eq
    have ee : e ⟨a.val,a.property⟩ = e ⟨b.val,b.property⟩ := Subtype.ext hf
    have x := e.injective ee
    apply Subtype.ext
    apply Function.Embedding.ext
    exact congrFun (congrArg Subtype.val x)
  have sur : Function.Surjective f := by
    intro a
    let b : Coloring p q := ⟨a.val,by rw [a.property]⟩
    let c := e.symm b
    have eq : e c=b := e.apply_symm_apply _
    have ih : Function.Injective c.val := (hE c).mpr (by rw [eq]; exact a.property)
    exact ⟨⟨⟨c.val,ih⟩,c.property⟩,Subtype.ext (congrArg (fun x : Coloring p q => x.val) eq)⟩
  let _ : Fintype (Quotient p) := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),pinEmb_card (repr_distinct h) terminals,
    Fintype.card_fin,freeCount,Nat.card_eq_fintype_card]
  simp

noncomputable abbrev sepFintype (k : Nat) : Fintype (Separated k) :=
  Fintype.ofEquiv ↥(split k) (partsEquiv k).symm

noncomputable abbrev closure (x : Edge k→Bool) : Partition k := ⟨Closed x,Relation.EqvGen.is_equivalence _⟩

theorem closure_le (x : Edge k→Bool) (p : Partition k) :
    closure x ≤ p ↔ ∀ e : Edge k,x e=false → p.r e.2.val.1 e.2.val.2 := by
  constructor
  · intro h e he
    exact h (Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩)
  · intro h a b he
    apply p.iseqv.eqvGen_iff.mp
    exact Relation.EqvGen.mono (r:=Active x) (p:=p.r) (fun _ _ hh => by
      obtain ⟨e,eh,rfl,rfl⟩ := hh
      exact h e eh) a b he

theorem coloring_empty {p : Partition k} (h : p.r s t) (q : Nat) :
    Nat.card (Coloring p q)=0 := by
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun f => terminals (f.val.property.1.symm.trans ((f.property h).trans f.val.property.2))⟩

theorem pos_color (x : Edge k→Bool) (q : Nat) :
    0 < Nat.card (Coloring (closure x) q) ↔ Target x := by
  rw [target_conn]
  by_cases h : Closed x s t
  · rw [coloring_empty (show (closure x).r s t from h)]
    simp [h]
  · rw [color_card (p:=closure x) h]
    simp [h]

theorem odd_color (x : Edge k→Bool) :
    Nat.card (Coloring (closure x) 1) % 2 = @ite Nat (Target x) (Classical.propDecidable _) 1 0 := by
  rw [show Target x = ¬Closed x s t from propext (target_conn x)]
  by_cases h : Closed x s t
  · rw [coloring_empty (show (closure x).r s t from h)]
    simp [h]
  · rw [color_card (p:=closure x) h]
    have e : Odd ((1+2:Nat)^freeCount (closure x)) := (by decide : Odd (1+2:Nat)).pow
    simpa [h,Nat.odd_iff] using e

theorem choose_states (m : Nat) (A : Type) [Finite A] (h : Nat.card A ≤ m) : Nonempty (A ↪ Fin m) :=
  ⟨(Finite.equivFin A).toEmbedding.trans (Fin.castLEEmb (by
    simpa only [Nat.card_eq_fintype_card] using h))⟩

theorem upper_color (q : Nat) (w : Nat) (h : (q+2)^k ≤ w)
    (mode : Nat) (hm : (q=0 ∧ mode=0) ∨ (q=1 ∧ mode=1)) : AllTrees k mode w := by
  classical
  have n : Nat.card (Pinned k q)=(q+2)^k := by
    rw [pins_card terminals,Fintype.card_fin,Fintype.card_fin]
    simp
  obtain ⟨code⟩ := choose_states w (Pinned k q) (n ▸ h)
  intro d root leaf l r ord par le
  let read (a : Fin d) (bit : Bool) (i : Fin w) : Prop :=
    ∃ z : Pinned k q, code z=i ∧ ∀ e,leaf a=some e → bit=false → z.val e.2.val.1=z.val e.2.val.2
  let join (_ : Fin d) (i j z : Fin w) : Prop := i=z ∧ j=z
  let acc (i : Fin w) : Prop := ∃ c : Pinned k q,code c=i
  refine ⟨read,join,acc,fun x => ?_⟩
  let T := {lab : Fin d→Fin w // Run root leaf l r read join acc x lab}
  let f : Coloring (closure x) q→T := fun c => ⟨fun _ => code c.val,⟨⟨c.val,rfl⟩,fun a =>
    ⟨fun e he => ⟨c.val,rfl,fun j hj hx => (closure_le x _).mp c.property j (by
      have eq : e=j := Option.some.inj (he.symm.trans hj)
      exact eq ▸ hx)⟩,
      fun _ => ⟨rfl,rfl⟩⟩⟩⟩
  have inj : Function.Injective f := by
    intro c b e
    have z := congrArg (fun t : T => t.val root) e
    exact Subtype.ext (code.injective z)
  have sur : Function.Surjective f := by
    intro lab
    obtain ⟨c,hc⟩ := lab.property.1
    have con : ∀ a,lab.val a=code c := towards_root ord par _ hc.symm (by
      intro a b hb step
      obtain ⟨bb,ww⟩ := mem_parents.mp hb
      have vv := (lab.property.2 b).2 bb
      rcases ww with ww|ww
      · exact ww ▸ vv.1.trans step
      · exact ww ▸ vv.2.trans step)
    have okay : closure x ≤ Setoid.ker c.val := by
      apply (closure_le x _).mpr
      intro e he
      obtain ⟨a,ha,_⟩ := le e
      obtain ⟨b,hb,prop⟩ := (lab.property.2 a).1 e ha
      have bb : b=c := code.injective (hb.trans (con a))
      exact bb ▸ prop e ha he
    exact ⟨⟨c,okay⟩,Subtype.ext (funext fun a => (con a).symm)⟩
  have cr : numRuns root leaf l r read join acc x=Nat.card (Coloring (closure x) q) :=
    (card_runs ..).trans (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).symm
  rw [cr]
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact pos_color x 0
  · exact odd_color x

noncomputable abbrev leafState (e : Edge k) (bit : Bool) : Partition k :=
  if bit then ⊥ else
    Relation.EqvGen.setoid (fun a b => a=e.2.val.1 ∧ b=e.2.val.2)

theorem leafState_le (e : Edge k) (b : Bool) (p : Partition k) :
    leafState e b ≤ p ↔ (b=false → p.r e.2.val.1 e.2.val.2) := by
  cases b
  · simp only [leafState,Bool.false_eq_true,ite_false]
    constructor
    · intro h _
      exact h (Relation.EqvGen.rel _ _ ⟨rfl,rfl⟩)
    · intro h a b e'
      apply p.iseqv.eqvGen_iff.mp
      exact Relation.EqvGen.mono (p:=p.r) (r:=fun a b => a=e.2.val.1 ∧ b=e.2.val.2)
        (fun _ _ hh => by rcases hh with ⟨hx,hy⟩; rw [hx,hy]; exact h trivial) a b e'
  · simp [leafState]

noncomputable abbrev nodeValue {d : Nat} (leaf : Fin d→Option (Edge k)) (l r : Fin d→Fin d)
    (ord : Ordered leaf l r) (x : Edge k→Bool) : Fin d→Partition k :=
  (measure (fun a : Fin d => a.val)).wf.fix
    (fun a rec =>
      if h : leaf a=none then
        rec (l a) (ord a h).1 ⊔ rec (r a) (ord a h).2.1
      else Option.elim (leaf a) ⊥ (fun e => leafState e (x e)))

theorem node_leaf {d : Nat} {leaf : Fin d→Option (Edge k)} {l r : Fin d→Fin d}
    (ord : Ordered leaf l r) (x : Edge k→Bool) {a : Fin d} {e : Edge k} (h : leaf a=some e) :
    nodeValue leaf l r ord x a=leafState e (x e) := by
  unfold nodeValue
  rw [WellFounded.fix_eq]
  simp [h]

theorem node_join {d : Nat} {leaf : Fin d→Option (Edge k)} {l r : Fin d→Fin d}
    (ord : Ordered leaf l r) (x : Edge k→Bool) {a : Fin d} (h : leaf a=none) :
    nodeValue leaf l r ord x a =
      nodeValue leaf l r ord x (l a) ⊔ nodeValue leaf l r ord x (r a) := by
  unfold nodeValue
  rw [WellFounded.fix_eq]
  simp [h]

theorem root_value {d : Nat} {root : Fin d} {leaf : Fin d→Option (Edge k)} {l r : Fin d→Fin d}
    (o : Ordered leaf l r) (p : ParentRule root leaf l r) (le : Leaves leaf) (x : Edge k→Bool) :
    nodeValue leaf l r o x root=closure x ∧
      ∀ a,nodeValue leaf l r o x a ≤ nodeValue leaf l r o x root := by
  let val := nodeValue leaf l r o x
  have be : ∀ a,val a ≤ val root := towards_root o p _ le_rfl (by
    intro a b hb hyp
    obtain ⟨h,bt⟩ := mem_parents.mp hb
    have eq := node_join o x h
    rcases bt with e|e
    · rw [← e]
      exact (le_sup_left.trans_eq eq.symm).trans hyp
    · rw [← e]
      exact (le_sup_right.trans_eq eq.symm).trans hyp)
  have trace : ∀ j (a : Fin d), a.val=j → val a ≤ closure x := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro a ha
      change nodeValue leaf l r o x a ≤ closure x
      cases eq : leaf a with
      | none =>
        rw [node_join o x eq]
        exact sup_le (ih (l a).val (ha ▸ (o a eq).1) _ rfl) (ih (r a).val (ha ▸ (o a eq).2.1) _ rfl)
      | some e =>
        rw [node_leaf o x eq]
        exact (leafState_le _ _ _).mpr (fun h => Relation.EqvGen.rel _ _ ⟨e,h,rfl,rfl⟩)
  refine ⟨(trace _ root rfl).antisymm ((closure_le x _).mpr ?_),be⟩
  intro e eq
  obtain ⟨a,ha,_⟩ := le e
  have s : leafState e (x e) ≤ val root := (node_leaf o x ha).symm ▸ be a
  exact (leafState_le _ _ _).mp s eq

theorem upper_unique (w : Nat) (hw : (split k).card ≤ w) : AllTrees k 2 w := by
  classical
  let _ : Fintype (Separated k) := sepFintype k
  obtain ⟨code⟩ := choose_states w (Separated k) ((separated_card k).trans_le hw)
  intro d root leaf l r ord par le
  let read (a : Fin d) (b : Bool) (i : Fin w) : Prop :=
    ∃ p : Separated k,code p=i ∧ ∀ e,leaf a=some e → p.val=leafState e b
  let join (_ : Fin d) (i j z : Fin w) : Prop :=
    ∃ p q u : Separated k,code p=i ∧ code q=j ∧ code u=z ∧ u.val=p.val⊔q.val
  let acc (i : Fin w) : Prop := ∃ p : Separated k,code p=i
  refine ⟨read,join,acc,fun x => ?_⟩
  let value := nodeValue leaf l r ord x
  obtain ⟨root_eq,ancestor⟩ := root_value ord par le x
  let Q := {lab : Fin d→Fin w // Run root leaf l r read join acc x lab}
  have recover (lab : Q) : ∀ a,∃ p : Separated k,p.val=value a ∧ code p=lab.val a := by
    have byVal : ∀ j (a : Fin d),a.val=j → ∃ p : Separated k,p.val=value a ∧ code p=lab.val a := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro a ha
        cases eq : leaf a with
        | some e =>
          obtain ⟨p,pcode,h⟩ := (lab.property.2 a).1 e eq
          exact ⟨p,(h e eq).trans (node_leaf ord x eq).symm,pcode⟩
        | none =>
          obtain ⟨p,q,u,pi,qi,ui,eqjoin⟩ := (lab.property.2 a).2 eq
          obtain ⟨lp,lv,li⟩ := ih _ (ha ▸ (ord a eq).1) (l a) rfl
          obtain ⟨rp,rv,ri⟩ := ih _ (ha ▸ (ord a eq).2.1) (r a) rfl
          have ep : p=lp := code.injective (pi.trans li.symm)
          have eq' : q=rp := code.injective (qi.trans ri.symm)
          exact ⟨u,by rw [eqjoin,ep,eq',lv,rv]; exact (node_join ord x eq).symm,ui⟩
    exact fun a => byVal a.val a rfl
  have one (a b : Q) : a=b := by
    apply Subtype.ext
    funext i
    obtain ⟨p,hp,ep⟩ := recover a i
    obtain ⟨q,hq,eq⟩ := recover b i
    exact ep.symm.trans ((congrArg code (Subtype.ext (hp.trans hq.symm))).trans eq)
  have target_of (lab : Q) : Target x := by
    obtain ⟨p,eq,_⟩ := recover lab root
    apply (target_conn x).mpr
    change ¬(closure x).r s t
    exact (eq.trans root_eq) ▸ p.property
  change numRuns root leaf l r read join acc x = @ite Nat (Target x) (Classical.propDecidable _) 1 0
  rw [card_runs]
  by_cases h : Target x
  · simp only [h,ite_true]
    have hg : ∀ a,¬(value a).r s t := fun a contra => (target_conn x).mp h
      (show (closure x).r s t from root_eq ▸ (ancestor a contra))
    let localState (a : Fin d) : Separated k := ⟨value a,hg a⟩
    let lab (a : Fin d) := code (localState a)
    have ok : Run root leaf l r read join acc x lab := by
      refine ⟨⟨localState root,rfl⟩,fun a => ⟨?_,?_⟩⟩
      · intro e eq
        exact ⟨localState a,rfl,fun j hj => by have ej := Option.some.inj (eq.symm.trans hj); subst j; exact node_leaf ord x eq⟩
      · intro eq
        exact ⟨localState (l a),localState (r a),localState a,rfl,rfl,rfl,node_join ord x eq⟩
    exact (Nat.card_congr (Equiv.ofBijective (fun _ : Fin 1 => (⟨lab,ok⟩ : Q))
      ⟨fun _ _ _ => Subsingleton.elim _ _,fun q => ⟨0,one _ q⟩⟩)).symm.trans (by simp)
  · simp only [h,ite_false]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun lab : Q => h (target_of lab)⟩)

theorem census (p : Partition k) (q : Nat) [Fintype (Separated k)] :
    Nat.card (Coloring p q) =
      ∑ j : Separated k, if p ≤ j.val then q.descFactorial (freeCount j.val) else 0 := by
  classical
  let S := Σ j : Separated k, {_c : ExactColoring j.val q // p ≤ j.val}
  let f (a : S) : Coloring p q :=
    ⟨a.2.val.val,by rw [a.2.val.property]; exact a.2.property⟩
  have inj : Function.Injective f := by
    rintro ⟨j,a⟩ ⟨i,b⟩ eq
    have e : a.val.val=b.val.val := congrArg (fun z : Coloring p q => z.val) eq
    have ne : j=i := Subtype.ext (a.val.property.symm.trans
      ((congrArg (fun z : Pinned k q => Setoid.ker z.val) e).trans b.val.property))
    subst i
    exact congrArg (Sigma.mk j) (Subtype.ext (Subtype.ext e))
  have sur : Function.Surjective f := by
    intro a
    let j : Separated k := ⟨Setoid.ker a.val.val,fun e =>
      terminals (a.val.property.1.symm.trans (e.trans a.val.property.2))⟩
    exact ⟨⟨j,⟨⟨a.val,rfl⟩,a.property⟩⟩,Subtype.ext rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)]
  unfold S
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : p ≤ j.val
  · simp only [h,ite_true]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))).trans
      (exactColor_card j.property q)
  · simp only [h,ite_false]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun x => x.property⟩)

theorem free_le (p : Partition k) : freeCount p ≤ k := by
  have c := Nat.card_le_card_of_surjective (Quotient.mk p) Quotient.mk_surjective
  rw [Nat.card_eq_fintype_card (α:=V k),Fintype.card_fin] at c
  unfold freeCount
  omega

open Polynomial

noncomputable def falling (j : Nat) : ℚ[X] :=
  ∏ i ∈ Finset.range j, (X-C (i:ℚ))

theorem falling_eval (j q : Nat) (h : j ≤ q) : (falling j).eval (q:ℚ)=(q.descFactorial j:ℚ) := by
  rw [falling,eval_prod,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [eval_sub,eval_X,eval_C]
  rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]

theorem falling_nonzero (j : Nat) : (falling j).eval (-1) ≠ 0 := by
  rw [falling,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp only [eval_sub,eval_X,eval_C]
  have hi : (0:ℚ) ≤ i := by positivity
  linarith

theorem weight_sum (p : Partition k) [Fintype (Separated k)] :
    (∑ j : Separated k, if p ≤ j.val then (falling (freeCount j.val)).eval (-1) else 0) =
      if p.r s t then 0 else (1:ℚ) := by
  classical
  by_cases h : p.r s t
  · simp only [h,ite_true]
    apply Finset.sum_eq_zero
    intro j _
    have e : ¬p ≤ j.val := fun e => j.property (e h)
    simp [e]
  · simp only [h,ite_false]
    let left : ℚ[X] := (X+C 2)^freeCount p
    let right : ℚ[X] := ∑ j : Separated k, if p ≤ j.val then falling (freeCount j.val) else 0
    have e : left=right := by
      apply Polynomial.eq_of_infinite_eval_eq _ _
      have inj : Function.Injective (fun q : Nat => ((q+k:Nat):ℚ)) := by
        intro a b eq
        change ((a+k:Nat):ℚ)=((b+k:Nat):ℚ) at eq
        exact Nat.add_right_cancel (by exact_mod_cast eq)
      refine (Set.infinite_range_of_injective inj).mono ?_
      rintro x ⟨q,rfl⟩
      have c := (color_card h (q+k)).symm.trans (census p (q+k))
      have hh (j : Separated k) : freeCount j.val ≤ q+k := (free_le _).trans (Nat.le_add_left _ _)
      have rhs : right.eval ((q+k:Nat):ℚ) =
          (∑ j : Separated k, if p ≤ j.val then ((q+k).descFactorial (freeCount j.val):ℚ) else 0) := by
        change evalRingHom _ (∑ j : Separated k, _) = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases a : p ≤ i.val
        · simp only [a,ite_true]
          exact falling_eval _ _ (hh i)
        · simp [a]
      change left.eval ((q+k:Nat):ℚ)=right.eval ((q+k:Nat):ℚ)
      rw [rhs]
      unfold left
      rw [eval_pow,eval_add,eval_X,eval_C]
      exact_mod_cast c
    have ee := congrArg (Polynomial.eval (-1)) e
    have el : left.eval (-1)=1 := by
      rw [show (-1:ℚ)=-1 by rfl]
      norm_num [left]
    have er : right.eval (-1) =
        ∑ j : Separated k, if p ≤ j.val then (falling (freeCount j.val)).eval (-1) else 0 := by
      change evalRingHom _ (∑ j : Separated k, _) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : p ≤ j.val <;> simp [hj]
    exact er.symm.trans (ee.symm.trans el)

theorem bin_census (p : Partition k) (u : Nat) [Fintype (Separated k)] (hu : u ≤ 1) :
    Nat.card (Coloring p u) =
      ∑ j : {j : Separated k // freeCount j.val ≤ u}, if p ≤ j.val.val then 1 else 0 := by
  classical
  rw [census p u]
  calc
    _ = ∑ j ∈ Finset.univ.filter (fun j : Separated k => freeCount j.val ≤ u),
        if p≤j.val then (1:Nat) else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hb : freeCount j.val≤u
      · have e : u.descFactorial (freeCount j.val)=1 := by
          obtain z|z : freeCount j.val=0 ∨ freeCount j.val=1 := by omega
          · simp [z]
          · have hu' : u=1 := by omega
            simp [z,hu']
        simp [hb,e]
      · have z := Nat.descFactorial_of_lt (show u<freeCount j.val from lt_of_not_ge hb)
        simp [hb,z]
    _ = _ := Finset.sum_subtype _ (by intro x; simp) _

theorem floor_free (k : Nat) : freeCount (⊥ : Partition k)=k := by
  let e : V k ≃ Quotient (⊥ : Partition k) :=
    Equiv.ofBijective (Quotient.mk _) ⟨fun x y eq => Quotient.exact eq,Quotient.mk_surjective⟩
  unfold freeCount
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fin]
  simp

theorem small_parts (u : Nat) [Fintype (Separated k)] (hu : u ≤ 1) :
    Fintype.card {j : Separated k // freeCount j.val ≤ u} = (u+2)^k := by
  classical
  have h : ¬(⊥ : Partition k).r s t := terminals
  have e := (color_card h u).symm.trans (bin_census (⊥ : Partition k) u hu)
  simpa only [floor_free,bot_le,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.cast_id] using e.symm

theorem free_two_unique {a b : Separated k} (ha : freeCount a.val=0) (hb : a.val ≤ b.val) : a=b := by
  classical
  let _ : Fintype (Quotient a.val) := Fintype.ofFinite _
  let _ : Fintype (Quotient b.val) := Fintype.ofFinite _
  have two (p : Separated k) : 2 ≤ Nat.card (Quotient p.val) := by
    have cc := Nat.card_le_card_of_injective (fun x : Bool =>
      if x then Quotient.mk p.val s else Quotient.mk p.val t)
      (by intro x y eq; cases x <;> cases y <;> simp_all [repr_distinct p.property,Ne.symm (repr_distinct p.property)])
    simpa using cc
  let F : Quotient a.val→Quotient b.val :=
    Quotient.lift (Quotient.mk b.val) (fun _ _ h => Quotient.sound (hb h))
  have sur : Function.Surjective F := by
    intro q
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk _ x,rfl⟩
  have ha' := two a
  have hb' := two b
  have hc := Nat.card_le_card_of_surjective F sur
  have eq : Nat.card (Quotient a.val)=Nat.card (Quotient b.val) := by unfold freeCount at ha; omega
  have inj := ((Fintype.bijective_iff_surjective_and_card F).mpr
    ⟨sur,by simpa only [Nat.card_eq_fintype_card] using eq⟩).1
  apply Subtype.ext
  apply le_antisymm hb
  intro x y h
  exact Quotient.exact (inj (Quotient.sound h))

def span (m : Nat) : Nat := 2*m-1
def nodes (m : Nat) : Nat := 2*span m+1

def last (m : Nat) (hm : 0 < m) : Fin (span m) := ⟨span m-1,by unfold span; omega⟩
def top (m : Nat) : Fin (nodes m) := ⟨2*span m,by unfold nodes; omega⟩

def arm (m : Nat) (b : Bool) (i : Fin (span m)) : Fin (nodes m) :=
  ⟨if b then span m+i.val else i.val,by cases b <;> simp [nodes] <;> omega⟩

theorem arm_ne_top (m : Nat) (b : Bool) (i : Fin (span m)) : arm m b i ≠ top m := by
  intro h
  have e := congrArg Fin.val h
  cases b <;> simp [arm,top] at e <;> omega

theorem arm_eq {m : Nat} {b c : Bool} {i j : Fin (span m)} :
    arm m b i=arm m c j ↔ b=c ∧ i=j := by
  constructor
  · intro h
    have z := congrArg Fin.val h
    cases b <;> cases c <;> simp [arm] at z ⊢
    · exact Fin.ext z
    · omega
    · omega
    · exact Fin.ext z
  · rintro ⟨rfl,rfl⟩
    rfl

theorem arm_mono {m : Nat} (b : Bool) : StrictMono (arm m b) := by
  intro i j h
  change i.val < j.val at h
  cases b <;> change (arm m _ i).val < (arm m _ j).val <;> simp [arm,h]

theorem every_node (m : Nat) (a : Fin (nodes m)) :
    a=top m ∨ ∃ b i,a=arm m b i := by
  by_cases e : a.val=2*span m
  · exact Or.inl (Fin.ext e)
  · right
    have h : a.val < 2*span m := by have := a.isLt; unfold nodes at this; omega
    by_cases hs : a.val < span m
    · exact ⟨false,⟨a.val,hs⟩,rfl⟩
    · exact ⟨true,⟨a.val-span m,by omega⟩,Fin.ext (by simp [arm]; omega)⟩

noncomputable def nodeEquiv (m : Nat) : ((Bool×Fin (span m)) ⊕ Unit) ≃ Fin (nodes m) :=
  Equiv.ofBijective (Sum.elim (fun a => arm m a.1 a.2) (fun _ => top m)) (by
    constructor
    · rintro (⟨b,i⟩|u) (⟨c,j⟩|v) e
      · have h := arm_eq.mp e
        exact congrArg Sum.inl (Prod.ext h.1 h.2)
      · exact (arm_ne_top _ _ _ e).elim
      · exact (arm_ne_top _ _ _ e.symm).elim
      · simp
    · intro a
      rcases every_node m a with h|⟨b,i,h⟩
      · exact ⟨Sum.inr (),h.symm⟩
      · exact ⟨Sum.inl (b,i),h.symm⟩)

noncomputable def assemble {m : Nat} {A : Type} (f : Bool→Fin (span m)→A) (root : A)
    (i : Fin (nodes m)) : A :=
  Sum.elim (fun a => f a.1 a.2) (fun _ => root) ((nodeEquiv m).symm i)

theorem assemble_arm {m : Nat} {A : Type} (f : Bool→Fin (span m)→A) (x : A)
    (b : Bool) (i : Fin (span m)) : assemble f x (arm m b i)=f b i := by
  change assemble f x (nodeEquiv m (Sum.inl (b,i)))=_
  simp [assemble]

theorem assemble_top {m : Nat} {A : Type} (f : Bool→Fin (span m)→A) (x : A) :
    assemble f x (top m)=x := by
  change assemble f x (nodeEquiv m (Sum.inr ()))=_
  simp [assemble]

def insideBank {m : Nat} (a : Fin (span m)) : Prop := 0 < a.val ∧ a.val % 2=0

def leftBank {m : Nat} (a : Fin (span m)) : Fin (span m) := ⟨a.val-2,by have := a.isLt; omega⟩
def rightBank {m : Nat} (a : Fin (span m)) : Fin (span m) := ⟨a.val-1,by have := a.isLt; omega⟩

noncomputable def bankLeaf {m : Nat} (e : Fin m ≃ Pair k) (b : Bool)
    (i : Fin (span m)) : Option (Edge k) :=
  if insideBank i then none else some (b,e ⟨(i.val+1)/2,by have := i.isLt; unfold span at this; omega⟩)

theorem bank_none {m : Nat} (e : Fin m≃Pair k) (b : Bool) (i : Fin (span m)) :
    bankLeaf e b i=none ↔ insideBank i := by
  by_cases h : insideBank i <;> simp [bankLeaf,h]

noncomputable def labLeaf {m : Nat} (e : Fin m≃Pair k) : Fin (nodes m)→Option (Edge k) :=
  assemble (bankLeaf e) none

noncomputable def labLeft (m : Nat) (hm : 0 < m) : Fin (nodes m)→Fin (nodes m) :=
  assemble (fun b a => arm m b (leftBank a)) (arm m false (last m hm))

noncomputable def labRight (m : Nat) (hm : 0 < m) : Fin (nodes m)→Fin (nodes m) :=
  assemble (fun b a => arm m b (rightBank a)) (arm m true (last m hm))

theorem bank_ord {m : Nat} (e : Fin m≃Pair k) (hm : 0 < m) :
    Ordered (labLeaf e) (labLeft m hm) (labRight m hm) := by
  intro a
  rcases every_node m a with eq|⟨b,i,eq⟩
  · subst a
    intro _
    unfold labLeft labRight
    simp only [assemble_top]
    refine ⟨?_,?_,fun h => Bool.false_ne_true (arm_eq.mp h).1⟩
    · change (arm m false (last m hm)).val < (top m).val
      simp only [arm,top,last, Bool.false_eq_true,ite_false]
      unfold span
      omega
    · change (arm m true (last m hm)).val < (top m).val
      simp only [arm,top,last,ite_true]
      unfold span
      omega
  · subst a
    simp only [labLeaf,labLeft,labRight,assemble_arm,bank_none]
    intro hi
    have h : 2 ≤ i.val := by unfold insideBank at hi; omega
    refine ⟨arm_mono b (by change i.val-2 < i.val; omega),arm_mono b (by change i.val-1 < i.val; omega),?_⟩
    intro e
    have ee := congrArg Fin.val (arm_eq.mp e).2
    dsimp [leftBank,rightBank] at ee
    omega

theorem bank_leaf_index {m : Nat} (e : Fin m ≃ Pair k) (b : Bool) (j : Fin m) :
    ∃! i : Fin (span m),bankLeaf e b i=some (b,e j) := by
  let i : Fin (span m) := ⟨if j.val=0 then 0 else 2*j.val-1,by
    have := j.isLt; unfold span; split <;> omega⟩
  have ni : ¬insideBank i := by
    unfold insideBank
    dsimp [i]
    split <;> rename_i h <;> omega
  have code : (i.val+1)/2=j.val := by
    dsimp [i]
    split <;> rename_i h <;> omega
  refine ⟨i,?_,?_⟩
  · have eq : (⟨(i.val+1)/2,by have h := i.isLt; unfold span at h; omega⟩ : Fin m)=j := Fin.ext code
    simp [bankLeaf,ni,eq]
  · intro a ha
    have na : ¬insideBank a := fun z => by simp [bankLeaf,z] at ha
    have ea : (a.val+1)/2=j.val := by
      simp only [bankLeaf,na,ite_false,Option.some.injEq,Prod.mk.injEq,true_and] at ha
      exact congrArg Fin.val (e.injective ha)
    apply Fin.ext
    unfold insideBank at na
    dsimp [i]
    split <;> rename_i h <;> omega

theorem bank_leaves {m : Nat} (e : Fin m≃Pair k) : Leaves (labLeaf e) := by
  rintro ⟨b,j⟩
  obtain ⟨i,hi,uniq⟩ := bank_leaf_index e b (e.symm j)
  have h : bankLeaf e b i=some (b,j) := by simpa using hi
  refine ⟨arm m b i,by simpa [labLeaf,assemble_arm] using h,?_⟩
  intro a ha
  rcases every_node m a with eq|⟨c,l,eq⟩
  · subst a
    simp [labLeaf,assemble_top] at ha
  · subst a
    have he : bankLeaf e c l=some (b,j) := by simpa [labLeaf,assemble_arm] using ha
    have hn : ¬insideBank l := fun hn => by simp [bankLeaf,hn] at he
    have eq : c=b := by
      simp only [bankLeaf,hn,ite_false,Option.some.injEq,Prod.mk.injEq] at he
      exact he.1
    subst c
    exact congrArg (arm m b) (uniq l (by simpa using he))

theorem local_parent {m : Nat} (hm : 0 < m) (a : Fin (span m)) :
    (a=last m hm → ¬∃ b : Fin (span m),insideBank b ∧ (leftBank b=a ∨ rightBank b=a)) ∧
    (a ≠ last m hm → ∃! b : Fin (span m),insideBank b ∧ (leftBank b=a ∨ rightBank b=a)) := by
  have las : (last m hm).val % 2=0 := by simp only [last,span]; omega
  have ml : (last m hm).val+1=span m := by simp only [last,span]; omega
  have identify (b : Fin (span m)) (hb : insideBank b) (eq : leftBank b=a ∨ rightBank b=a) :
      b.val=if a.val % 2=0 then a.val+2 else a.val+1 := by
    unfold insideBank at hb
    rcases eq with eq|eq
    · have h := congrArg Fin.val eq
      dsimp [leftBank] at h
      have hh : a.val % 2=0 := by omega
      simp [hh]
      omega
    · have h := congrArg Fin.val eq
      dsimp [rightBank] at h
      have hh : a.val % 2 ≠ 0 := by omega
      simp [hh]
      omega
  constructor
  · rintro rfl ⟨b,hb,eq⟩
    have h := identify b hb eq
    have bi := b.isLt
    simp [las] at h
    omega
  · intro hn
    have aLt : a.val < (last m hm).val := by
      have ne : a.val ≠ (last m hm).val := fun h => hn (Fin.ext h)
      have := a.isLt
      omega
    let b : Fin (span m) := ⟨if a.val % 2=0 then a.val+2 else a.val+1,by split <;> omega⟩
    have hb : insideBank b := by unfold insideBank; dsimp [b]; split <;> omega
    have eq : leftBank b=a ∨ rightBank b=a := by
      by_cases d : a.val % 2=0
      · exact Or.inl (Fin.ext (by simp [leftBank,b,d]))
      · exact Or.inr (Fin.ext (by simp [rightBank,b,d]))
    exact ⟨b,⟨hb,eq⟩,fun c hc => Fin.ext (identify c hc.1 hc.2)⟩

theorem bank_parents {m : Nat} (e : Fin m≃Pair k) (hm : 0 < m) :
    ParentRule (top m) (labLeaf e) (labLeft m hm) (labRight m hm) := by
  intro a
  rcases every_node m a with eq|⟨b,i,eq⟩
  · subst a
    simp only [ite_true]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨_,hc⟩ := mem_parents.mp hx
    rcases every_node m x with eq|⟨c,j,eq⟩
    · subst x
      simp only [labLeft,labRight,assemble_top] at hc
      exact hc.elim (arm_ne_top _ _ _) (arm_ne_top _ _ _)
    · subst x
      simp only [labLeft,labRight,assemble_arm] at hc
      exact hc.elim (arm_ne_top _ _ _) (arm_ne_top _ _ _)
  · subst a
    simp only [arm_ne_top,ite_false]
    let P := Parents (labLeaf e) (labLeft m hm) (labRight m hm) (arm m b i)
    have isRoot : top m∈P ↔ i=last m hm := by
      rw [mem_parents]
      simp only [labLeaf,labLeft,labRight,assemble_top,arm_eq,
        true_and]
      cases b <;> simp [eq_comm]
    have isArm (c : Bool) (j : Fin (span m)) :
        arm m c j∈P ↔ c=b ∧ insideBank j ∧ (leftBank j=i ∨ rightBank j=i) := by
      rw [mem_parents]
      simp only [labLeaf,labLeft,labRight,assemble_arm,arm_eq,bank_none]
      tauto
    by_cases h : i=last m hm
    · have eq : P={top m} := by
        ext a
        rw [Finset.mem_singleton]
        rcases every_node m a with eq|⟨c,j,eq⟩
        · subst a
          simp [isRoot,h]
        · subst a
          constructor
          · intro ha
            obtain ⟨_,hi,hh⟩ := (isArm c j).mp ha
            exact ((local_parent hm i).1 h ⟨j,hi,hh⟩).elim
          · exact fun e => (arm_ne_top _ _ _ e).elim
      change P.card=1
      rw [eq,Finset.card_singleton]
    · obtain ⟨j,hj,huniq⟩ := (local_parent hm i).2 h
      have eq : P={arm m b j} := by
        ext a
        rw [Finset.mem_singleton]
        rcases every_node m a with eq|⟨c,l,eq⟩
        · subst a
          rw [isRoot]
          exact ⟨fun n => (h n).elim,fun n => (arm_ne_top _ _ _ n.symm).elim⟩
        · subst a
          rw [isArm,arm_eq]
          constructor
          · rintro ⟨eq,hl,hr⟩
            exact ⟨eq,huniq l ⟨hl,hr⟩⟩
          · rintro ⟨rfl,rfl⟩
            exact ⟨rfl,hj⟩
      change P.card=1
      rw [eq,Finset.card_singleton]

def both {m : Nat} (a b : Pair m→Bool) (e : Edge m) : Bool := if e.1 then b e.2 else a e.2

def BankRun {m w : Nat} (enum : Fin m≃Pair k) (bank : Bool)
    (read : Fin (nodes m)→Bool→Fin w→Prop) (join : Fin (nodes m)→Fin w→Fin w→Fin w→Prop)
    (x : Pair k→Bool) (lab : Fin (span m)→Fin w) : Prop :=
  ∀ a,
    (∀ e,bankLeaf enum bank a=some e → read (arm m bank a) (x e.2) (lab a)) ∧
    (bankLeaf enum bank a=none → join (arm m bank a) (lab (leftBank a)) (lab (rightBank a)) (lab a))

abbrev LocalRun {m w : Nat} (enum : Fin m≃Pair k) (hm : 0 < m) (bank : Bool)
    (read : Fin (nodes m)→Bool→Fin w→Prop) (join : Fin (nodes m)→Fin w→Fin w→Fin w→Prop)
    (x : Pair k→Bool) (z : Fin w) :=
  {lab : Fin (span m)→Fin w // BankRun enum bank read join x lab ∧ lab (last m hm)=z}

theorem label_split {m w : Nat} (enum : Fin m≃Pair k) (hm : 0 < m)
    (read : Fin (nodes m)→Bool→Fin w→Prop) (join : Fin (nodes m)→Fin w→Fin w→Fin w→Prop)
    (acc : Fin w→Prop) (x y : Pair k→Bool) (lab : Fin (nodes m)→Fin w) :
    Run (top m) (labLeaf enum) (labLeft m hm) (labRight m hm) read join acc (both x y) lab ↔
    (acc (lab (top m)) ∧ join (top m) (lab (arm m false (last m hm))) (lab (arm m true (last m hm))) (lab (top m))) ∧
    BankRun enum false read join x (fun i => lab (arm m false i)) ∧
    BankRun enum true read join y (fun i => lab (arm m true i)) := by
  have edgeBank (b : Bool) (a : Fin (span m)) (e : Edge k) (h : bankLeaf enum b a=some e) : e.1=b := by
    by_cases ha : insideBank a
    · simp [bankLeaf,ha] at h
    · have hh := Option.some.inj (by simpa [bankLeaf,ha] using h)
      exact (congrArg Prod.fst hh).symm
  have side (b : Bool) : ∀ a (e : Edge k),bankLeaf enum b a=some e →
      both x y e=(if b then y e.2 else x e.2) := by
    intro a e he
    simp only [both,edgeBank b a e he]
  constructor
  · intro h
    refine ⟨⟨h.1,?_⟩,?_,?_⟩
    · simpa only [labLeft,labRight,assemble_top] using (h.2 (top m)).2
        (by simp [labLeaf,assemble_top])
    · intro a
      have h' := h.2 (arm m false a)
      simp only [labLeaf,labLeft,labRight,assemble_arm] at h'
      exact ⟨fun e he => by simpa only [side _ _ _ he,Bool.false_eq_true,ite_false] using h'.1 e he,h'.2⟩
    · intro a
      have h' := h.2 (arm m true a)
      simp only [labLeaf,labLeft,labRight,assemble_arm] at h'
      exact ⟨fun e he => by simpa only [side _ _ _ he,ite_true] using h'.1 e he,h'.2⟩
  · rintro ⟨⟨ha,hj⟩,hx,hy⟩
    refine ⟨ha,fun a => ?_⟩
    rcases every_node m a with eq|⟨b,i,eq⟩
    · subst a
      simp only [labLeaf,labLeft,labRight,assemble_top]
      refine ⟨?_,fun _ => hj⟩
      intro _ h
      cases h
    · subst a
      simp only [labLeaf,labLeft,labRight,assemble_arm]
      cases b
      · exact ⟨fun e he => by rw [side _ _ _ he]; exact (hx i).1 e he,(hx i).2⟩
      · exact ⟨fun e he => by rw [side _ _ _ he]; exact (hy i).1 e he,(hy i).2⟩

abbrev LeftRun {m w : Nat} (enum : Fin m≃Pair k) (hm : 0 < m)
    (read : Fin (nodes m)→Bool→Fin w→Prop) (join : Fin (nodes m)→Fin w→Fin w→Fin w→Prop)
    (x : Pair k→Bool) (z : Fin w) := LocalRun enum hm false read join x z

abbrev TailRun {m w : Nat} (enum : Fin m≃Pair k) (hm : 0 < m)
    (read : Fin (nodes m)→Bool→Fin w→Prop) (join : Fin (nodes m)→Fin w→Fin w→Fin w→Prop)
    (acc : Fin w→Prop) (x : Pair k→Bool) (z : Fin w) :=
  {q : (Fin (span m)→Fin w)×Fin w // BankRun enum true read join x q.1 ∧
    acc q.2 ∧ join (top m) z (q.1 (last m hm)) q.2}

theorem factor_runs {m w : Nat} (e : Fin m≃Pair k) (hm : 0 < m)
    (read : Fin (nodes m)→Bool→Fin w→Prop) (join : Fin (nodes m)→Fin w→Fin w→Fin w→Prop)
    (acc : Fin w→Prop) (x y : Pair k→Bool) :
    numRuns (top m) (labLeaf e) (labLeft m hm) (labRight m hm) read join acc (both x y) =
    ∑ z : Fin w, Nat.card (LeftRun e hm read join x z)*Nat.card (TailRun e hm read join acc y z) := by
  classical
  let A := {lab : Fin (nodes m)→Fin w // Run (top m) (labLeaf e) (labLeft m hm) (labRight m hm)
    read join acc (both x y) lab}
  let B := Σ z : Fin w, LeftRun e hm read join x z × TailRun e hm read join acc y z
  let f (a : A) : B := by
    have h := (label_split e hm read join acc x y a.val).mp a.property
    exact ⟨a.val (arm m false (last m hm)),
      ⟨(fun i => a.val (arm m false i)),h.2.1,rfl⟩,
      ⟨((fun i => a.val (arm m true i)),a.val (top m)),h.2.2,h.1.1,h.1.2⟩⟩
  have inj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    funext j
    rcases every_node m j with jj|⟨side,i,jj⟩
    · subst j
      exact congrArg (fun z : B => z.2.2.val.2) eq
    · subst j
      cases side
      · exact congrArg (fun z : B => z.2.1.val i) eq
      · exact congrArg (fun z : B => z.2.2.val.1 i) eq
  have sur : Function.Surjective f := by
    rintro ⟨z,lf,rt⟩
    let lab := assemble (m:=m) (fun b => if b then rt.val.1 else lf.val) rt.val.2
    have ran : Run (top m) (labLeaf e) (labLeft m hm) (labRight m hm) read join acc (both x y) lab := by
      apply (label_split e hm read join acc x y lab).mpr
      simp only [lab,assemble_top,assemble_arm,Bool.false_eq_true,ite_false,ite_true]
      exact ⟨⟨rt.property.2.1,lf.property.2.symm ▸ rt.property.2.2⟩,lf.property.1,rt.property.1⟩
    refine ⟨⟨lab,ran⟩,?_⟩
    have ev (i : Fin (span m)) : lab (arm m false i)=lf.val i := by simp [lab,assemble_arm]
    have er (i : Fin (span m)) : lab (arm m true i)=rt.val.1 i := by simp [lab,assemble_arm]
    have et : lab (top m)=rt.val.2 := by simp [lab,assemble_top]
    have rr : lab (arm m false (last m hm))=z := (ev _).trans lf.property.2
    apply Sigma.ext rr
    have equal {u v : Fin w} (h : u=v)
        (l : LeftRun e hm read join x u) (r : TailRun e hm read join acc y u)
        (l' : LeftRun e hm read join x v) (r' : TailRun e hm read join acc y v)
        (el : l.val=l'.val) (er : r.val=r'.val) :
        HEq (l,r) (l',r') := by subst v; exact heq_of_eq (Prod.ext (Subtype.ext el) (Subtype.ext er))
    apply equal rr
    · exact funext ev
    · exact Prod.ext (funext er) et
  rw [card_runs,Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)]
  unfold B
  simp only [Nat.card_sigma,Nat.card_prod]

noncomputable def bankInput (p : Partition k) (e : Pair k) : Bool :=
  if p.r e.val.1 e.val.2 then false else true

theorem bank_input (p : Partition k) (e : Pair k) :
    bankInput p e=false ↔ p.r e.val.1 e.val.2 := by
  by_cases h : p.r e.val.1 e.val.2 <;> simp [bankInput,h]

theorem banks_close (p q : Partition k) : closure (both (bankInput p) (bankInput q))=p⊔q := by
  apply le_antisymm
  · apply (closure_le _ _).mpr
    rintro ⟨b,e⟩ h
    cases b
    · exact (le_sup_left : p≤p⊔q) ((bank_input p e).mp h)
    · exact (le_sup_right : q≤p⊔q) ((bank_input q e).mp h)
  · apply sup_le
    · intro a b h
      rcases lt_trichotomy a b with lt|eq|lt
      · exact Relation.EqvGen.rel _ _ ⟨(false,⟨(a,b),lt⟩),(bank_input p _).mpr h,rfl,rfl⟩
      · subst b
        exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨(false,⟨(b,a),lt⟩),(bank_input p _).mpr (p.symm h),rfl,rfl⟩)
    · intro a b h
      rcases lt_trichotomy a b with lt|eq|lt
      · exact Relation.EqvGen.rel _ _ ⟨(true,⟨(a,b),lt⟩),(bank_input q _).mpr h,rfl,rfl⟩
      · subst b
        exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨(true,⟨(b,a),lt⟩),(bank_input q _).mpr (q.symm h),rfl,rfl⟩)

theorem banks_target (p q : Partition k) :
    Target (both (bankInput p) (bankInput q)) ↔ ¬(p⊔q).r s t := by
  rw [target_conn]
  change (¬(closure _).r s t) ↔ _
  rw [banks_close]

theorem encode_mono {p q : Partition k} (h : p ≤ q) : encode p⊆encode q := by
  rintro ⟨a,b⟩ hp
  exact mem_encode.mpr (h (mem_encode.mp hp))

theorem encode_inj : Function.Injective (encode (k:=k)) := by
  intro p q eq
  apply setoid_eq
  intro a b
  rw [← mem_encode (p:=p),eq,mem_encode]

noncomputable def zeta {F I : Type} [Zero F] [One F] (sub : I→Separated k) : Matrix I I F :=
  fun i j => if (sub i).val ≤ (sub j).val then 1 else 0

theorem zeta_unit {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    (sub : I→Separated k) (inj : Function.Injective sub) : IsUnit (zeta (F:=F) sub) := by
  classical
  let A := zeta (F:=F) sub
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g eq
  by_contra ne
  let v := f-g
  have hz : A.mulVec v=0 := by
    change A.mulVec (f-g)=0
    rw [Matrix.mulVec_sub,eq,sub_self]
  let S := Finset.univ.filter (fun j : I => v j ≠ 0)
  have nn : S.Nonempty := by
    have ex : ∃ i,f i ≠ g i := by
      by_contra! h
      exact ne (funext h)
    obtain ⟨i,h⟩ := ex
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub_ne_zero.mpr h⟩⟩
  let h (i : I) := (encode (sub i).val).card
  obtain ⟨j,hj,max⟩ := Finset.exists_max_image S h nn
  have unique (i : I) (ne : i ≠ j) : A j i*v i=0 := by
    by_cases hi : v i=0
    · rw [hi,mul_zero]
    · by_cases e : (sub j).val ≤ (sub i).val
      · have dc : h j < h i := by
          apply Finset.card_lt_card
          exact Finset.ssubset_iff_subset_ne.mpr ⟨encode_mono e,fun eq =>
            ne (inj (Subtype.ext (encode_inj eq.symm)))⟩
        exact (not_lt_of_ge (max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)) dc).elim
      · simp [A,zeta,e]
  have hh : (A.mulVec v) j=v j := by
    unfold Matrix.mulVec dotProduct
    rw [Finset.sum_eq_single j]
    · simp [A,zeta]
    · intro i _ hi
      exact unique i hi
    · simp
  exact (Finset.mem_filter.mp hj).2 (by rw [← hh,hz]; rfl)

theorem unit_from_zeta {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    (sub : I→Separated k) (inj : Function.Injective sub) (W : I→F) (hW : ∀ j,W j ≠ 0)
    (M : Matrix I I F)
    (h : ∀ i j,M i j =
      ∑ l : I, if ((sub i).val⊔(sub j).val) ≤ (sub l).val then W l else 0) :
    IsUnit M := by
  let Z := zeta (F:=F) sub
  let D := Matrix.diagonal W
  have hZ : IsUnit Z := zeta_unit sub inj
  have hZT : IsUnit Z.transpose := (Matrix.isUnit_transpose Z).mpr hZ
  have hD : IsUnit D := Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr (fun j => isUnit_iff_ne_zero.mpr (hW j)))
  have e : M=Z*D*Z.transpose := by
    ext i j
    rw [h,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.mul_diagonal,Matrix.transpose_apply]
    simp only [Z,zeta,sup_le_iff]
    by_cases a : (sub i).val ≤ (sub l).val <;> by_cases b : (sub j).val ≤ (sub l).val <;> simp [a,b]
  rw [e]
  exact (hZ.mul hD).mul hZT

theorem bank_factor {mode w : Nat} (h : AllTrees k mode w) :
    ∃ L R : Separated k→Fin w→Nat, ∀ u v : Separated k,
      Semantics mode (∑ z : Fin w,L u z*R v z) (¬(u.val⊔v.val).r s t) := by
  classical
  let m := Fintype.card (Pair k)
  have sol : (s : V k) < t := by
    change 0 < 1 % (k+2)
    rw [Nat.mod_eq_of_lt (by omega : 1 < k+2)]
    decide
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨(s,t),sol⟩⟩
  let e : Fin m≃Pair k := (Fintype.equivFin (Pair k)).symm
  obtain ⟨read,join,acc,runs⟩ := h (nodes m) (top m) (labLeaf e) (labLeft m hm) (labRight m hm)
    (bank_ord e hm) (bank_parents e hm) (bank_leaves e)
  refine ⟨fun u z => Nat.card (LeftRun e hm read join (bankInput u.val) z),
    fun v z => Nat.card (TailRun e hm read join acc (bankInput v.val) z),fun u v => ?_⟩
  have hs := runs (both (bankInput u.val) (bankInput v.val))
  rwa [factor_runs,show Target (both (bankInput u.val) (bankInput v.val)) =
    ¬(u.val⊔v.val).r s t from propext (banks_target u.val v.val)] at hs

theorem lower_exists {w : Nat} (h : AllTrees k 0 w) : 2^k ≤ w := by
  classical
  let _ : Fintype (Separated k) := sepFintype k
  let I := {j : Separated k // freeCount j.val=0}
  have ca : Fintype.card I=2^k := by
    have c := small_parts (k:=k) 0 (by decide)
    simpa only [Nat.le_zero] using c
  obtain ⟨L,R,run⟩ := bank_factor h
  have eo (i j : I) : (0 < (∑ z : Fin w,L i.val z*R j.val z)) ↔ i=j := by
    have h := run i.val j.val
    change (0 < (∑ z : Fin w,L i.val z*R j.val z) ↔ ¬(i.val.val⊔j.val.val).r s t) at h
    rw [h]
    constructor
    · intro hn
      let q : Separated k := ⟨i.val.val⊔j.val.val,hn⟩
      exact Subtype.ext ((free_two_unique (a:=i.val) (b:=q) i.property (le_sup_left : i.val.val ≤ q.val)).trans
        (free_two_unique (a:=j.val) (b:=q) j.property (le_sup_right : j.val.val ≤ q.val)).symm)
    · rintro rfl
      have e : i.val.val⊔i.val.val=i.val.val := sup_idem _
      exact fun h => i.val.property (e ▸ h)
  have q (i : I) : ∃ z : Fin w,0 < L i.val z*R i.val z := by
    have pos := (eo i i).mpr rfl
    by_contra! hc
    have eq : (∑ z : Fin w,L i.val z*R i.val z)=0 := Finset.sum_eq_zero (fun z _ => Nat.eq_zero_of_le_zero (hc z))
    omega
  let f (i : I) := Classical.choose (q i)
  have inj : Function.Injective f := by
    intro i j eq
    have hi := Nat.pos_of_mul_pos_right (Classical.choose_spec (q i))
    have hj := Nat.pos_of_mul_pos_left (Classical.choose_spec (q j))
    have hh : 0 < L i.val (f i)*R j.val (f i) := Nat.mul_pos hi (eq.symm ▸ hj)
    have q : L i.val (f i)*R j.val (f i) ≤ ∑ z : Fin w,L i.val z*R j.val z :=
      Finset.single_le_sum (f:=fun z => L i.val z*R j.val z) (fun z _ => Nat.zero_le _) (Finset.mem_univ (f i))
    exact (eo i j).mp (hh.trans_le q)
  have hh := Fintype.card_le_of_injective f inj
  rwa [ca,Fintype.card_fin] at hh

noncomputable def compat (F : Type) [Zero F] [One F] (u v : Separated k) : F :=
  if (u.val⊔v.val).r s t then 0 else 1

theorem factor_rank {F I : Type} [Field F] [Fintype I] {w : Nat}
    (M : Matrix I I F) (L R : I→Fin w→Nat)
    (h : ∀ i j,M i j=(↑(∑ z : Fin w,L i z*R j z):F)) : M.rank ≤ w := by
  let X : Matrix I (Fin w) F := fun i z => L i z
  let Y : Matrix (Fin w) I F := fun z i => R i z
  have e : M=X*Y := by
    ext i j
    rw [h,Matrix.mul_apply,Nat.cast_sum]
    simp [X,Y]
  rw [e]
  exact (Matrix.rank_mul_le_left X Y).trans (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width X)

theorem lower_odd {w : Nat} (h : AllTrees k 1 w) : 3^k ≤ w := by
  classical
  let _ : Fintype (Separated k) := sepFintype k
  let I := {j : Separated k // freeCount j.val ≤ 1}
  have ca : Fintype.card I=3^k := small_parts (k:=k) 1 (by decide)
  let M : Matrix I I (ZMod 2) := fun i j => compat _ i.val j.val
  have isU : IsUnit M := by
    apply unit_from_zeta (fun i : I => i.val) Subtype.val_injective (fun _ => 1) (fun _ => one_ne_zero)
    intro i j
    let p := i.val.val⊔j.val.val
    have h := congrArg (fun m : Nat => (m:ZMod 2)) (bin_census p 1 (by decide))
    simp only [Nat.cast_sum, apply_ite, Nat.cast_one, Nat.cast_zero] at h
    rw [← h]
    change compat _ i.val j.val = (Nat.card (Coloring p 1):ZMod 2)
    by_cases e : p.r s t
    · rw [coloring_empty e]
      simp [compat,p,e]
    · rw [color_card e 1,Nat.cast_pow]
      have hh : ((3:Nat):ZMod 2)=1 := by decide
      simp only [compat,p,e,ite_false,Nat.reduceAdd,hh,one_pow]
  obtain ⟨L,R,run⟩ := bank_factor h
  have rank : M.rank ≤ w := factor_rank M (fun i => L i.val) (fun i => R i.val) (by
    intro i j
    have e := run i.val j.val
    change (∑ z : Fin w,L i.val z*R j.val z) % 2 =
      @ite Nat (¬(i.val.val⊔j.val.val).r s t) (Classical.propDecidable _) 1 0 at e
    have ee := congrArg (fun n : Nat => (n:ZMod 2)) e
    rw [ZMod.natCast_mod] at ee
    by_cases h : (i.val.val⊔j.val.val).r s t <;> simpa [M,compat,h] using ee.symm)
  rwa [Matrix.rank_of_isUnit _ isU,ca] at rank

theorem lower_unique {w : Nat} (h : AllTrees k 2 w) : (split k).card ≤ w := by
  classical
  let _ : Fintype (Separated k) := sepFintype k
  let M : Matrix (Separated k) (Separated k) ℚ := fun i j => compat _ i j
  have isU : IsUnit M := by
    apply unit_from_zeta id (fun _ _ h => h) (fun j => (falling (freeCount j.val)).eval (-1))
      (fun _ => falling_nonzero _)
    intro i j
    exact (weight_sum (i.val⊔j.val)).symm
  obtain ⟨L,R,run⟩ := bank_factor h
  have rank : M.rank ≤ w := factor_rank M L R (by
    intro i j
    have e := run i j
    change (∑ z : Fin w,L i z*R j z) =
      @ite Nat (¬(i.val⊔j.val).r s t) (Classical.propDecidable _) 1 0 at e
    rw [e]
    by_cases h : (i.val⊔j.val).r s t <;> simp [M,compat,h])
  rw [Matrix.rank_of_isUnit _ isU,← Nat.card_eq_fintype_card,separated_card] at rank
  exact rank

theorem result (k w : Nat) : (AllTrees k 0 w ↔ 2^k ≤ w) ∧
    (AllTrees k 1 w ↔ 3^k ≤ w) ∧ (AllTrees k 2 w ↔ (split k).card ≤ w) := by
  exact ⟨⟨lower_exists,fun h => upper_color 0 w h 0 (Or.inl ⟨rfl,rfl⟩)⟩,
    ⟨lower_odd,fun h => upper_color 1 w h 1 (Or.inr ⟨rfl,rfl⟩)⟩,
    ⟨lower_unique,upper_unique w⟩⟩

noncomputable def rawRuns {d w : Nat} (root : Fin d) (leaf : Fin d→Option (Edge k)) (l r : Fin d→Fin d)
    (read : Fin d→Bool→Fin w→Prop) (join : Fin d→Fin w→Fin w→Fin w→Prop)
    (accept : Fin w→Prop) (x : Edge k→Bool) : Finset (Fin d→Fin w) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (Run root leaf l r read join accept x)

theorem raw_runs {d w : Nat} (root : Fin d) (leaf : Fin d→Option (Edge k)) (l r : Fin d→Fin d)
    (read : Fin d→Bool→Fin w→Prop) (join : Fin d→Fin w→Fin w→Fin w→Prop)
    (accept : Fin w→Prop) (x : Edge k→Bool) :
    (rawRuns root leaf l r read join accept x).card = numRuns root leaf l r read join accept x := by
  unfold numRuns
  apply congrArg Finset.card
  ext lab
  simp only [rawRuns,Finset.mem_filter,Finset.mem_univ,true_and]

noncomputable def rawSplit (k : Nat) : Finset (Finset (V k×V k)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let R := (Finset.univ : Finset (Finset (V k×V k))).filter
    (fun R => Equivalence (fun i j : V k => (i,j)∈R))
  R.filter (fun R => (s,t)∉R)

theorem raw_split (k : Nat) : rawSplit k=split k := by
  ext R
  simp only [rawSplit,split,rels,Finset.mem_filter,Finset.mem_univ,true_and]

def SemanticsRecorded (mode : Nat) (n : Nat) (p : Prop) : Prop :=
  @ite Prop (mode=0) (Classical.propDecidable _) (0<n ↔ p)
    (@ite Prop (mode=1) (Classical.propDecidable _)
      (n % 2 = @ite Nat p (Classical.propDecidable _) 1 0)
      (n = @ite Nat p (Classical.propDecidable _) 1 0))

theorem sem_eq (mode n : Nat) (p : Prop) :
    SemanticsRecorded mode n p ↔ Semantics mode n p := by
  by_cases a : mode=0 <;> by_cases b : mode=1 <;> simp [SemanticsRecorded,Semantics,a,b]

def AllTreesRecorded (k mode w : Nat) : Prop :=
  ∀ (d : Nat) (root : Fin d) (leaf : Fin d→Option (Edge k)) (l r : Fin d→Fin d),
    Ordered leaf l r → ParentRule root leaf l r → Leaves leaf →
    ∃ (read : Fin d→Bool→Fin w→Prop) (join : Fin d→Fin w→Fin w→Fin w→Prop) (accept : Fin w→Prop),
      ∀ x,SemanticsRecorded mode (rawRuns root leaf l r read join accept x).card (Target x)

theorem all_eq (k mode w : Nat) : AllTreesRecorded k mode w ↔ AllTrees k mode w := by
  simp only [AllTreesRecorded,AllTrees,sem_eq,raw_runs]

end PEqualNP.Outside.L_lib_3192_aux

open PEqualNP.Outside.L_lib_3192_aux in
theorem PEqualNP.Outside.L_lib_3192 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat,
  let V := Fin (k+2)
  let s : V := 0
  let t : V := 1
  let rels := (Finset.univ : Finset (Finset (V × V))).filter (fun R =>
    Equivalence (fun i j : V => (i,j) ∈ R))
  let split := rels.filter (fun R => (s,t) ∉ R)
  let Pair := {e : V × V // e.1 < e.2}
  let E := Bool × Pair
  let link := fun (f : Option V → Equiv.Perm (ZMod 3)) (i j : Option V) (a : ZMod 3) =>
    ∀ b : ZMod 3, b ≠ 0 → f i a ≠ f j b
  let target := fun (x : E → Bool) => ∃ f : Option V → Equiv.Perm (ZMod 3),
    link f none (some s) 0 ∧ link f none (some t) 1 ∧
    ∀ e : E, x e = false → link f (some e.2.val.1) (some e.2.val.2) 0
  let allTrees := fun (mode w : Nat) =>
    ∀ (d : Nat) (root : Fin d) (leaf : Fin d → Option E) (left right : Fin d → Fin d),
      (∀ a, leaf a = none → left a < a ∧ right a < a ∧ left a ≠ right a) →
      (∀ a, ((Finset.univ : Finset (Fin d)).filter (fun b =>
        leaf b = none ∧ (left b = a ∨ right b = a))).card = (if a = root then 0 else 1)) →
      (∀ e : E, ∃! a, leaf a = some e) →
      ∃ (read : Fin d → Bool → Fin w → Prop)
        (join : Fin d → Fin w → Fin w → Fin w → Prop) (accept : Fin w → Prop),
        ∀ x : E → Bool,
          let count := ((Finset.univ : Finset (Fin d → Fin w)).filter (fun lab =>
            accept (lab root) ∧ ∀ a,
              (∀ e, leaf a = some e → read a (x e) (lab a)) ∧
              (leaf a = none → join a (lab (left a)) (lab (right a)) (lab a)))).card
          if mode = 0 then (0 < count ↔ target x)
          else if mode = 1 then count % 2 = (if target x then 1 else 0)
          else count = (if target x then 1 else 0)
  ∀ w : Nat, (allTrees 0 w ↔ 2^k ≤ w) ∧
    (allTrees 1 w ↔ 3^k ≤ w) ∧ (allTrees 2 w ↔ split.card ≤ w) := by
  intro k
  dsimp only
  intro w
  change (AllTreesRecorded k 0 w ↔ 2^k≤w) ∧
    (AllTreesRecorded k 1 w ↔ 3^k≤w) ∧ (AllTreesRecorded k 2 w ↔ (rawSplit k).card≤w)
  simpa only [all_eq,raw_split] using result k w
