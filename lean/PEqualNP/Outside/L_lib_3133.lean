import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3133

abbrev Q := ZMod 3

def sign (s : Bool) : Q := if s then -1 else 1

def anchor {n : Nat} (S : Finset (Fin n)) (i : Fin n) : Prop :=
  i ∈ S ∧ ∀ j ∈ S, i ≤ j

def Links {n m : Nat} (u v : Fin m → Fin n) (F : Finset (Fin m)) (i j : Fin n) : Prop :=
  ∃ e ∈ F, u e = i ∧ v e = j

def Inside {n m : Nat} (S : Finset (Fin n)) (K : Finset (Fin m)) (u v : Fin m → Fin n) :
    Finset (Fin m) :=
  K.filter (fun e => u e ∈ S ∧ v e ∈ S)

noncomputable def Comp {n m : Nat} (S : Finset (Fin n)) (u v : Fin m → Fin n)
    (F : Finset (Fin m)) : Nat := by
  classical
  exact (S.image (fun i => S.filter (fun j => Relation.EqvGen (Links u v F) i j))).card

def GoodSign {n : Nat} (S : Finset (Fin n)) (tag : Fin n → Fin n)
    (h a : Fin n → Bool) : Prop :=
  (∀ i ∉ S, a i = false) ∧
  (∀ i, anchor S i → a i = false) ∧
  ∀ i ∈ S, ∀ j ∈ S, tag i = tag j → Bool.xor (a i) (h i) = Bool.xor (a j) (h j)

def GoodOffset {n : Nat} (S : Finset (Fin n)) (z : Fin n → Q) : Prop :=
  (∀ i ∉ S, z i = 0) ∧ (∀ i, anchor S i → z i = 0)

def EqSys {n m : Nat} (u v : Fin m → Fin n) (delta : Fin m → Q) (F : Finset (Fin m))
    (z : Fin n → Q) : Prop :=
  ∀ e ∈ F, z (u e) - z (v e) = delta e

def Kept {n m : Nat} (S : Finset (Fin n)) (tag : Fin n → Fin n) (h : Fin n → Bool)
    (u v : Fin m → Fin n) (K : Finset (Fin m)) (flip : Fin m → Bool) (shift : Fin m → Q)
    (f : Fin n → Bool × Q) : Prop :=
  (∀ i : Fin n, i ∉ S → f i = (false, 0)) ∧
  (∀ i ∈ S, (∀ j ∈ S, i ≤ j) → f i = (false, 0)) ∧
  (∀ i ∈ S, ∀ j ∈ S, tag i = tag j →
    Bool.xor (f i).1 (h i) = Bool.xor (f j).1 (h j)) ∧
  ∀ e ∈ Inside S K u v, ∀ j : Q,
    (f (u e)).2 + sign (f (u e)).1 * j ≠
    (f (v e)).2 + sign (f (v e)).1 * (shift e + sign (flip e) * j)

noncomputable def countPred {α : Type} [Fintype α] (p : α → Prop) : Nat := by
  classical
  exact (Finset.univ.filter p).card

theorem countPred_filter_eq {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    countPred p = (Finset.univ.filter p).card := by
  unfold countPred
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

theorem countPred_subtype {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    countPred p = Fintype.card {x // p x} := by
  rw [Fintype.card_subtype]
  exact countPred_filter_eq p

def Valid {n m : Nat} (S : Finset (Fin n)) (u v : Fin m → Fin n)
    (delta : Fin m → Q) (F : Finset (Fin m)) (z : Fin n → Q) : Prop :=
  GoodOffset S z ∧ ∀ e ∈ F, z (u e) - z (v e) ≠ delta e

private theorem normalSignTwice (a : Bool) (z : Q) :
    sign a * (sign a * z) = z := by
  cases a <;> simp [sign]

private theorem normalSignZero (a : Bool) (z : Q) :
    sign a * z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have h := congrArg (fun x : Q => sign a * x) hz
    simpa only [normalSignTwice, mul_zero] using h
  · rintro rfl
    exact mul_zero _

private theorem normalSignFactor (a h : Bool) :
    sign (Bool.xor a h) * sign a = sign h := by
  cases a <;> cases h <;> simp [Bool.xor, sign]

private theorem normalEdge (a b x y d : Bool) (r s t : Q)
    (hc : Bool.xor a x = Bool.xor b y) (hd : Bool.xor x y = d) :
    (∀ j : Q, r + sign a * j ≠ s + sign b * (t + sign d * j)) ↔
      sign (Bool.xor a x) * r - sign (Bool.xor b y) * s ≠ sign y * t := by
  have hslope : sign a = sign b * sign d := by
    subst d
    cases a <;> cases b <;> cases x <;> cases y <;>
      simp_all [Bool.xor, sign]
  have hcollision (j : Q) :
      r + sign a * j = s + sign b * (t + sign d * j) ↔ r = s + sign b * t := by
    have h : s + sign b * (t + sign d * j) = (s + sign b * t) + sign a * j := by
      rw [mul_add, ← mul_assoc (sign b) (sign d) j, ← hslope, add_assoc]
    rw [h]
    exact ⟨fun he => add_right_cancel he, fun he => congrArg (fun z : Q => z + sign a * j) he⟩
  have hconst : r = s + sign b * t ↔
      sign (Bool.xor a x) * r - sign (Bool.xor b y) * s = sign y * t := by
    rw [hc, sub_eq_iff_eq_add, add_comm (sign y * t)]
    have h : sign (Bool.xor b y) * (s + sign b * t) =
        sign (Bool.xor b y) * s + sign y * t := by
      rw [mul_add, ← mul_assoc (sign (Bool.xor b y)) (sign b) t, normalSignFactor]
    rw [← h]
    constructor
    · exact fun he => congrArg (fun z : Q => sign (Bool.xor b y) * z) he
    · intro he
      have he' := congrArg (fun z : Q => sign (Bool.xor b y) * z) he
      simpa only [normalSignTwice] using he'
  constructor
  · intro h he
    exact h 0 ((hcollision 0).2 (hconst.2 he))
  · intro h j he
    exact h (hconst.1 ((hcollision j).1 he))

private def normalScale {n : Nat} (h a : Fin n → Bool) (z : Fin n → Q) : Fin n → Q :=
  fun i => sign (Bool.xor (a i) (h i)) * z i

private theorem normalScaleTwice {n : Nat} (h a : Fin n → Bool) (z : Fin n → Q) :
    normalScale h a (normalScale h a z) = z := by
  funext i
  exact normalSignTwice (Bool.xor (a i) (h i)) (z i)

private theorem normalKept {n m : Nat} (S : Finset (Fin n)) (tag : Fin n → Fin n)
    (h : Fin n → Bool) (u v : Fin m → Fin n) (K : Finset (Fin m))
    (flip : Fin m → Bool) (shift : Fin m → Q)
    (ht : ∀ i j, tag i = tag j ↔ Relation.EqvGen (Links u v K) i j)
    (hh : ∀ e ∈ K, Bool.xor (h (u e)) (h (v e)) = flip e)
    (f : Fin n → Bool × Q) :
    Kept S tag h u v K flip shift f ↔
      GoodSign S tag h (fun i => (f i).1) ∧
        Valid S u v (fun e => sign (h (v e)) * shift e) (Inside S K u v)
          (normalScale h (fun i => (f i).1) (fun i => (f i).2)) := by
  have hedge (hg : GoodSign S tag h (fun i => (f i).1)) (e : Fin m)
      (he : e ∈ Inside S K u v) :
      (∀ j : Q, (f (u e)).2 + sign (f (u e)).1 * j ≠
        (f (v e)).2 + sign (f (v e)).1 * (shift e + sign (flip e) * j)) ↔
        normalScale h (fun i => (f i).1) (fun i => (f i).2) (u e) -
          normalScale h (fun i => (f i).1) (fun i => (f i).2) (v e) ≠
            sign (h (v e)) * shift e := by
    have hem : e ∈ K ∧ u e ∈ S ∧ v e ∈ S := by
      simpa only [Inside, Finset.mem_filter] using he
    have htag : tag (u e) = tag (v e) :=
      (ht (u e) (v e)).2 (Relation.EqvGen.rel _ _ ⟨e, hem.1, rfl, rfl⟩)
    exact normalEdge (f (u e)).1 (f (v e)).1 (h (u e)) (h (v e)) (flip e)
      (f (u e)).2 (f (v e)).2 (shift e)
      (hg.2.2 (u e) hem.2.1 (v e) hem.2.2 htag) (hh e hem.1)
  have hzero (i : Fin n) :
      normalScale h (fun j => (f j).1) (fun j => (f j).2) i = 0 ↔ (f i).2 = 0 :=
    normalSignZero (Bool.xor (f i).1 (h i)) (f i).2
  constructor
  · rintro ⟨hout, hanchor, htag, havoid⟩
    have hg : GoodSign S tag h (fun i => (f i).1) := by
      refine ⟨?_, ?_, htag⟩
      · intro i hi
        exact congrArg Prod.fst (hout i hi)
      · intro i hi
        exact congrArg Prod.fst (hanchor i hi.1 hi.2)
    refine ⟨hg, ⟨?_, ?_⟩, ?_⟩
    · intro i hi
      exact (hzero i).2 (congrArg Prod.snd (hout i hi))
    · intro i hi
      exact (hzero i).2 (congrArg Prod.snd (hanchor i hi.1 hi.2))
    · intro e he
      exact (hedge hg e he).1 (havoid e he)
  · rintro ⟨hg, hv⟩
    refine ⟨?_, ?_, hg.2.2, ?_⟩
    · intro i hi
      exact Prod.ext (hg.1 i hi) ((hzero i).1 (hv.1.1 i hi))
    · intro i hi hmin
      exact Prod.ext (hg.2.1 i ⟨hi, hmin⟩) ((hzero i).1 (hv.1.2 i ⟨hi, hmin⟩))
    · intro e he
      exact (hedge hg e he).2 (hv.2 e he)

private theorem normalCount {α : Type} [Fintype α] (p : α → Prop)
    [Fintype {x // p x}] : Fintype.card {x // p x} = countPred p := by
  unfold countPred
  apply Fintype.card_of_subtype
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem normalCard {n m : Nat} (S : Finset (Fin n)) (tag : Fin n → Fin n)
    (h : Fin n → Bool) (u v : Fin m → Fin n) (K : Finset (Fin m))
    (flip : Fin m → Bool) (shift : Fin m → Q)
    (ht : ∀ i j, tag i = tag j ↔ Relation.EqvGen (Links u v K) i j)
    (hh : ∀ e ∈ K, Bool.xor (h (u e)) (h (v e)) = flip e) :
    countPred (Kept S tag h u v K flip shift) =
      countPred (GoodSign S tag h) *
        countPred (Valid S u v (fun e => sign (h (v e)) * shift e) (Inside S K u v)) := by
  classical
  let valid := Valid S u v (fun e => sign (h (v e)) * shift e) (Inside S K u v)
  let e : {f // Kept S tag h u v K flip shift f} ≃
      {a // GoodSign S tag h a} × {z // valid z} :=
    { toFun := fun f =>
        let hf := (normalKept S tag h u v K flip shift ht hh f.val).1 f.property
        (⟨fun i => (f.val i).1, hf.1⟩,
          ⟨normalScale h (fun i => (f.val i).1) (fun i => (f.val i).2), hf.2⟩)
      invFun := fun p => by
        refine ⟨fun i => (p.1.val i, normalScale h p.1.val p.2.val i), ?_⟩
        apply (normalKept S tag h u v K flip shift ht hh _).2
        refine ⟨p.1.property, ?_⟩
        change valid (normalScale h p.1.val (normalScale h p.1.val p.2.val))
        rw [normalScaleTwice]
        exact p.2.property
      left_inv := by
        intro f
        apply Subtype.ext
        funext i
        exact Prod.ext rfl (normalSignTwice (Bool.xor (f.val i).1 (h i)) (f.val i).2)
      right_inv := by
        intro p
        apply Prod.ext
        · exact Subtype.ext rfl
        · exact Subtype.ext (normalScaleTwice h p.1.val p.2.val) }
  simpa only [Fintype.card_prod, normalCount, valid] using Fintype.card_congr e

private theorem signCard_xor_cancel (a b : Bool) :
    Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> rfl

theorem signCard {n : Nat} (S : Finset (Fin n)) (tag : Fin n → Fin n)
    (h : Fin n → Bool) : countPred (GoodSign S tag h) = 2 ^ ((S.image tag).card - 1) := by
  classical
  have hcount : countPred (GoodSign S tag h) = Fintype.card {a // GoodSign S tag h a} := by
    rw [Fintype.card_subtype]
    unfold countPred
    congr 1
  rw [hcount]
  by_cases hs : S.Nonempty
  · let root := S.min' hs
    have hroot : anchor S root := ⟨Finset.min'_mem S hs, fun i hi => Finset.min'_le S i hi⟩
    have root_mem : tag root ∈ S.image tag := Finset.mem_image.mpr ⟨root, hroot.1, rfl⟩
    let T := (S.image tag).erase (tag root)
    have has_rep (t : T) : ∃ i ∈ S, tag i = t.val :=
      Finset.mem_image.mp (Finset.mem_of_mem_erase t.property)
    let rep (t : T) : Fin n := Classical.choose (has_rep t)
    have rep_mem (t : T) : rep t ∈ S := (Classical.choose_spec (has_rep t)).1
    have rep_tag (t : T) : tag (rep t) = t.val := (Classical.choose_spec (has_rep t)).2
    let classBit (bits : T → Bool) (t : Fin n) : Bool :=
      if ht : t ∈ T then bits ⟨t, ht⟩ else h root
    let read (a : {a // GoodSign S tag h a}) (t : T) : Bool :=
      Bool.xor (a.val (rep t)) (h (rep t))
    let write (bits : T → Bool) (i : Fin n) : Bool :=
      if i ∈ S then Bool.xor (classBit bits (tag i)) (h i) else false
    have write_xor (bits : T → Bool) (i : Fin n) (hi : i ∈ S) :
        Bool.xor (write bits i) (h i) = classBit bits (tag i) := by
      simp only [write, if_pos hi, signCard_xor_cancel]
    have write_good (bits : T → Bool) : GoodSign S tag h (write bits) := by
      refine ⟨fun i hi => if_neg hi, ?_, ?_⟩
      · intro i hi
        have hi_root : i = root := le_antisymm (hi.2 root hroot.1) (hroot.2 i hi.1)
        subst i
        have hn : tag root ∉ T := by simp [T]
        simp only [write, classBit, if_pos hroot.1, dif_neg hn, Bool.xor_self]
      · intro i hi j hj hij
        rw [write_xor bits i hi, write_xor bits j hj, hij]
    have read_classBit (a : {a // GoodSign S tag h a}) (i : Fin n) (hi : i ∈ S) :
        classBit (read a) (tag i) = Bool.xor (a.val i) (h i) := by
      by_cases ht : tag i ∈ T
      · let t : T := ⟨tag i, ht⟩
        simpa only [classBit, dif_pos ht, read, t] using
          a.property.2.2 (rep t) (rep_mem t) i hi (rep_tag t)
      · have hi_tag : tag i = tag root := by
          by_contra hne
          exact ht (Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩)
        calc
          classBit (read a) (tag i) = h root := dif_neg ht
          _ = Bool.xor (a.val root) (h root) := by
            rw [a.property.2.1 root hroot, Bool.false_xor]
          _ = Bool.xor (a.val i) (h i) :=
            a.property.2.2 root hroot.1 i hi hi_tag.symm
    let e : {a // GoodSign S tag h a} ≃ (T → Bool) :=
      { toFun := read
        invFun := fun bits => ⟨write bits, write_good bits⟩
        left_inv := by
          intro a
          apply Subtype.ext
          funext i
          change write (read a) i = a.val i
          by_cases hi : i ∈ S
          · simp only [write, if_pos hi, read_classBit a i hi, signCard_xor_cancel]
          · simp only [write, if_neg hi, a.property.1 i hi]
        right_inv := by
          intro bits
          funext t
          change Bool.xor (write bits (rep t)) (h (rep t)) = bits t
          rw [write_xor bits (rep t) (rep_mem t), rep_tag t]
          exact dif_pos t.property }
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact congrArg (fun k : Nat => 2 ^ k) (Finset.card_erase_of_mem root_mem)
  · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    let e : {a // GoodSign S tag h a} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨fun _ => false, by simp [GoodSign, anchor, hS]⟩
        left_inv := by
          intro a
          apply Subtype.ext
          funext i
          exact (a.property.1 i (by simp [hS])).symm
        right_inv := by intro x; cases x; rfl }
    rw [Fintype.card_congr e]
    simp [hS]

private theorem offset_difference_constant {n m : Nat}
    {u v : Fin m → Fin n} {delta : Fin m → Q} {F : Finset (Fin m)}
    {base z : Fin n → Q} (hbase : EqSys u v delta F base) (hz : EqSys u v delta F z)
    {i j : Fin n} (h : Relation.EqvGen (Links u v F) i j) :
    z i - base i = z j - base j := by
  induction h with
  | rel i j h =>
      obtain ⟨e, he, rfl, rfl⟩ := h
      apply sub_eq_zero.mp
      calc
        (z (u e) - base (u e)) - (z (v e) - base (v e)) =
            (z (u e) - z (v e)) - (base (u e) - base (v e)) := by ring
        _ = 0 := by rw [hz e he, hbase e he, sub_self]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

open Classical in
theorem eqCard {n m : Nat} (S : Finset (Fin n)) (u v : Fin m → Fin n)
    (delta : Fin m → Q) (F : Finset (Fin m)) (hF : ∀ e ∈ F, u e ∈ S ∧ v e ∈ S) :
    (countPred (fun z => GoodOffset S z ∧ EqSys u v delta F z) : Int) =
      if ∃ z, EqSys u v delta F z then 3 ^ (Comp S u v F - 1) else 0 := by
  classical
  by_cases hconsistent : ∃ z, EqSys u v delta F z
  · rw [if_pos hconsistent]
    by_cases hS : S.Nonempty
    · obtain ⟨b, hb⟩ := hconsistent
      let a := S.min' hS
      have ha : anchor S a :=
        ⟨Finset.min'_mem S hS, fun j hj => Finset.min'_le S j hj⟩
      have anchor_eq (i : Fin n) (hi : anchor S i) : i = a :=
        le_antisymm (hi.2 a ha.1) (ha.2 i hi.1)
      let base : Fin n → Q := fun i => if i ∈ S then b i - b a else 0
      have hbase_anchor : base a = 0 := by
        simp [base, ha.1]
      have hbase : EqSys u v delta F base := by
        intro e he
        obtain ⟨hu, hv⟩ := hF e he
        change (if u e ∈ S then b (u e) - b a else 0) -
          (if v e ∈ S then b (v e) - b a else 0) = delta e
        rw [if_pos hu, if_pos hv, ← hb e he]
        ring
      let label : Fin n → Finset (Fin n) := fun i =>
        S.filter (fun j => Relation.EqvGen (Links u v F) i j)
      have label_mem (i k : Fin n) :
          k ∈ label i ↔ k ∈ S ∧ Relation.EqvGen (Links u v F) i k :=
        Finset.mem_filter
      have label_eq_of_related {i j : Fin n}
          (hij : Relation.EqvGen (Links u v F) i j) : label i = label j := by
        apply Finset.ext
        intro k
        simp only [label_mem]
        exact ⟨
          fun ⟨hk, hik⟩ => ⟨hk, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hij) hik⟩,
          fun ⟨hk, hjk⟩ => ⟨hk, Relation.EqvGen.trans _ _ _ hij hjk⟩⟩
      have related_of_label_eq {i j : Fin n} (hj : j ∈ S) (hij : label i = label j) :
          Relation.EqvGen (Links u v F) i j := by
        have hmem : j ∈ label j := (label_mem j j).mpr ⟨hj, Relation.EqvGen.refl j⟩
        rw [← hij] at hmem
        exact ((label_mem i j).mp hmem).2
      let classes := S.image label
      let free := classes.erase (label a)
      have hlabel_a : label a ∈ classes := Finset.mem_image_of_mem label ha.1
      have hfree_card : free.card = Comp S u v F - 1 :=
        Finset.card_erase_of_mem hlabel_a
      have rep_exists (C : ↥free) : ∃ i ∈ S, label i = (C : Finset (Fin n)) :=
        Finset.mem_image.mp (Finset.mem_erase.mp C.property).2
      let rep : ↥free → Fin n := fun C => Classical.choose (rep_exists C)
      have rep_mem (C : ↥free) : rep C ∈ S := (Classical.choose_spec (rep_exists C)).1
      have rep_label (C : ↥free) : label (rep C) = (C : Finset (Fin n)) :=
        (Classical.choose_spec (rep_exists C)).2
      let displacement (w : ↥free → Q) (C : Finset (Fin n)) : Q :=
        if hC : C ∈ free then w ⟨C, hC⟩ else 0
      let fill (w : ↥free → Q) (i : Fin n) : Q :=
        if i ∈ S then base i + displacement w (label i) else 0
      have fill_mem (w : ↥free → Q) (i : Fin n) (hi : i ∈ S) :
          fill w i = base i + displacement w (label i) := if_pos hi
      have fill_out (w : ↥free → Q) (i : Fin n) (hi : i ∉ S) : fill w i = 0 :=
        if_neg hi
      let p := fun z : Fin n → Q => GoodOffset S z ∧ EqSys u v delta F z
      have hfill (w : ↥free → Q) : p (fill w) := by
        refine ⟨⟨fill_out w, ?_⟩, ?_⟩
        · intro i hi
          rw [anchor_eq i hi, fill_mem w a ha.1, hbase_anchor]
          have hnot : label a ∉ free := Finset.notMem_erase _ _
          simp [displacement, hnot]
        · intro e he
          obtain ⟨hu, hv⟩ := hF e he
          have hlink : Relation.EqvGen (Links u v F) (u e) (v e) :=
            Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩
          rw [fill_mem w (u e) hu, fill_mem w (v e) hv, label_eq_of_related hlink,
            ← hbase e he]
          ring
      let read (z : {z // p z}) (C : ↥free) : Q := z.val (rep C) - base (rep C)
      let coordinates : (↥free → Q) ≃ {z // p z} :=
        { toFun := fun w => ⟨fill w, hfill w⟩
          invFun := read
          left_inv := by
            intro w
            funext C
            change fill w (rep C) - base (rep C) = w C
            rw [fill_mem w (rep C) (rep_mem C), rep_label C]
            have hC : (C : Finset (Fin n)) ∈ free := C.property
            simp [displacement, hC]
          right_inv := by
            intro z
            apply Subtype.ext
            funext i
            change fill (read z) i = z.val i
            by_cases hi : i ∈ S
            · rw [fill_mem (read z) i hi]
              by_cases hC : label i ∈ free
              · let C : ↥free := ⟨label i, hC⟩
                have hrel : Relation.EqvGen (Links u v F) (rep C) i :=
                  related_of_label_eq hi (rep_label C)
                have hd := offset_difference_constant hbase z.property.2 hrel
                have hvalue : displacement (read z) (label i) = read z C := by
                  exact dif_pos hC
                rw [hvalue]
                change base i + (z.val (rep C) - base (rep C)) = z.val i
                rw [hd]
                ring
              · have hlabel : label i = label a := by
                  by_contra hne
                  exact hC (Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem label hi⟩)
                have hrel : Relation.EqvGen (Links u v F) i a :=
                  related_of_label_eq ha.1 hlabel
                have hd := offset_difference_constant hbase z.property.2 hrel
                rw [z.property.1.2 a ha, hbase_anchor, sub_self] at hd
                simp [displacement, hC, sub_eq_zero.mp hd]
            · rw [fill_out (read z) i hi, z.property.1.1 i hi] }
      have hcount : countPred p = 3 ^ (Comp S u v F - 1) := by
        calc
          countPred p = Fintype.card {z // p z} := countPred_subtype p
          _ = Fintype.card (↥free → Q) := Fintype.card_congr coordinates.symm
          _ = 3 ^ (Comp S u v F - 1) := by
            rw [Fintype.card_fun, show Fintype.card Q = 3 from ZMod.card 3,
              Fintype.card_coe, hfree_card]
      exact_mod_cast hcount
    · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      have hFempty : F = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        simpa using (hF e he).1
      subst F
      have hfilter :
          (Finset.univ.filter (fun z : Fin n → Q =>
            GoodOffset ∅ z ∧ EqSys u v delta ∅ z)) = {fun _ => 0} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hz
          funext i
          exact hz.1.1 i (by simp)
        · rintro rfl
          simp [GoodOffset, anchor, EqSys]
      rw [countPred_filter_eq, hfilter]; simp [Comp]
  · rw [if_neg hconsistent]
    have hz : countPred (fun z => GoodOffset S z ∧ EqSys u v delta F z) = 0 := by
      rw [countPred_filter_eq]
      apply Finset.card_filter_eq_zero_iff.mpr
      exact fun z _ hz => hconsistent ⟨z, hz.2⟩
    simp [hz]

open Classical in
private theorem includeCount_eq_sum {α : Type} [Fintype α] (p : α → Prop) :
    (countPred p : Int) = Finset.univ.sum (fun x => if p x then 1 else 0) := by
  unfold countPred
  exact Finset.natCast_card_filter p Finset.univ

open Classical in
theorem includeCard {n m : Nat} (S : Finset (Fin n)) (u v : Fin m → Fin n)
    (delta : Fin m → Q) (F : Finset (Fin m)) :
    (countPred (Valid S u v delta F) : Int) =
      F.powerset.sum (fun J => (-1 : Int) ^ J.card *
        ((countPred (fun z => GoodOffset S z ∧ EqSys u v delta J z) : Nat) : Int)) := by
  classical
  symm
  calc
    _ = F.powerset.sum (fun J => (Finset.univ : Finset (Fin n → Q)).sum (fun z =>
          if GoodOffset S z ∧ EqSys u v delta J z then (-1 : Int) ^ J.card else 0)) := by
      apply Finset.sum_congr rfl
      intro J _
      rw [includeCount_eq_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : GoodOffset S z ∧ EqSys u v delta J z <;> simp [h]
    _ = (Finset.univ : Finset (Fin n → Q)).sum (fun z => F.powerset.sum (fun J =>
          if GoodOffset S z ∧ EqSys u v delta J z then (-1 : Int) ^ J.card else 0)) :=
      Finset.sum_comm
    _ = (Finset.univ : Finset (Fin n → Q)).sum
          (fun z => if Valid S u v delta F z then (1 : Int) else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : GoodOffset S z
      · let collisions := F.filter (fun e => z (u e) - z (v e) = delta e)
        have hfilter :
            F.powerset.filter (fun J => GoodOffset S z ∧ EqSys u v delta J z) =
              collisions.powerset := by
          ext J
          simp only [Finset.mem_filter, Finset.mem_powerset, EqSys, hz, true_and]
          constructor
          · rintro ⟨hJF, hEq⟩ e he
            exact Finset.mem_filter.mpr ⟨hJF he, hEq e he⟩
          · intro hJ
            exact ⟨fun e he => (Finset.mem_filter.mp (hJ he)).1,
              fun e he => (Finset.mem_filter.mp (hJ he)).2⟩
        have hEmpty : collisions = ∅ ↔ ∀ e ∈ F, z (u e) - z (v e) ≠ delta e := by
          simp only [Finset.eq_empty_iff_forall_notMem, collisions, Finset.mem_filter, not_and]
        rw [← Finset.sum_filter, hfilter, Finset.sum_powerset_neg_one_pow_card]
        by_cases h : collisions = ∅
        · have hv : Valid S u v delta F z := ⟨hz, hEmpty.mp h⟩
          rw [if_pos h, if_pos hv]
        · have hv : ¬ Valid S u v delta F z := fun ha => h (hEmpty.mpr ha.2)
          rw [if_neg h, if_neg hv]
      · simp [Valid, hz]
    _ = (countPred (Valid S u v delta F) : Int) := (includeCount_eq_sum _).symm

private theorem kept_card_eq_aux {n m : Nat} (u v : Fin m → Fin n) (K : Finset (Fin m))
    (flip : Fin m → Bool) (shift : Fin m → Q) (tag : Fin n → Fin n) (h : Fin n → Bool)
    (ht : ∀ i j : Fin n, tag i = tag j ↔ Relation.EqvGen (Links u v K) i j)
    (hh : ∀ e ∈ K, Bool.xor (h (u e)) (h (v e)) = flip e)
    (S : Finset (Fin n)) :
    (countPred (Kept S tag h u v K flip shift) : Int) =
      (2 : Int) ^ ((S.image tag).card - 1) * (Inside S K u v).powerset.sum (fun F =>
        if ∃ z : Fin n → Q, ∀ e ∈ F, z (u e) - z (v e) = sign (h (v e)) * shift e then
          (-1 : Int) ^ F.card * 3 ^ (Comp S u v F - 1)
        else 0) := by
  classical
  let delta : Fin m → Q := fun e => sign (h (v e)) * shift e
  have hnormal := congrArg (fun c : Nat => (c : Int))
    (normalCard S tag h u v K flip shift ht hh)
  have h1 : (countPred (Kept S tag h u v K flip shift) : Int) =
      (2 : Int) ^ ((S.image tag).card - 1) *
        (countPred (Valid S u v delta (Inside S K u v)) : Int) := by
    simpa only [signCard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hnormal
  rw [h1, includeCard S u v delta (Inside S K u v)]
  apply congrArg (fun s : Int => (2 : Int) ^ ((S.image tag).card - 1) * s)
  apply Finset.sum_congr rfl
  intro J hJ
  have hsub : J ⊆ Inside S K u v := Finset.mem_powerset.mp hJ
  have hEndpoints : ∀ e ∈ J, u e ∈ S ∧ v e ∈ S := by
    intro e he
    have he_inside : e ∈ K.filter (fun f => u f ∈ S ∧ v f ∈ S) := hsub he
    exact (Finset.mem_filter.mp he_inside).2
  rw [eqCard S u v delta J hEndpoints]
  by_cases hC : ∃ z, EqSys u v delta J z
  · have hC' : ∃ z : Fin n → Q, ∀ e ∈ J, z (u e) - z (v e) = sign (h (v e)) * shift e := hC
    rw [if_pos hC, if_pos hC']
  · have hC' : ¬ ∃ z : Fin n → Q, ∀ e ∈ J, z (u e) - z (v e) = sign (h (v e)) * shift e := hC
    rw [if_neg hC, if_neg hC', mul_zero]

theorem kept_card_eq {n m : Nat} (u v : Fin m → Fin n) (K : Finset (Fin m))
    (flip : Fin m → Bool) (shift : Fin m → Q) (tag : Fin n → Fin n) (h : Fin n → Bool)
    (ht : ∀ i j : Fin n, tag i = tag j ↔ Relation.EqvGen (Links u v K) i j)
    (hh : ∀ e ∈ K, Bool.xor (h (u e)) (h (v e)) = flip e)
    (S : Finset (Fin n)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let consistent := fun (F : Finset (Fin m)) => ∃ z : Fin n → Q,
      ∀ e ∈ F, z (u e) - z (v e) = sign (h (v e)) * shift e
    let cnt : Int :=
      (2 : Int) ^ ((S.image tag).card - 1) * (Inside S K u v).powerset.sum (fun F =>
        if consistent F then (-1 : Int) ^ F.card * 3 ^ (Comp S u v F - 1) else 0)
    ((Finset.univ : Finset (Fin n → Bool × Q)).filter
      (Kept S tag h u v K flip shift)).card = cnt.toNat := by
  intro consistent cnt
  classical
  trans countPred (Kept S tag h u v K flip shift)
  · unfold countPred
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · have haux := kept_card_eq_aux u v K flip shift tag h ht hh S
    rw [← Int.toNat_natCast (countPred (Kept S tag h u v K flip shift)), haux]
    refine congrArg Int.toNat ?_
    dsimp [cnt, consistent]
    refine congrArg₂ (· * ·)
      (congrArg (fun k : Nat => (2 : Int) ^ (k - 1)) (by
        congr 1
        ext y
        simp only [Finset.mem_image])) ?_
    apply Finset.sum_congr rfl
    intro F _
    by_cases hF : ∃ z : Fin n → Q, ∀ e ∈ F, z (u e) - z (v e) = sign (h (v e)) * shift e
    · rw [if_pos hF, if_pos hF]
    · rw [if_neg hF, if_neg hF]

abbrev BitFn (N : Nat) := (Fin N → Bool) → Bool

def op (a b : Bool × Q) : Bool × Q :=
  (Bool.xor a.1 b.1, a.2 + sign a.1 * b.2)

def inv (a : Bool × Q) : Bool × Q :=
  (a.1, -(sign a.1 * a.2))

def one : Bool × Q := (false, 0)

def toPermFun (a : Bool × Q) (j : Q) : Q :=
  a.2 + sign a.1 * j

def toPerm (a : Bool × Q) : Equiv.Perm Q where
  toFun := toPermFun a
  invFun := toPermFun (inv a)
  left_inv j := by
    rcases a with ⟨b, r⟩
    cases b <;> simp [toPermFun, inv, sign] <;> ring
  right_inv j := by
    rcases a with ⟨b, r⟩
    cases b <;> simp [toPermFun, inv, sign] <;> ring

theorem op_one_left (a : Bool × Q) : op one a = a := by
  rcases a with ⟨a1, a2⟩
  simp [op, one, sign]

theorem op_one_right (a : Bool × Q) : op a one = a := by
  rcases a with ⟨a1, a2⟩
  cases a1 <;> simp [op, one, sign]

theorem op_assoc (a b c : Bool × Q) : op (op a b) c = op a (op b c) := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  rcases c with ⟨c1, c2⟩
  cases a1 <;> cases b1 <;> cases c1 <;> simp [op, sign, Bool.xor] <;> ring

theorem op_inv_left (a : Bool × Q) : op (inv a) a = one := by
  rcases a with ⟨a1, a2⟩
  cases a1 <;> simp [op, inv, one, sign]

theorem op_inv_right (a : Bool × Q) : op a (inv a) = one := by
  rcases a with ⟨a1, a2⟩
  cases a1 <;> simp [op, inv, one, sign]

theorem toPerm_op (a b : Bool × Q) : toPerm (op a b) = toPerm a * toPerm b := by
  ext j
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  cases a1 <;> cases b1 <;> simp [toPerm, toPermFun, op, sign] <;> ring

theorem toPerm_one : toPerm one = 1 := by
  ext j
  simp [toPerm, toPermFun, one, sign]

theorem toPerm_inv (a : Bool × Q) : toPerm (inv a) = (toPerm a)⁻¹ := by
  ext j
  rfl

theorem toPerm_inj : Function.Injective toPerm := by
  intro a b hab
  have h0 : toPerm a 0 = toPerm b 0 := congrArg (fun p => p 0) hab
  have h1 : toPerm a 1 = toPerm b 1 := congrArg (fun p => p 1) hab
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  simp only [toPerm, toPermFun, Equiv.coe_fn_mk, mul_zero, add_zero, mul_one] at h0 h1
  subst h0
  have hs : sign a1 = sign b1 := add_left_cancel h1
  cases a1 <;> cases b1
  · rfl
  · exact absurd hs (by decide)
  · exact absurd hs (by decide)
  · rfl

theorem exists_toPerm (c : Q → Q) (hc : Function.Injective c) :
    ∃ a : Bool × Q, ∀ j : Q, toPerm a j = c j := by
  have hcard : Fintype.card (Bool × Q) = Fintype.card (Equiv.Perm Q) := by
    rw [Fintype.card_prod, Fintype.card_bool, ZMod.card 3, Fintype.card_perm, ZMod.card 3]
    decide
  have hbij : Function.Bijective toPerm :=
    (Fintype.bijective_iff_injective_and_card toPerm).mpr ⟨toPerm_inj, hcard⟩
  let p : Equiv.Perm Q := Equiv.ofBijective c (Finite.injective_iff_bijective.mp hc)
  obtain ⟨a, ha⟩ := hbij.2 p
  refine ⟨a, fun j => ?_⟩
  rw [ha]
  rfl

def relPerm {n m : Nat} (f : Fin n → Bool × Q) (u v : Fin m → Fin n) (e : Fin m) :
    Equiv.Perm Q :=
  (toPerm (f (v e)))⁻¹ * toPerm (f (u e))

theorem relPerm_spec {n m : Nat} (f : Fin n → Bool × Q) (u v : Fin m → Fin n) (e : Fin m)
    (τ : Bool × Q) (j k : Q) :
    toPerm (op τ (f (u e))) j = toPerm (op τ (f (v e))) k ↔ k = relPerm f u v e j := by
  rw [toPerm_op, toPerm_op, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    (toPerm τ).apply_eq_iff_eq]
  simp only [relPerm, Equiv.Perm.mul_apply]
  change toPerm (f (u e)) j = toPerm (f (v e)) k ↔
    k = (toPerm (f (v e))).symm (toPerm (f (u e)) j)
  exact ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩

noncomputable def normRestrict {n : Nat} (O : Finset (Fin n)) (f : Fin n → Bool × Q) :
    Fin n → Bool × Q := by
  classical
  exact if hO : O.Nonempty then
    let r := O.min' hO
    fun v => if v ∈ O then op (inv (f r)) (f v) else (false, 0)
  else fun _ => (false, 0)

theorem normRestrict_eq_iff {n : Nat} (O : Finset (Fin n)) (f₁ f₂ : Fin n → Bool × Q) :
    normRestrict O f₁ = normRestrict O f₂ ↔ ∃ σ : Bool × Q, ∀ v ∈ O, op σ (f₁ v) = f₂ v := by
  classical
  by_cases hO : O.Nonempty
  · let r := O.min' hO
    have hr : r ∈ O := Finset.min'_mem O hO
    have hn : normRestrict O f₁ = fun v => if v ∈ O then op (inv (f₁ r)) (f₁ v) else (false, 0) :=
      dif_pos hO
    have hn2 : normRestrict O f₂ = fun v => if v ∈ O then op (inv (f₂ r)) (f₂ v) else (false, 0) :=
      dif_pos hO
    rw [hn, hn2]
    constructor
    · intro heq
      refine ⟨op (f₂ r) (inv (f₁ r)), fun v hv => ?_⟩
      have hv12 := congrFun heq v
      simp only [if_pos hv] at hv12
      calc
        op (op (f₂ r) (inv (f₁ r))) (f₁ v) = op (f₂ r) (op (inv (f₁ r)) (f₁ v)) := op_assoc _ _ _
        _ = op (f₂ r) (op (inv (f₂ r)) (f₂ v)) := by rw [hv12]
        _ = op (op (f₂ r) (inv (f₂ r))) (f₂ v) := (op_assoc _ _ _).symm
        _ = f₂ v := by rw [op_inv_right, op_one_left]
    · rintro ⟨σ, hσ⟩
      funext v
      by_cases hv : v ∈ O
      · simp only [if_pos hv]
        have hvr := hσ r hr
        have hvv := hσ v hv
        rw [← hvr, ← hvv]
        have hinv : inv (op σ (f₁ r)) = op (inv (f₁ r)) (inv σ) := by
          have hmul : op (op (inv (f₁ r)) (inv σ)) (op σ (f₁ r)) = one := by
            calc
              op (op (inv (f₁ r)) (inv σ)) (op σ (f₁ r))
                  = op (inv (f₁ r)) (op (op (inv σ) σ) (f₁ r)) := by simp only [op_assoc]
              _ = op (inv (f₁ r)) (f₁ r) := by rw [op_inv_left, op_one_left]
              _ = one := op_inv_left _
          calc
            inv (op σ (f₁ r)) = op one (inv (op σ (f₁ r))) := (op_one_left _).symm
            _ = op (op (op (inv (f₁ r)) (inv σ)) (op σ (f₁ r))) (inv (op σ (f₁ r))) := by rw [hmul]
            _ = op (inv (f₁ r)) (inv σ) := by rw [op_assoc, op_inv_right, op_one_right]
        rw [hinv]
        rw [op_assoc, ← op_assoc (inv σ) σ (f₁ v), op_inv_left, op_one_left]
      · simp only [if_neg hv]
  · have hEmpty : O = ∅ := Finset.not_nonempty_iff_eq_empty.mp hO
    subst hEmpty
    simp only [normRestrict, Finset.notMem_empty]
    exact ⟨fun _ => ⟨one, fun _ h => False.elim h⟩, fun _ => rfl⟩

theorem normRestrict_subset {n : Nat} {O S : Finset (Fin n)} (hOS : O ⊆ S)
    (f : Fin n → Bool × Q) :
    normRestrict O (normRestrict S f) = normRestrict O f := by
  classical
  apply (normRestrict_eq_iff O _ _).mpr
  by_cases hS : S.Nonempty
  · let rS := S.min' hS
    refine ⟨f rS, fun v hv => ?_⟩
    have hvS : v ∈ S := hOS hv
    have hn : normRestrict S f v = op (inv (f rS)) (f v) := by
      have hd : normRestrict S f = fun w => if w ∈ S then op (inv (f rS)) (f w) else (false, 0) :=
        dif_pos hS
      rw [hd]
      exact if_pos hvS
    rw [hn, ← op_assoc, op_inv_right, op_one_left]
  · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    have hOEmpty : O = ∅ := Finset.subset_empty.mp (hOS.trans (le_of_eq hEmpty))
    subst hOEmpty
    exact ⟨one, fun _ h => False.elim (Finset.notMem_empty _ h)⟩

private theorem edge_mismatch_xor (a1 b1 fl : Bool) (a2 b2 sh : Q)
    (h : ∀ j : Q, a2 + sign a1 * j ≠ b2 + sign b1 * (sh + sign fl * j)) :
    a1 = Bool.xor b1 fl := by
  by_contra hne
  have h3 : (3 : Q) = 0 := by decide
  have hs : sign a1 * sign a1 = 1 ∧ sign b1 * sign fl = -sign a1 := by
    cases a1 <;> cases b1 <;> cases fl <;> simp_all [sign, Bool.xor]
  let j : Q := sign a1 * (a2 - (b2 + sign b1 * sh))
  apply h j
  have hL : a2 + sign a1 * j = 2 * a2 - (b2 + sign b1 * sh) := by
    dsimp [j]
    linear_combination (a2 - (b2 + sign b1 * sh)) * hs.1
  have hR : b2 + sign b1 * (sh + sign fl * j) = 2 * (b2 + sign b1 * sh) - a2 := by
    dsimp [j]
    have hm : sign b1 * sign fl * (sign a1 * (a2 - (b2 + sign b1 * sh))) =
        -(sign a1 * sign a1) * (a2 - (b2 + sign b1 * sh)) := by
      rw [hs.2]; ring
    linear_combination hm - (a2 - (b2 + sign b1 * sh)) * hs.1
  rw [hL, hR]
  linear_combination (a2 - (b2 + sign b1 * sh)) * h3

private theorem xor_eq_of_eqv {n m : Nat} {u v : Fin m → Fin n} {K : Finset (Fin m)}
    {flip : Fin m → Bool} {shift : Fin m → Q} {h : Fin n → Bool}
    (hh : ∀ e ∈ K, Bool.xor (h (u e)) (h (v e)) = flip e)
    (g : Fin n → Bool × Q)
    (hK : ∀ e ∈ K, ∀ j : Q, toPerm (g (u e)) j ≠ toPerm (g (v e)) (shift e + sign (flip e) * j))
    {i j : Fin n} (hij : Relation.EqvGen (Links u v K) i j) :
    Bool.xor (g i).1 (h i) = Bool.xor (g j).1 (h j) := by
  induction hij with
  | rel a b hab =>
    obtain ⟨e, he, rfl, rfl⟩ := hab
    have hxor := edge_mismatch_xor (g (u e)).1 (g (v e)).1 (flip e)
      (g (u e)).2 (g (v e)).2 (shift e) (hK e he)
    rw [hxor, ← hh e he]
    cases (g (v e)).1 <;> cases (h (u e)) <;> cases (h (v e)) <;> rfl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem normRestrict_kept {n m : Nat} {u v : Fin m → Fin n} {K : Finset (Fin m)}
    {flip : Fin m → Bool} {shift : Fin m → Q} {tag : Fin n → Fin n} {h : Fin n → Bool}
    (ht : ∀ i j : Fin n, tag i = tag j ↔ Relation.EqvGen (Links u v K) i j)
    (hh : ∀ e ∈ K, Bool.xor (h (u e)) (h (v e)) = flip e)
    (g : Fin n → Bool × Q)
    (hK : ∀ e ∈ K, ∀ j : Q, toPerm (g (u e)) j ≠ toPerm (g (v e)) (shift e + sign (flip e) * j))
    (S : Finset (Fin n)) :
    Kept S tag h u v K flip shift (normRestrict S g) := by
  classical
  by_cases hS : S.Nonempty
  · let r := S.min' hS
    have hn : normRestrict S g = fun v => if v ∈ S then op (inv (g r)) (g v) else (false, 0) :=
      dif_pos hS
    rw [hn]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi; exact if_neg hi
    · intro i hi hmin
      have hir : i = r := le_antisymm (hmin r (Finset.min'_mem S hS)) (Finset.min'_le S i hi)
      subst hir
      dsimp only
      rw [if_pos hi, op_inv_left, one]
    · intro i hi j hj hij
      dsimp only
      rw [if_pos hi, if_pos hj]
      have hrel := (ht i j).mp hij
      have hxor := xor_eq_of_eqv hh g hK hrel
      simp only [op, inv]
      have hdecide : ∀ a b c d e : Bool,
          Bool.xor b d = Bool.xor c e →
          Bool.xor (Bool.xor a b) d = Bool.xor (Bool.xor a c) e := by decide
      exact hdecide (g r).1 (g i).1 (g j).1 (h i) (h j) hxor
    · intro e he j
      have hem := Finset.mem_filter.mp he
      dsimp only
      rw [if_pos hem.2.1, if_pos hem.2.2]
      intro hcol
      apply hK e hem.1 j
      have h1 : toPerm (op (inv (g r)) (g (u e))) j = toPerm (inv (g r)) (toPerm (g (u e)) j) := by
        rw [toPerm_op, Equiv.Perm.mul_apply]
      have h2 : toPerm (op (inv (g r)) (g (v e))) (shift e + sign (flip e) * j) =
          toPerm (inv (g r)) (toPerm (g (v e)) (shift e + sign (flip e) * j)) := by
        rw [toPerm_op, Equiv.Perm.mul_apply]
      change toPerm (op (inv (g r)) (g (u e))) j =
          toPerm (op (inv (g r)) (g (v e))) (shift e + sign (flip e) * j) at hcol
      rw [h1, h2] at hcol
      exact (toPerm (inv (g r))).injective hcol
  · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst hEmpty
    simp [normRestrict, Kept, Inside]

structure Ctx where
  n : Nat
  m : Nat
  u : Fin m → Fin n
  v : Fin m → Fin n
  K : Finset (Fin m)
  flip : Fin m → Bool
  shift : Fin m → Q
  tag : Fin n → Fin n
  h : Fin n → Bool
  ht : ∀ i j : Fin n, tag i = tag j ↔ Relation.EqvGen (Links u v K) i j
  hh : ∀ e ∈ K, Bool.xor (h (u e)) (h (v e)) = flip e
  t : Nat
  par : Fin t → Fin t
  bag : Fin t → Finset (Fin n)
  owner : Fin m → Fin t
  htpos : 0 < t
  hpar : ∀ i : Fin t, (i.val = 0 ∧ par i = i) ∨ par i < i
  hrip : ∀ v₀ : Fin n, ∃ j, v₀ ∈ bag j ∧ ∀ i, v₀ ∈ bag i → j ≤ i ∧ (i ≠ j → v₀ ∈ bag (par i))
  hown : ∀ e : Fin m, u e ∈ bag (owner e) ∧ v e ∈ bag (owner e)

def Ctx.proper (C : Ctx) (x : Fin (9 * C.m) → Bool) (skip : Option (Fin C.m))
    (c : Fin C.n → Q → Q) : Prop :=
  (∀ i : Fin C.n, Function.Injective (c i)) ∧
  (∀ e ∈ C.K, ∀ j : Q, c (C.u e) j ≠ c (C.v e) (C.shift e + sign (C.flip e) * j)) ∧
  ∀ (e : Fin C.m) (j k : Q), some e ≠ skip → c (C.u e) j = c (C.v e) k →
    (List.ofFn x).getD (9 * e.val + 3 * j.val + k.val) false = true

def Ctx.children (C : Ctx) (i : Fin C.t) : List (Fin C.t) :=
  (List.finRange C.t).filter (fun c => decide (c ≠ i ∧ C.par c = i))

def Ctx.owned (C : Ctx) (i : Fin C.t) : List (Fin C.m) :=
  (List.finRange C.m).filter (fun e => decide (C.owner e = i))

noncomputable def Ctx.states (C : Ctx) (i : Fin C.t) : List (Fin C.n → Bool × Q) := by
  classical
  exact (Finset.univ.filter (Kept (C.bag i) C.tag C.h C.u C.v C.K C.flip C.shift)).toList

def Ctx.overlap (C : Ctx) (c : Fin C.t) : Finset (Fin C.n) := by
  classical
  exact C.bag c ∩ C.bag (C.par c)

def Ctx.matchFn (C : Ctx) (e : Fin C.m) (p : Equiv.Perm Q) : BitFn (9 * C.m) :=
  fun x =>
    (List.ofFn x).getD (9 * e.val + 3 * (0 : Q).val + (p 0).val) false &&
    (List.ofFn x).getD (9 * e.val + 3 * (1 : Q).val + (p 1).val) false &&
    (List.ofFn x).getD (9 * e.val + 3 * (2 : Q).val + (p 2).val) false

theorem Ctx.matchFn_eq_true (C : Ctx) (e : Fin C.m) (p : Equiv.Perm Q)
    (x : Fin (9 * C.m) → Bool) :
    C.matchFn e p x = true ↔
      ∀ j : Q, (List.ofFn x).getD (9 * e.val + 3 * j.val + (p j).val) false = true := by
  simp only [Ctx.matchFn, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨⟨h 0, h 1⟩, h 2⟩

theorem Ctx.mem_children_iff (C : Ctx) (i c : Fin C.t) :
    c ∈ C.children i ↔ c ≠ i ∧ C.par c = i := by
  simp [Ctx.children, List.mem_filter, List.mem_finRange]

theorem Ctx.children_nodup (C : Ctx) (i : Fin C.t) : (C.children i).Nodup :=
  (List.nodup_finRange C.t).filter _

theorem Ctx.mem_owned_iff (C : Ctx) (i : Fin C.t) (e : Fin C.m) :
    e ∈ C.owned i ↔ C.owner e = i := by
  simp [Ctx.owned, List.mem_filter, List.mem_finRange]

theorem Ctx.owned_nodup (C : Ctx) (i : Fin C.t) : (C.owned i).Nodup :=
  (List.nodup_finRange C.m).filter _

theorem Ctx.mem_states_iff (C : Ctx) (i : Fin C.t) (s : Fin C.n → Bool × Q) :
    s ∈ C.states i ↔ Kept (C.bag i) C.tag C.h C.u C.v C.K C.flip C.shift s := by
  classical
  unfold Ctx.states
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]

theorem Ctx.child_gt (C : Ctx) {i c : Fin C.t} (hc : c ∈ C.children i) : i < c := by
  obtain ⟨hne, hpar⟩ := (C.mem_children_iff i c).mp hc
  rcases C.hpar c with ⟨_, hself⟩ | hlt
  · exact absurd hself (by rw [hpar]; exact hne.symm)
  · rw [← hpar]; exact hlt

theorem Ctx.par_lt (C : Ctx) {i : Fin C.t} (hi : i.val ≠ 0) : C.par i < i := by
  rcases C.hpar i with ⟨h0, _⟩ | hlt
  · exact absurd h0 hi
  · exact hlt

noncomputable def Ctx.upFnAux (C : Ctx) :
    (k : Nat) → (i : Fin C.t) → C.t - i.val ≤ k → (Fin C.n → Bool × Q) → BitFn (9 * C.m)
  | 0, i, hi, _ => fun _ => False.elim (by have := i.isLt; omega)
  | k + 1, i, hi, π =>
    letI : DecidableEq (Fin C.n → Bool × Q) := Classical.decEq _
    fun x =>
      (C.states i).any (fun s =>
        decide (normRestrict (C.overlap i) s = π) &&
        ((C.owned i).all (fun e => C.matchFn e (relPerm s C.u C.v e) x) &&
         (C.children i).attach.all (fun c =>
           C.upFnAux k c.1 (by
             have hgt := C.child_gt c.2
             have hlt := c.1.isLt
             have : i.val < c.1.val := hgt
             omega) (normRestrict (C.overlap c.1) s) x)))

theorem Ctx.upFnAux_indep (C : Ctx) (k1 k2 : Nat) (i : Fin C.t)
    (h1 : C.t - i.val ≤ k1) (h2 : C.t - i.val ≤ k2) (π : Fin C.n → Bool × Q) :
    C.upFnAux k1 i h1 π = C.upFnAux k2 i h2 π := by
  induction k1 generalizing k2 i π with
  | zero => exact False.elim (by have := i.isLt; omega)
  | succ k1 ih =>
    cases k2 with
    | zero => exact False.elim (by have := i.isLt; omega)
    | succ k2 =>
      funext x
      simp only [Ctx.upFnAux]
      congr 1
      funext s
      congr 2
      congr 1
      funext c
      exact congrFun (ih k2 c.1 _ _ (normRestrict (C.overlap c.1) s)) x

noncomputable def Ctx.upFn (C : Ctx) (i : Fin C.t) (π : Fin C.n → Bool × Q) : BitFn (9 * C.m) :=
  C.upFnAux C.t i (Nat.sub_le C.t i.val) π

noncomputable def Ctx.allUpFn (C : Ctx) (i : Fin C.t) (s : Fin C.n → Bool × Q) :
    BitFn (9 * C.m) :=
  fun x =>
    (C.owned i).all (fun e => C.matchFn e (relPerm s C.u C.v e) x) &&
    (C.children i).all (fun c => C.upFn c (normRestrict (C.overlap c) s) x)

private theorem list_all_attach {α : Type*} : ∀ (l : List α) (f : {a // a ∈ l} → Bool)
    (g : α → Bool), (∀ a : {a // a ∈ l}, f a = g a.1) →
    l.attach.all f = l.all g := by
  intro l
  induction l with
  | nil =>
    intro f g h
    rfl
  | cons a as ih =>
    intro f g h
    simp only [List.attach_cons, List.all_cons, List.all_map]
    exact congrArg₂ (· && ·) (h ⟨a, by simp⟩) (ih _ _ (fun x => h ⟨x.1, by simp [x.2]⟩))

theorem Ctx.upFn_eq (C : Ctx) (i : Fin C.t) (π : Fin C.n → Bool × Q) (x : Fin (9 * C.m) → Bool) :
    C.upFn i π x =
      letI : DecidableEq (Fin C.n → Bool × Q) := Classical.decEq _
      (C.states i).any (fun s =>
        decide (normRestrict (C.overlap i) s = π) && C.allUpFn i s x) := by
  have hk : C.t = (C.t - 1) + 1 := by have := C.htpos; omega
  unfold Ctx.upFn
  rw [C.upFnAux_indep C.t ((C.t - 1) + 1) i (Nat.sub_le C.t i.val) (by omega)]
  simp only [Ctx.upFnAux, Ctx.allUpFn]
  congr 1
  funext s
  congr 2
  refine list_all_attach (C.children i) _ _ (fun c => ?_)
  exact congrFun (C.upFnAux_indep (C.t - 1) C.t c.1 _ _ (normRestrict (C.overlap c.1) s)) x

noncomputable def Ctx.downFnAux (C : Ctx) :
    (k : Nat) → (c : Fin C.t) → c.val ≤ k → (Fin C.n → Bool × Q) → BitFn (9 * C.m)
  | 0, c, hc, _ => fun _ => true
  | k + 1, c, hc, π =>
    if hc0 : c.val = 0 then fun _ => true
    else
      let p := C.par c
      letI : DecidableEq (Fin C.n → Bool × Q) := Classical.decEq _
      fun x =>
        (C.states p).any (fun s =>
          decide (normRestrict (C.overlap c) s = π) &&
          ((if p.val = 0 then true
            else C.downFnAux k p (by
              have hlt : p < c := C.par_lt hc0
              have : p.val < c.val := hlt
              omega) (normRestrict (C.overlap p) s) x) &&
           ((C.owned p).all (fun e => C.matchFn e (relPerm s C.u C.v e) x) &&
            ((C.children p).filter (· ≠ c)).all
              (fun c' => C.upFn c' (normRestrict (C.overlap c') s) x))))

theorem Ctx.downFnAux_indep (C : Ctx) (k1 k2 : Nat) (c : Fin C.t)
    (h1 : c.val ≤ k1) (h2 : c.val ≤ k2) (π : Fin C.n → Bool × Q) :
    C.downFnAux k1 c h1 π = C.downFnAux k2 c h2 π := by
  induction k1 generalizing k2 c π with
  | zero =>
    have hc0 : c.val = 0 := by omega
    cases k2 with
    | zero => rfl
    | succ k2 => simp [Ctx.downFnAux, hc0]
  | succ k1 ih =>
    cases k2 with
    | zero =>
      have hc0 : c.val = 0 := by omega
      simp [Ctx.downFnAux, hc0]
    | succ k2 =>
      by_cases hc0 : c.val = 0
      · simp [Ctx.downFnAux, hc0]
      · funext x
        simp only [Ctx.downFnAux, dif_neg hc0]
        congr 1
        funext s
        refine congrArg₂ (· && ·) (by congr 1) (congrArg (· && _) ?_)
        by_cases hp0 : (C.par c).val = 0
        · simp [hp0]
        · simp only [hp0, ite_false]
          exact congrFun (ih k2 (C.par c) _ _ _) x

noncomputable def Ctx.downFn (C : Ctx) (c : Fin C.t) (π : Fin C.n → Bool × Q) :
    BitFn (9 * C.m) :=
  C.downFnAux C.t c (Nat.le_of_lt c.isLt) π

noncomputable def Ctx.omitChildFn (C : Ctx) (i : Fin C.t) (s : Fin C.n → Bool × Q)
    (c : Fin C.t) : BitFn (9 * C.m) :=
  fun x =>
    (if i.val = 0 then true else C.downFn i (normRestrict (C.overlap i) s) x) &&
    ((C.owned i).all (fun e => C.matchFn e (relPerm s C.u C.v e) x) &&
     ((C.children i).filter (· ≠ c)).all
       (fun c' => C.upFn c' (normRestrict (C.overlap c') s) x))

noncomputable def Ctx.omitEdgeFn (C : Ctx) (i : Fin C.t) (s : Fin C.n → Bool × Q)
    (e : Fin C.m) : BitFn (9 * C.m) :=
  fun x =>
    (if i.val = 0 then true else C.downFn i (normRestrict (C.overlap i) s) x) &&
    (((C.owned i).filter (· ≠ e)).all (fun e' => C.matchFn e' (relPerm s C.u C.v e') x) &&
     (C.children i).all (fun c' => C.upFn c' (normRestrict (C.overlap c') s) x))

noncomputable def Ctx.allFullFn (C : Ctx) (i : Fin C.t) (s : Fin C.n → Bool × Q) :
    BitFn (9 * C.m) :=
  fun x =>
    (if i.val = 0 then true else C.downFn i (normRestrict (C.overlap i) s) x) &&
    C.allUpFn i s x

theorem Ctx.downFn_eq (C : Ctx) {c : Fin C.t} (hc0 : c.val ≠ 0) (π : Fin C.n → Bool × Q)
    (x : Fin (9 * C.m) → Bool) :
    C.downFn c π x =
      letI : DecidableEq (Fin C.n → Bool × Q) := Classical.decEq _
      (C.states (C.par c)).any (fun s =>
        decide (normRestrict (C.overlap c) s = π) && C.omitChildFn (C.par c) s c x) := by
  have hk : C.t = (C.t - 1) + 1 := by have := C.htpos; omega
  unfold Ctx.downFn
  rw [C.downFnAux_indep C.t ((C.t - 1) + 1) c (Nat.le_of_lt c.isLt) (by omega)]
  simp only [Ctx.downFnAux, dif_neg hc0, Ctx.omitChildFn]
  congr 1
  funext s
  refine congrArg₂ (· && ·) (by congr 1) (congrArg (· && _) ?_)
  by_cases hp0 : (C.par c).val = 0
  · simp [hp0]
  · simp only [hp0, ite_false]
    exact congrFun (C.downFnAux_indep (C.t - 1) C.t (C.par c) _ _ _) x

noncomputable def Ctx.rootFn (C : Ctx) : BitFn (9 * C.m) :=
  let zeroFin : Fin C.t := ⟨0, C.htpos⟩
  fun x => (C.states zeroFin).any (fun s => C.allFullFn zeroFin s x)

noncomputable def Ctx.edgePermFn (C : Ctx) (e : Fin C.m) (p : Equiv.Perm Q) :
    BitFn (9 * C.m) :=
  fun x =>
    (C.states (C.owner e)).any (fun s =>
      decide (relPerm s C.u C.v e = p) && C.omitEdgeFn (C.owner e) s e x)

private def τAux (C : Ctx) (σ : Fin C.t → Bool × Q) :
    (k : Nat) → (i : Fin C.t) → i.val ≤ k → Bool × Q
  | 0, _, _ => one
  | k + 1, i, _ =>
    if hi0 : i.val = 0 then one
    else op (τAux C σ k (C.par i)
      (by have := C.par_lt hi0; have : (C.par i).val < i.val := this; omega)) (σ i)

private theorem τAux_indep (C : Ctx) (σ : Fin C.t → Bool × Q) (k1 k2 : Nat) (i : Fin C.t)
    (h1 : i.val ≤ k1) (h2 : i.val ≤ k2) : τAux C σ k1 i h1 = τAux C σ k2 i h2 := by
  induction k1 generalizing k2 i with
  | zero =>
    have hi0 : i.val = 0 := by omega
    cases k2 with
    | zero => rfl
    | succ k2 => simp [τAux, hi0]
  | succ k1 ih =>
    cases k2 with
    | zero =>
      have hi0 : i.val = 0 := by omega
      simp [τAux, hi0]
    | succ k2 =>
      by_cases hi0 : i.val = 0
      · simp [τAux, hi0]
      · simp only [τAux, dif_neg hi0]
        rw [ih k2 (C.par i) _ _]

theorem Ctx.glue_tree (C : Ctx) (x : Fin (9 * C.m) → Bool) (skip : Option (Fin C.m))
    (f : Fin C.t → (Fin C.n → Bool × Q))
    (hf_state : ∀ i : Fin C.t, f i ∈ C.states i)
    (hf_agree : ∀ c : Fin C.t, c.val ≠ 0 →
      normRestrict (C.overlap c) (f c) = normRestrict (C.overlap c) (f (C.par c)))
    (hf_edges : ∀ e : Fin C.m, some e ≠ skip →
      C.matchFn e (relPerm (f (C.owner e)) C.u C.v e) x = true) :
    ∃ c : Fin C.n → Q → Q, C.proper x skip c ∧
      ∀ (i : Fin C.t), ∃ τ : Bool × Q, ∀ v ∈ C.bag i,
        ∀ j : Q, c v j = toPerm (op τ (f i v)) j := by
  classical
  have hglue : ∀ c : Fin C.t, c.val ≠ 0 →
      ∃ σ : Bool × Q, ∀ v ∈ C.overlap c, op σ (f c v) = f (C.par c) v :=
    fun c hc => (normRestrict_eq_iff (C.overlap c) (f c) (f (C.par c))).mp (hf_agree c hc)
  let σ : Fin C.t → Bool × Q := fun c =>
    if hc : c.val = 0 then one else Classical.choose (hglue c hc)
  have hσ : ∀ c : Fin C.t, c.val ≠ 0 →
      ∀ v ∈ C.overlap c, op (σ c) (f c v) = f (C.par c) v := by
    intro c hc v hv
    dsimp [σ]
    rw [dif_neg hc]
    exact Classical.choose_spec (hglue c hc) v hv
  let τ : Fin C.t → Bool × Q := fun i => τAux C σ C.t i (Nat.le_of_lt i.isLt)
  have hτ_step : ∀ i : Fin C.t, i.val ≠ 0 → τ i = op (τ (C.par i)) (σ i) := by
    intro i hi0
    have hk : C.t = (C.t - 1) + 1 := by have := C.htpos; omega
    dsimp [τ]
    rw [τAux_indep C σ C.t ((C.t - 1) + 1) i (Nat.le_of_lt i.isLt) (by omega)]
    simp only [τAux, dif_neg hi0]
    rw [τAux_indep C σ (C.t - 1) C.t (C.par i) _ _]
  have hbag_agree : ∀ c : Fin C.t, c.val ≠ 0 →
      ∀ v ∈ C.overlap c, op (τ c) (f c v) = op (τ (C.par c)) (f (C.par c) v) := by
    intro c hc0 v hv
    rw [hτ_step c hc0, op_assoc, hσ c hc0 v hv]
  have htop : ∀ v₀ : Fin C.n,
      ∃ j : Fin C.t, v₀ ∈ C.bag j ∧ ∀ i : Fin C.t, v₀ ∈ C.bag i →
        op (τ i) (f i v₀) = op (τ j) (f j v₀) := by
    intro v₀
    obtain ⟨j, hjmem, hjprop⟩ := C.hrip v₀
    refine ⟨j, hjmem, ?_⟩
    intro i hi
    have hstrong : ∀ k : Nat, ∀ i' : Fin C.t, i'.val ≤ k → v₀ ∈ C.bag i' →
        op (τ i') (f i' v₀) = op (τ j) (f j v₀) := by
      intro k
      induction k with
      | zero =>
        intro i' hi' hmem'
        have hi0 : i'.val = 0 := by omega
        have hij : j ≤ i' := (hjprop i' hmem').1
        have hji : i' = j := Fin.ext (by have : j.val ≤ i'.val := hij; omega)
        subst hji
        rfl
      | succ k ih =>
        intro i' hi' hmem'
        by_cases hij : i' = j
        · subst hij; rfl
        · have hle : j ≤ i' := (hjprop i' hmem').1
          have hi0 : i'.val ≠ 0 := by
            intro h0
            apply hij
            apply Fin.ext
            have : j.val ≤ i'.val := hle
            omega
          have hpar_mem : v₀ ∈ C.bag (C.par i') := (hjprop i' hmem').2 hij
          have hpar_lt : (C.par i').val < i'.val := C.par_lt hi0
          have hov : v₀ ∈ C.overlap i' := Finset.mem_inter.mpr ⟨hmem', hpar_mem⟩
          rw [hbag_agree i' hi0 v₀ hov]
          exact ih (C.par i') (by omega) hpar_mem
    exact hstrong C.t i (Nat.le_of_lt i.isLt) hi
  let g : Fin C.n → Bool × Q := fun v₀ =>
    let j := Classical.choose (htop v₀)
    op (τ j) (f j v₀)
  have hg_bag : ∀ i : Fin C.t, ∀ v₀ ∈ C.bag i, op (τ i) (f i v₀) = g v₀ := by
    intro i v₀ hv₀
    exact (Classical.choose_spec (htop v₀)).2 i hv₀
  let c : Fin C.n → Q → Q := fun v₀ j => toPerm (g v₀) j
  refine ⟨c, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact (toPerm (g i)).injective
  · intro e he j
    let i := C.owner e
    have hu := (C.hown e).1
    have hv := (C.hown e).2
    have hkept := ((C.mem_states_iff i (f i)).mp (hf_state i)).2.2.2
    have he_in : e ∈ Inside (C.bag i) C.K C.u C.v :=
      Finset.mem_filter.mpr ⟨he, hu, hv⟩
    have hne := hkept e he_in j
    have hcu : c (C.u e) j = toPerm (τ i) (toPerm (f i (C.u e)) j) := by
      dsimp [c]; rw [← hg_bag i (C.u e) hu, toPerm_op, Equiv.Perm.mul_apply]
    have hcv : c (C.v e) (C.shift e + sign (C.flip e) * j) =
        toPerm (τ i) (toPerm (f i (C.v e)) (C.shift e + sign (C.flip e) * j)) := by
      dsimp [c]; rw [← hg_bag i (C.v e) hv, toPerm_op, Equiv.Perm.mul_apply]
    rw [hcu, hcv]
    intro hcol
    exact hne ((toPerm (τ i)).injective hcol)
  · intro e j k hne hceq
    let i := C.owner e
    have hu := (C.hown e).1
    have hv := (C.hown e).2
    have hcu : c (C.u e) j = toPerm (op (τ i) (f i (C.u e))) j := by
      dsimp [c]; rw [hg_bag i (C.u e) hu]
    have hcv : c (C.v e) k = toPerm (op (τ i) (f i (C.v e))) k := by
      dsimp [c]; rw [hg_bag i (C.v e) hv]
    rw [hcu, hcv, relPerm_spec] at hceq
    subst hceq
    exact (C.matchFn_eq_true e (relPerm (f i) C.u C.v e) x).mp (hf_edges e hne) j
  · intro i
    refine ⟨τ i, fun v hv j => ?_⟩
    dsimp [c]
    rw [hg_bag i v hv]

private noncomputable def chooseFromUp (C : Ctx) (x : Fin (9 * C.m) → Bool)
    (i : Fin C.t) (π : Fin C.n → Bool × Q) (hup : C.upFn i π x = true) :
    {s : Fin C.n → Bool × Q //
      s ∈ C.states i ∧ normRestrict (C.overlap i) s = π ∧ C.allUpFn i s x = true} := by
  classical
  have hex : ∃ s ∈ C.states i, normRestrict (C.overlap i) s = π ∧ C.allUpFn i s x = true := by
    rw [C.upFn_eq] at hup
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hup
    obtain ⟨s, hs, hnorm, hall⟩ := hup
    exact ⟨s, hs, hnorm, hall⟩
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

private noncomputable def chooseFromDown (C : Ctx) (x : Fin (9 * C.m) → Bool)
    {c : Fin C.t} (hc0 : c.val ≠ 0) (π : Fin C.n → Bool × Q) (hdown : C.downFn c π x = true) :
    {s : Fin C.n → Bool × Q //
      s ∈ C.states (C.par c) ∧ normRestrict (C.overlap c) s = π ∧
      C.omitChildFn (C.par c) s c x = true} := by
  classical
  have hex : ∃ s ∈ C.states (C.par c),
      normRestrict (C.overlap c) s = π ∧ C.omitChildFn (C.par c) s c x = true := by
    rw [C.downFn_eq hc0] at hdown
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdown
    obtain ⟨s, hs, hnorm, homit⟩ := hdown
    exact ⟨s, hs, hnorm, homit⟩
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

theorem Ctx.complete_tree (C : Ctx) (x : Fin (9 * C.m) → Bool) (skip : Option (Fin C.m))
    (c : Fin C.n → Q → Q) (hc : C.proper x skip c) :
    ∃ g : Fin C.n → Bool × Q,
      (∀ v j, toPerm (g v) j = c v j) ∧
      (∀ i : Fin C.t, normRestrict (C.bag i) g ∈ C.states i) ∧
      (∀ (i : Fin C.t) (e : Fin C.m), e ∈ C.owned i → some e ≠ skip →
        C.matchFn e (relPerm (normRestrict (C.bag i) g) C.u C.v e) x = true) ∧
      (∀ i : Fin C.t, skip = none →
        C.upFn i (normRestrict (C.overlap i) (normRestrict (C.bag i) g)) x = true) := by
  classical
  have hg_ex : ∀ v : Fin C.n, ∃ a : Bool × Q, ∀ j : Q, toPerm a j = c v j :=
    fun v => exists_toPerm (c v) (hc.1 v)
  let g : Fin C.n → Bool × Q := fun v => Classical.choose (hg_ex v)
  have hg : ∀ v j, toPerm (g v) j = c v j := fun v j => Classical.choose_spec (hg_ex v) j
  have hK : ∀ e ∈ C.K, ∀ j : Q,
      toPerm (g (C.u e)) j ≠ toPerm (g (C.v e)) (C.shift e + sign (C.flip e) * j) := by
    intro e he j
    rw [hg, hg]
    exact hc.2.1 e he j
  let f : Fin C.t → (Fin C.n → Bool × Q) := fun i => normRestrict (C.bag i) g
  have hf_state : ∀ i : Fin C.t, f i ∈ C.states i := by
    intro i
    exact (C.mem_states_iff i (f i)).mpr (normRestrict_kept C.ht C.hh g hK (C.bag i))
  have hf_match : ∀ (i : Fin C.t) (e : Fin C.m), e ∈ C.owned i → some e ≠ skip →
      C.matchFn e (relPerm (f i) C.u C.v e) x = true := by
    intro i e he hne
    have how : C.owner e = i := (C.mem_owned_iff i e).mp he
    subst how
    have hu := (C.hown e).1
    have hv := (C.hown e).2
    rw [C.matchFn_eq_true]
    intro j
    apply hc.2.2 e j (relPerm (f (C.owner e)) C.u C.v e j) hne
    have hnorm : ∃ σ : Bool × Q, ∀ v ∈ C.bag (C.owner e), op σ (f (C.owner e) v) = g v :=
      (normRestrict_eq_iff (C.bag (C.owner e)) (f (C.owner e)) g).mp
        (normRestrict_subset Finset.Subset.rfl g)
    obtain ⟨σ, hσ⟩ := hnorm
    rw [← hg (C.u e) j, ← hg (C.v e) _, ← hσ (C.u e) hu, ← hσ (C.v e) hv, relPerm_spec]
  refine ⟨g, hg, hf_state, hf_match, ?_⟩
  intro i hskip
  have hup_all : ∀ k : Nat, ∀ j : Fin C.t, C.t - j.val ≤ k →
      C.upFn j (normRestrict (C.overlap j) (f j)) x = true := by
    intro k
    induction k with
    | zero =>
      intro j hj
      exact False.elim (by have := j.isLt; omega)
    | succ k ih =>
      intro j hj
      rw [C.upFn_eq]
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨f j, hf_state j, rfl, ?_⟩
      simp only [Ctx.allUpFn, Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun e he => hf_match j e he (by simp [hskip]), fun ch hch => ?_⟩
      have hgt : j < ch := C.child_gt hch
      have hlt : ch.val < C.t := ch.isLt
      have hsub1 : C.overlap ch ⊆ C.bag ch := Finset.inter_subset_left
      have hsub2 : C.overlap ch ⊆ C.bag j := by
        have hpc : C.par ch = j := ((C.mem_children_iff j ch).mp hch).2
        rw [Ctx.overlap, hpc]
        exact Finset.inter_subset_right
      have hnorm : normRestrict (C.overlap ch) (f j) = normRestrict (C.overlap ch) (f ch) := by
        dsimp [f]
        rw [normRestrict_subset hsub2, normRestrict_subset hsub1]
      rw [hnorm]
      exact ih ch (by have : j.val < ch.val := hgt; omega)
  exact hup_all C.t i (Nat.sub_le C.t i.val)

private noncomputable def assignRootAux (C : Ctx) (x : Fin (9 * C.m) → Bool)
    (f0 : Fin C.n → Bool × Q) (hf0 : f0 ∈ C.states ⟨0, C.htpos⟩ ∧ C.allUpFn ⟨0, C.htpos⟩ f0 x = true) :
    (k : Nat) → (i : Fin C.t) → i.val ≤ k →
      {s : Fin C.n → Bool × Q // s ∈ C.states i ∧ C.allUpFn i s x = true}
  | 0, i, hi =>
    have hi0 : i = ⟨0, C.htpos⟩ := Fin.ext (Nat.le_zero.mp hi)
    ⟨f0, hi0 ▸ hf0.1, hi0 ▸ hf0.2⟩
  | k + 1, i, hi =>
    if hi0 : i.val = 0 then
      have hiz : i = ⟨0, C.htpos⟩ := Fin.ext hi0
      ⟨f0, hiz ▸ hf0.1, hiz ▸ hf0.2⟩
    else
      let p := C.par i
      have hp_lt : p.val < i.val := C.par_lt hi0
      let sp := assignRootAux C x f0 hf0 k p (by omega)
      have hi_child : i ∈ C.children p :=
        (C.mem_children_iff p i).mpr
          ⟨fun h => absurd (congrArg Fin.val h).symm (Nat.ne_of_lt hp_lt), rfl⟩
      have hup : C.upFn i (normRestrict (C.overlap i) sp.1) x = true := by
        have hall := sp.2.2
        simp only [Ctx.allUpFn, Bool.and_eq_true, List.all_eq_true] at hall
        exact hall.2 i hi_child
      let res := chooseFromUp C x i (normRestrict (C.overlap i) sp.1) hup
      ⟨res.1, res.2.1, res.2.2.2⟩

private theorem chooseFromUp_congr (C : Ctx) (x : Fin (9 * C.m) → Bool) (i : Fin C.t)
    {a b : Fin C.n → Bool × Q} (hab : a = b)
    (ha : C.upFn i a x = true) (hb : C.upFn i b x = true) :
    (chooseFromUp C x i a ha).1 = (chooseFromUp C x i b hb).1 := by
  subst hab
  rfl

private theorem assignRootAux_indep (C : Ctx) (x : Fin (9 * C.m) → Bool)
    (f0 : Fin C.n → Bool × Q) (hf0 : f0 ∈ C.states ⟨0, C.htpos⟩ ∧ C.allUpFn ⟨0, C.htpos⟩ f0 x = true)
    (k1 k2 : Nat) (i : Fin C.t) (h1 : i.val ≤ k1) (h2 : i.val ≤ k2) :
    (assignRootAux C x f0 hf0 k1 i h1).1 = (assignRootAux C x f0 hf0 k2 i h2).1 := by
  induction k1 generalizing k2 i with
  | zero =>
    have hi0 : i.val = 0 := Nat.le_zero.mp h1
    cases k2 with
    | zero => rfl
    | succ k2 => simp [assignRootAux, hi0]
  | succ k1 ih =>
    cases k2 with
    | zero =>
      have hi0 : i.val = 0 := Nat.le_zero.mp h2
      simp [assignRootAux, hi0]
    | succ k2 =>
      by_cases hi0 : i.val = 0
      · simp [assignRootAux, hi0]
      · simp only [assignRootAux, dif_neg hi0]
        have hp_lt : (C.par i).val < i.val := C.par_lt hi0
        have hpeq := ih k2 (C.par i) (by omega) (by omega)
        exact chooseFromUp_congr C x i (congrArg (normRestrict (C.overlap i)) hpeq) _ _

private theorem assignRootAux_agree (C : Ctx) (x : Fin (9 * C.m) → Bool)
    (f0 : Fin C.n → Bool × Q) (hf0 : f0 ∈ C.states ⟨0, C.htpos⟩ ∧ C.allUpFn ⟨0, C.htpos⟩ f0 x = true)
    (k : Nat) (c : Fin C.t) (hc : c.val ≤ k + 1) (hc0 : c.val ≠ 0) :
    normRestrict (C.overlap c) (assignRootAux C x f0 hf0 (k + 1) c hc).1 =
      normRestrict (C.overlap c) (assignRootAux C x f0 hf0 k (C.par c)
        (by have := C.par_lt hc0; have : (C.par c).val < c.val := this; omega)).1 := by
  simp only [assignRootAux, dif_neg hc0]
  exact (chooseFromUp C x c _ _).2.2.1

theorem Ctx.rootFn_iff (C : Ctx) (x : Fin (9 * C.m) → Bool) :
    C.rootFn x = true ↔ ∃ c : Fin C.n → Q → Q, C.proper x none c := by
  classical
  let zeroFin : Fin C.t := ⟨0, C.htpos⟩
  constructor
  · intro hroot
    simp only [Ctx.rootFn, List.any_eq_true, Ctx.allFullFn, Bool.and_eq_true] at hroot
    obtain ⟨f0, hf0_mem, _, hf0_up⟩ := hroot
    let f : Fin C.t → (Fin C.n → Bool × Q) := fun i =>
      (assignRootAux C x f0 ⟨hf0_mem, hf0_up⟩ C.t i (Nat.le_of_lt i.isLt)).1
    have hf_state : ∀ i, f i ∈ C.states i := fun i =>
      (assignRootAux C x f0 ⟨hf0_mem, hf0_up⟩ C.t i _).2.1
    have hf_up : ∀ i, C.allUpFn i (f i) x = true := fun i =>
      (assignRootAux C x f0 ⟨hf0_mem, hf0_up⟩ C.t i _).2.2
    have hf_agree : ∀ c : Fin C.t, c.val ≠ 0 →
        normRestrict (C.overlap c) (f c) = normRestrict (C.overlap c) (f (C.par c)) := by
      intro c hc0
      have hk : C.t = (C.t - 1) + 1 := by have := C.htpos; omega
      have h1 : f c = (assignRootAux C x f0 ⟨hf0_mem, hf0_up⟩ ((C.t - 1) + 1) c (by omega)).1 :=
        assignRootAux_indep C x f0 ⟨hf0_mem, hf0_up⟩ C.t ((C.t - 1) + 1) c _ _
      have h2 : f (C.par c) = (assignRootAux C x f0 ⟨hf0_mem, hf0_up⟩ (C.t - 1) (C.par c)
          (by have := C.par_lt hc0; have : (C.par c).val < c.val := this; omega)).1 :=
        assignRootAux_indep C x f0 ⟨hf0_mem, hf0_up⟩ C.t (C.t - 1) (C.par c) _ _
      rw [h1, h2]
      exact assignRootAux_agree C x f0 ⟨hf0_mem, hf0_up⟩ (C.t - 1) c (by omega) hc0
    have hf_edges : ∀ e : Fin C.m, some e ≠ none →
        C.matchFn e (relPerm (f (C.owner e)) C.u C.v e) x = true := by
      intro e _
      have hall := hf_up (C.owner e)
      simp only [Ctx.allUpFn, Bool.and_eq_true, List.all_eq_true] at hall
      exact hall.1 e ((C.mem_owned_iff (C.owner e) e).mpr rfl)
    obtain ⟨c, hc, _⟩ := C.glue_tree x none f hf_state hf_agree hf_edges
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    obtain ⟨g, _, hf_state, hf_match, hup⟩ := C.complete_tree x none c hc
    simp only [Ctx.rootFn, List.any_eq_true, Ctx.allFullFn, Bool.and_eq_true]
    refine ⟨normRestrict (C.bag zeroFin) g, hf_state zeroFin, by simp, ?_⟩
    simp only [Ctx.allUpFn, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun e he => hf_match zeroFin e he (by simp), fun ch hch => ?_⟩
    have hsub1 : C.overlap ch ⊆ C.bag ch := Finset.inter_subset_left
    have hsub2 : C.overlap ch ⊆ C.bag zeroFin := by
      have hpc : C.par ch = zeroFin := ((C.mem_children_iff zeroFin ch).mp hch).2
      rw [Ctx.overlap, hpc]
      exact Finset.inter_subset_right
    have hnorm : normRestrict (C.overlap ch) (normRestrict (C.bag zeroFin) g) =
        normRestrict (C.overlap ch) (normRestrict (C.bag ch) g) := by
      rw [normRestrict_subset hsub2, normRestrict_subset hsub1]
    rw [hnorm]
    exact hup ch rfl

private noncomputable def ancMapAux (C : Ctx) (x : Fin (9 * C.m) → Bool) :
    (k : Nat) → (cur : Fin C.t) → cur.val ≤ k →
    (s : Fin C.n → Bool × Q) →
    (cur.val ≠ 0 → C.downFn cur (normRestrict (C.overlap cur) s) x = true) →
    Fin C.t → Option (Fin C.n → Bool × Q)
  | 0, cur, _, s, _ => fun j => if j = cur then some s else none
  | k + 1, cur, _, s, hdown =>
    if hc0 : cur.val = 0 then fun j => if j = cur then some s else none
    else
      let res := chooseFromDown C x hc0 (normRestrict (C.overlap cur) s) (hdown hc0)
      let rest := ancMapAux C x k (C.par cur)
        (by have := C.par_lt hc0; have : (C.par cur).val < cur.val := this; omega)
        res.1 (fun hp0 => by
          have hom := res.2.2.2
          simp only [Ctx.omitChildFn, Bool.and_eq_true] at hom
          simpa [hp0] using hom.1)
      fun j => if j = cur then some s else rest j

private theorem ancMapAux_gt (C : Ctx) (x : Fin (9 * C.m) → Bool)
    (k : Nat) (cur : Fin C.t) (hcur : cur.val ≤ k)
    (s : Fin C.n → Bool × Q)
    (hdown : cur.val ≠ 0 → C.downFn cur (normRestrict (C.overlap cur) s) x = true)
    (j : Fin C.t) (hj : cur.val < j.val) :
    ancMapAux C x k cur hcur s hdown j = none := by
  induction k generalizing cur s with
  | zero =>
    have hne : j ≠ cur := fun h => by subst h; omega
    simp [ancMapAux, hne]
  | succ k ih =>
    by_cases hc0 : cur.val = 0
    · have hne : j ≠ cur := fun h => by subst h; omega
      simp [ancMapAux, hc0, hne]
    · have hne : j ≠ cur := fun h => by subst h; omega
      simp only [ancMapAux, dif_neg hc0, if_neg hne]
      have hplt : (C.par cur).val < cur.val := C.par_lt hc0
      exact ih (C.par cur) _ _ _ (by omega)

private theorem ancMapAux_self (C : Ctx) (x : Fin (9 * C.m) → Bool)
    (k : Nat) (cur : Fin C.t) (hcur : cur.val ≤ k)
    (s : Fin C.n → Bool × Q)
    (hdown : cur.val ≠ 0 → C.downFn cur (normRestrict (C.overlap cur) s) x = true) :
    ancMapAux C x k cur hcur s hdown cur = some s := by
  cases k with
  | zero => simp [ancMapAux]
  | succ k =>
    by_cases hc0 : cur.val = 0 <;> simp [ancMapAux, hc0]

private theorem ancMapAux_zero (C : Ctx) (x : Fin (9 * C.m) → Bool)
    (k : Nat) (cur : Fin C.t) (hcur : cur.val ≤ k)
    (s : Fin C.n → Bool × Q)
    (hdown : cur.val ≠ 0 → C.downFn cur (normRestrict (C.overlap cur) s) x = true) :
    ∃ sz, ancMapAux C x k cur hcur s hdown ⟨0, C.htpos⟩ = some sz := by
  induction k generalizing cur s with
  | zero =>
    have h0 : cur = ⟨0, C.htpos⟩ := Fin.ext (Nat.le_zero.mp hcur)
    subst h0
    exact ⟨s, ancMapAux_self C x 0 ⟨0, C.htpos⟩ hcur s hdown⟩
  | succ k ih =>
    by_cases hc0 : cur.val = 0
    · have h0 : cur = ⟨0, C.htpos⟩ := Fin.ext hc0
      subst h0
      exact ⟨s, ancMapAux_self C x (k + 1) ⟨0, C.htpos⟩ hcur s hdown⟩
    · have hne : (⟨0, C.htpos⟩ : Fin C.t) ≠ cur := fun h => hc0 (congrArg Fin.val h).symm
      simp only [ancMapAux, dif_neg hc0, if_neg hne]
      exact ih (C.par cur) _ _ _

private theorem ancMapAux_spec (C : Ctx) (x : Fin (9 * C.m) → Bool)
    (e₀ : Fin C.m) (k : Nat) (cur : Fin C.t) (hcur : cur.val ≤ k)
    (s : Fin C.n → Bool × Q)
    (hs_state : s ∈ C.states cur)
    (hdown : cur.val ≠ 0 → C.downFn cur (normRestrict (C.overlap cur) s) x = true)
    (hcur_edges : ∀ e ∈ C.owned cur, (cur = C.owner e₀ → e ≠ e₀) →
      C.matchFn e (relPerm s C.u C.v e) x = true)
    (skipChild : Option (Fin C.t))
    (hcur_ch : ∀ c ∈ C.children cur, some c ≠ skipChild →
      C.upFn c (normRestrict (C.overlap c) s) x = true)
    (hcur_le : cur ≤ C.owner e₀) :
    ∀ j sj, ancMapAux C x k cur hcur s hdown j = some sj →
      sj ∈ C.states j ∧
      (∀ e ∈ C.owned j, (j = C.owner e₀ → e ≠ e₀) →
        C.matchFn e (relPerm sj C.u C.v e) x = true) ∧
      (∀ c ∈ C.children j, some c ≠ skipChild →
        ancMapAux C x k cur hcur s hdown c = none →
        C.upFn c (normRestrict (C.overlap c) sj) x = true) ∧
      (∀ hj0 : j.val ≠ 0, ∃ sp,
        ancMapAux C x k cur hcur s hdown (C.par j) = some sp ∧
        normRestrict (C.overlap j) sj = normRestrict (C.overlap j) sp) := by
  induction k generalizing cur s skipChild with
  | zero =>
    intro j sj hj
    simp only [ancMapAux] at hj
    by_cases hjc : j = cur
    · subst hjc
      simp only [ite_true, Option.some.injEq] at hj
      subst hj
      refine ⟨hs_state, hcur_edges, fun c hc hne _ => hcur_ch c hc hne, ?_⟩
      intro hj0
      exact False.elim (hj0 (Nat.le_zero.mp hcur))
    · simp only [if_neg hjc] at hj
      cases hj
  | succ k ih =>
    intro j sj hj
    by_cases hc0 : cur.val = 0
    · simp only [ancMapAux, dif_pos hc0] at hj
      by_cases hjc : j = cur
      · subst hjc
        simp only [ite_true, Option.some.injEq] at hj
        subst hj
        refine ⟨hs_state, hcur_edges, fun c hc hne _ => hcur_ch c hc hne, ?_⟩
        intro hj0
        exact False.elim (hj0 hc0)
      · simp only [if_neg hjc] at hj
        cases hj
    · simp only [ancMapAux, dif_neg hc0] at hj
      let res := chooseFromDown C x hc0 (normRestrict (C.overlap cur) s) (hdown hc0)
      have hres_state : res.1 ∈ C.states (C.par cur) := res.2.1
      have hres_norm : normRestrict (C.overlap cur) res.1 = normRestrict (C.overlap cur) s :=
        res.2.2.1
      have hres_om : C.omitChildFn (C.par cur) res.1 cur x = true := res.2.2.2
      simp only [Ctx.omitChildFn, Bool.and_eq_true, List.all_eq_true, List.mem_filter,
        decide_eq_true_eq] at hres_om
      have hp_lt : (C.par cur).val < cur.val := C.par_lt hc0
      have hp_le : C.par cur ≤ C.owner e₀ := by
        have : cur.val ≤ (C.owner e₀).val := hcur_le
        exact Fin.le_def.mpr (by omega)
      have hrest := ih (C.par cur) (by omega) res.1 hres_state
        (fun hp0 => by simpa [hp0] using hres_om.1)
        (fun e he _ => hres_om.2.1 e he)
        (some cur)
        (fun c hc hne => hres_om.2.2 c ⟨hc, fun h => hne (congrArg some h)⟩)
        hp_le
      by_cases hjc : j = cur
      · rw [hjc] at hj ⊢
        rw [if_pos rfl] at hj
        cases hj
        refine ⟨hs_state, hcur_edges, fun c hc hne _ => hcur_ch c hc hne, ?_⟩
        intro _
        have hpar_ne : C.par cur ≠ cur :=
          fun h => absurd (congrArg Fin.val h) (Nat.ne_of_lt hp_lt)
        refine ⟨res.1, ?_, hres_norm.symm⟩
        simp only [ancMapAux, dif_neg hc0, if_neg hpar_ne]
        exact ancMapAux_self C x k (C.par cur) _ res.1 _
      · rw [if_neg hjc] at hj
        obtain ⟨hjs, hje, hjch, hjpar⟩ := hrest j sj hj
        refine ⟨hjs, hje, ?_, ?_⟩
        · intro c hc _ hnone
          have hc_ne : c ≠ cur := fun h => by
            subst h
            simp only [ancMapAux, dif_neg hc0, ite_true] at hnone
            cases hnone
          simp only [ancMapAux, dif_neg hc0, if_neg hc_ne] at hnone
          exact hjch c hc (fun h => hc_ne (Option.some.inj h)) hnone
        · intro hj0
          obtain ⟨sp, hsp_rest, hsp_norm⟩ := hjpar hj0
          have hj_lt : j.val ≤ (C.par cur).val := by
            by_contra hgt
            have hp_down : (C.par cur).val ≠ 0 →
                C.downFn (C.par cur) (normRestrict (C.overlap (C.par cur)) res.1) x = true :=
              fun hp0 => by simpa [hp0] using hres_om.1
            have hnone := ancMapAux_gt C x k (C.par cur) (by omega) res.1 hp_down j (by omega)
            rw [hnone] at hj
            cases hj
          have hparj_ne : C.par j ≠ cur := by
            intro heq
            have : (C.par j).val < j.val := C.par_lt hj0
            rw [heq] at this
            omega
          refine ⟨sp, ?_, hsp_norm⟩
          simp only [ancMapAux, dif_neg hc0, if_neg hparj_ne]
          exact hsp_rest

private noncomputable def fillEdgeAux (C : Ctx) (x : Fin (9 * C.m) → Bool)
    (anc : Fin C.t → Option (Fin C.n → Bool × Q))
    (hanc0 : ∃ sz, anc ⟨0, C.htpos⟩ = some sz)
    (hanc_state : ∀ j sj, anc j = some sj → sj ∈ C.states j)
    (hanc_ch : ∀ j sj, anc j = some sj → ∀ c ∈ C.children j, anc c = none →
      C.upFn c (normRestrict (C.overlap c) sj) x = true) :
    (k : Nat) → (i : Fin C.t) → i.val ≤ k →
      {s : Fin C.n → Bool × Q // s ∈ C.states i ∧
        (∀ si, anc i = some si → s = si) ∧
        (anc i = none → C.allUpFn i s x = true)}
  | 0, i, hi =>
    have hi0 : i = ⟨0, C.htpos⟩ := Fin.ext (Nat.le_zero.mp hi)
    let sz := Classical.choose (hi0 ▸ hanc0)
    have hsz : anc i = some sz := Classical.choose_spec (hi0 ▸ hanc0)
    ⟨sz, hanc_state i sz hsz,
      fun si hsi => Option.some.inj (hsz.symm.trans hsi),
      fun hnone => absurd (hsz.symm.trans hnone) (by simp)⟩
  | k + 1, i, hi =>
    if hopt : anc i = none then
      have hi0 : i.val ≠ 0 := by
        intro h0
        have hiz : i = ⟨0, C.htpos⟩ := Fin.ext h0
        obtain ⟨sz, hsz⟩ := hanc0
        rw [hiz, hsz] at hopt
        cases hopt
      have hp_lt : (C.par i).val < i.val := C.par_lt hi0
      let sp := fillEdgeAux C x anc hanc0 hanc_state hanc_ch k (C.par i) (by omega)
      have hi_child : i ∈ C.children (C.par i) :=
        (C.mem_children_iff (C.par i) i).mpr
          ⟨fun h => absurd (congrArg Fin.val h).symm (Nat.ne_of_lt hp_lt), rfl⟩
      have hup : C.upFn i (normRestrict (C.overlap i) sp.1) x = true := by
        rcases Option.eq_none_or_eq_some (anc (C.par i)) with hparopt | ⟨spi, hparopt⟩
        · have hall := sp.2.2.2 hparopt
          simp only [Ctx.allUpFn, Bool.and_eq_true, List.all_eq_true] at hall
          exact hall.2 i hi_child
        · have heq : sp.1 = spi := sp.2.2.1 spi hparopt
          rw [heq]
          exact hanc_ch (C.par i) spi hparopt i hi_child hopt
      let res := chooseFromUp C x i (normRestrict (C.overlap i) sp.1) hup
      ⟨res.1, res.2.1,
        fun _ h => absurd (hopt.symm.trans h) (by simp),
        fun _ => res.2.2.2⟩
    else
      have hex : ∃ si, anc i = some si := by
        cases hx : anc i with
        | none => exact absurd hx hopt
        | some a => exact ⟨a, rfl⟩
      let si := Classical.choose hex
      have hsi : anc i = some si := Classical.choose_spec hex
      ⟨si, hanc_state i si hsi,
        fun _ h => Option.some.inj (hsi.symm.trans h),
        fun hnone => absurd hnone hopt⟩

private theorem fillEdgeAux_zero (C : Ctx) (x : Fin (9 * C.m) → Bool)
    (anc : Fin C.t → Option (Fin C.n → Bool × Q))
    (hanc0 : ∃ sz, anc ⟨0, C.htpos⟩ = some sz)
    (hanc_state : ∀ j sj, anc j = some sj → sj ∈ C.states j)
    (hanc_ch : ∀ j sj, anc j = some sj → ∀ c ∈ C.children j, anc c = none →
      C.upFn c (normRestrict (C.overlap c) sj) x = true)
    (i : Fin C.t) (h1 : i.val ≤ 0) :
    anc i = some (fillEdgeAux C x anc hanc0 hanc_state hanc_ch 0 i h1).1 := by
  have h0 := hanc0
  obtain ⟨sz, hsz⟩ := h0
  have hi0 : i = ⟨0, C.htpos⟩ := Fin.ext (Nat.le_zero.mp h1)
  have hsz' : anc i = some sz := hi0 ▸ hsz
  rw [(fillEdgeAux C x anc hanc0 hanc_state hanc_ch 0 i h1).2.2.1 sz hsz']
  exact hsz'

private theorem fillEdgeAux_none (C : Ctx) (x : Fin (9 * C.m) → Bool)
    (anc : Fin C.t → Option (Fin C.n → Bool × Q))
    (hanc0 : ∃ sz, anc ⟨0, C.htpos⟩ = some sz)
    (hanc_state : ∀ j sj, anc j = some sj → sj ∈ C.states j)
    (hanc_ch : ∀ j sj, anc j = some sj → ∀ c ∈ C.children j, anc c = none →
      C.upFn c (normRestrict (C.overlap c) sj) x = true)
    (k : Nat) (i : Fin C.t) (hi : i.val ≤ k + 1) (hopt : anc i = none) :
    ∃ (hp : (C.par i).val ≤ k)
      (hup : C.upFn i (normRestrict (C.overlap i)
        (fillEdgeAux C x anc hanc0 hanc_state hanc_ch k (C.par i) hp).1) x = true),
      (fillEdgeAux C x anc hanc0 hanc_state hanc_ch (k + 1) i hi).1 =
        (chooseFromUp C x i (normRestrict (C.overlap i)
          (fillEdgeAux C x anc hanc0 hanc_state hanc_ch k (C.par i) hp).1) hup).1 := by
  have hi0 : i.val ≠ 0 := by
    intro h0
    have hiz : i = ⟨0, C.htpos⟩ := Fin.ext h0
    obtain ⟨sz, hsz⟩ := hanc0
    rw [hiz, hsz] at hopt
    cases hopt
  have hp_lt : (C.par i).val < i.val := C.par_lt hi0
  have hp : (C.par i).val ≤ k := by have : (C.par i).val < i.val := hp_lt; omega
  have hi_child : i ∈ C.children (C.par i) :=
    (C.mem_children_iff (C.par i) i).mpr
      ⟨fun h => absurd (congrArg Fin.val h).symm (Nat.ne_of_lt hp_lt), rfl⟩
  have hup : C.upFn i (normRestrict (C.overlap i)
      (fillEdgeAux C x anc hanc0 hanc_state hanc_ch k (C.par i) hp).1) x = true := by
    rcases Option.eq_none_or_eq_some (anc (C.par i)) with hparopt | ⟨spi, hparopt⟩
    · have hall := (fillEdgeAux C x anc hanc0 hanc_state hanc_ch k (C.par i) hp).2.2.2 hparopt
      simp only [Ctx.allUpFn, Bool.and_eq_true, List.all_eq_true] at hall
      exact hall.2 i hi_child
    · have heq := (fillEdgeAux C x anc hanc0 hanc_state hanc_ch k (C.par i) hp).2.2.1 spi hparopt
      rw [heq]
      exact hanc_ch (C.par i) spi hparopt i hi_child hopt
  refine ⟨hp, hup, ?_⟩
  simp only [fillEdgeAux, dif_pos hopt]

private theorem fillEdgeAux_indep (C : Ctx) (x : Fin (9 * C.m) → Bool)
    (anc : Fin C.t → Option (Fin C.n → Bool × Q))
    (hanc0 : ∃ sz, anc ⟨0, C.htpos⟩ = some sz)
    (hanc_state : ∀ j sj, anc j = some sj → sj ∈ C.states j)
    (hanc_ch : ∀ j sj, anc j = some sj → ∀ c ∈ C.children j, anc c = none →
      C.upFn c (normRestrict (C.overlap c) sj) x = true)
    (k1 k2 : Nat) (i : Fin C.t) (h1 : i.val ≤ k1) (h2 : i.val ≤ k2) :
    (fillEdgeAux C x anc hanc0 hanc_state hanc_ch k1 i h1).1 =
      (fillEdgeAux C x anc hanc0 hanc_state hanc_ch k2 i h2).1 := by
  induction k1 generalizing k2 i with
  | zero =>
    have hi0 : i = ⟨0, C.htpos⟩ := Fin.ext (Nat.le_zero.mp h1)
    cases k2 with
    | zero => rfl
    | succ k2 =>
      rcases Option.eq_none_or_eq_some (anc i) with hopt | ⟨si, hopt⟩
      · obtain ⟨sz, hsz⟩ := hanc0
        rw [hi0, hsz] at hopt
        cases hopt
      · have h1' : anc i = some (fillEdgeAux C x anc hanc0 hanc_state hanc_ch 0 i h1).1 :=
          fillEdgeAux_zero C x anc hanc0 hanc_state hanc_ch i h1
        rw [(fillEdgeAux C x anc hanc0 hanc_state hanc_ch (k2 + 1) i h2).2.2.1 si hopt]
        exact Option.some.inj (h1'.symm.trans hopt)
  | succ k1 ih =>
    cases k2 with
    | zero =>
      have hi0 : i = ⟨0, C.htpos⟩ := Fin.ext (Nat.le_zero.mp h2)
      rcases Option.eq_none_or_eq_some (anc i) with hopt | ⟨si, hopt⟩
      · obtain ⟨sz, hsz⟩ := hanc0
        rw [hi0, hsz] at hopt
        cases hopt
      · have h2' : anc i = some (fillEdgeAux C x anc hanc0 hanc_state hanc_ch 0 i h2).1 :=
          fillEdgeAux_zero C x anc hanc0 hanc_state hanc_ch i h2
        rw [(fillEdgeAux C x anc hanc0 hanc_state hanc_ch (k1 + 1) i h1).2.2.1 si hopt]
        exact Option.some.inj (hopt.symm.trans h2')
    | succ k2 =>
      rcases Option.eq_none_or_eq_some (anc i) with hopt | ⟨si, hopt⟩
      · obtain ⟨hp1, hup1, hf1⟩ := fillEdgeAux_none C x anc hanc0 hanc_state hanc_ch k1 i h1 hopt
        obtain ⟨hp2, hup2, hf2⟩ := fillEdgeAux_none C x anc hanc0 hanc_state hanc_ch k2 i h2 hopt
        rw [hf1, hf2]
        have hpeq := ih k2 (C.par i) hp1 hp2
        exact chooseFromUp_congr C x i (congrArg (normRestrict (C.overlap i)) hpeq) hup1 hup2
      · rw [(fillEdgeAux C x anc hanc0 hanc_state hanc_ch (k1 + 1) i h1).2.2.1 si hopt,
          (fillEdgeAux C x anc hanc0 hanc_state hanc_ch (k2 + 1) i h2).2.2.1 si hopt]

private def Anc (C : Ctx) (a b : Fin C.t) : Prop :=
  ∃ d : Nat, (C.par^[d]) b = a

private theorem anc_refl (C : Ctx) (b : Fin C.t) : Anc C b b := ⟨0, rfl⟩

private theorem anc_step (C : Ctx) {a b : Fin C.t} (h : Anc C a (C.par b)) : Anc C a b := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d + 1, ?_⟩
  rw [Function.iterate_succ_apply, hd]

private theorem anc_par (C : Ctx) {a b : Fin C.t} (h : Anc C a b) : Anc C (C.par a) b := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d + 1, ?_⟩
  rw [Function.iterate_succ_apply', hd]

private theorem iterate_par_le (C : Ctx) (d : Nat) (b : Fin C.t) : (C.par^[d]) b ≤ b := by
  induction d generalizing b with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    have hstep : C.par b ≤ b := by
      rcases C.hpar b with ⟨_, hself⟩ | hlt
      · rw [hself]
      · exact le_of_lt hlt
    exact le_trans (ih (C.par b)) hstep

private theorem anc_le (C : Ctx) {a b : Fin C.t} (h : Anc C a b) : a ≤ b := by
  obtain ⟨d, rfl⟩ := h
  exact iterate_par_le C d b

private theorem anc_children_unique (C : Ctx) {p c₁ c₂ b : Fin C.t}
    (hc₁ : c₁ ∈ C.children p) (hc₂ : c₂ ∈ C.children p)
    (ha₁ : Anc C c₁ b) (ha₂ : Anc C c₂ b) : c₁ = c₂ := by
  obtain ⟨d₁, hd₁⟩ := ha₁
  obtain ⟨d₂, hd₂⟩ := ha₂
  have hlt1 : p < c₁ := C.child_gt hc₁
  have hlt2 : p < c₂ := C.child_gt hc₂
  have hp1 : C.par c₁ = p := ((C.mem_children_iff p c₁).mp hc₁).2
  have hp2 : C.par c₂ = p := ((C.mem_children_iff p c₂).mp hc₂).2
  rcases Nat.lt_trichotomy d₁ d₂ with h12 | rfl | h21
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h12
    have hiter : (C.par^[k + 1]) c₁ = c₂ := by
      rw [← hd₁, ← Function.iterate_add_apply, show k + 1 + d₁ = d₂ by omega, hd₂]
    rw [Function.iterate_succ_apply, hp1] at hiter
    have hle : c₂ ≤ p := hiter ▸ iterate_par_le C k p
    exact False.elim (lt_irrefl p (lt_of_lt_of_le hlt2 hle))
  · exact hd₁.symm.trans hd₂
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h21
    have hiter : (C.par^[k + 1]) c₂ = c₁ := by
      rw [← hd₂, ← Function.iterate_add_apply, show k + 1 + d₂ = d₁ by omega, hd₁]
    rw [Function.iterate_succ_apply, hp2] at hiter
    have hle : c₁ ≤ p := hiter ▸ iterate_par_le C k p
    exact False.elim (lt_irrefl p (lt_of_lt_of_le hlt1 hle))

theorem Ctx.edgePermFn_iff (C : Ctx) (e₀ : Fin C.m) (p₀ : Equiv.Perm Q)
    (x : Fin (9 * C.m) → Bool) :
    C.edgePermFn e₀ p₀ x = true ↔
      ∃ c : Fin C.n → Q → Q, C.proper x (some e₀) c ∧
        ∀ j : Q, c (C.u e₀) j = c (C.v e₀) (p₀ j) := by
  classical
  let i₀ := C.owner e₀
  constructor
  · intro hedge
    simp only [Ctx.edgePermFn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hedge
    obtain ⟨s₀, hs₀_mem, hs₀_perm, hs₀_om⟩ := hedge
    simp only [Ctx.omitEdgeFn, Bool.and_eq_true, List.all_eq_true, List.mem_filter,
      decide_eq_true_eq] at hs₀_om
    have hdown₀ : i₀.val ≠ 0 → C.downFn i₀ (normRestrict (C.overlap i₀) s₀) x = true :=
      fun h0 => by
        have h := hs₀_om.1
        rw [if_neg h0] at h
        exact h
    let anc := ancMapAux C x C.t i₀ (Nat.le_of_lt i₀.isLt) s₀ hdown₀
    have hanc_spec := ancMapAux_spec C x e₀ C.t i₀ (Nat.le_of_lt i₀.isLt) s₀ hs₀_mem
      hdown₀
      (fun e he hne => hs₀_om.2.1 e ⟨he, hne rfl⟩)
      none
      (fun c hc _ => hs₀_om.2.2 c hc)
      le_rfl
    have hanc0 : ∃ sz, anc ⟨0, C.htpos⟩ = some sz :=
      ancMapAux_zero C x C.t i₀ (Nat.le_of_lt i₀.isLt) s₀ hdown₀
    have hanc_state : ∀ j sj, anc j = some sj → sj ∈ C.states j :=
      fun j sj hj => (hanc_spec j sj hj).1
    have hanc_ch : ∀ j sj, anc j = some sj → ∀ c ∈ C.children j, anc c = none →
        C.upFn c (normRestrict (C.overlap c) sj) x = true :=
      fun j sj hj c hc hnone => (hanc_spec j sj hj).2.2.1 c hc (by simp) hnone
    let f : Fin C.t → (Fin C.n → Bool × Q) := fun i =>
      (fillEdgeAux C x anc hanc0 hanc_state hanc_ch C.t i (Nat.le_of_lt i.isLt)).1
    have hf_state : ∀ i, f i ∈ C.states i := fun i =>
      (fillEdgeAux C x anc hanc0 hanc_state hanc_ch C.t i _).2.1
    have hf_i₀ : f i₀ = s₀ :=
      (fillEdgeAux C x anc hanc0 hanc_state hanc_ch C.t i₀ _).2.2.1 s₀
        (ancMapAux_self C x C.t i₀ (Nat.le_of_lt i₀.isLt) s₀ _)
    have hf_agree : ∀ c : Fin C.t, c.val ≠ 0 →
        normRestrict (C.overlap c) (f c) = normRestrict (C.overlap c) (f (C.par c)) := by
      intro c hc0
      cases hopt : anc c with
      | some sc =>
        have hfc : f c = sc := (fillEdgeAux C x anc hanc0 hanc_state hanc_ch C.t c _).2.2.1 sc hopt
        obtain ⟨sp, hsp, hnorm⟩ := (hanc_spec c sc hopt).2.2.2 hc0
        have hfpar : f (C.par c) = sp :=
          (fillEdgeAux C x anc hanc0 hanc_state hanc_ch C.t (C.par c) _).2.2.1 sp hsp
        rw [hfc, hfpar]
        exact hnorm
      | none =>
        have hk : C.t = (C.t - 1) + 1 := by have := C.htpos; omega
        have h1 : f c = (fillEdgeAux C x anc hanc0 hanc_state hanc_ch ((C.t - 1) + 1) c
            (by omega)).1 :=
          fillEdgeAux_indep C x anc hanc0 hanc_state hanc_ch C.t ((C.t - 1) + 1) c _ _
        obtain ⟨hp, hup, hf⟩ := fillEdgeAux_none C x anc hanc0 hanc_state hanc_ch (C.t - 1) c
          (by omega) hopt
        have h2 : f (C.par c) =
            (fillEdgeAux C x anc hanc0 hanc_state hanc_ch (C.t - 1) (C.par c) hp).1 :=
          fillEdgeAux_indep C x anc hanc0 hanc_state hanc_ch C.t (C.t - 1) (C.par c) _ hp
        rw [h1, h2, hf]
        exact (chooseFromUp C x c _ hup).2.2.1
    have hf_edges : ∀ e : Fin C.m, some e ≠ some e₀ →
        C.matchFn e (relPerm (f (C.owner e)) C.u C.v e) x = true := by
      intro e hne
      have he_ne : e ≠ e₀ := fun h => hne (congrArg some h)
      have he_own : e ∈ C.owned (C.owner e) := (C.mem_owned_iff (C.owner e) e).mpr rfl
      cases hopt : anc (C.owner e) with
      | some sj =>
        have hfj : f (C.owner e) = sj :=
          (fillEdgeAux C x anc hanc0 hanc_state hanc_ch C.t (C.owner e) _).2.2.1 sj hopt
        rw [hfj]
        exact (hanc_spec (C.owner e) sj hopt).2.1 e he_own (fun _ => he_ne)
      | none =>
        have hall := (fillEdgeAux C x anc hanc0 hanc_state hanc_ch C.t (C.owner e)
          (Nat.le_of_lt (C.owner e).isLt)).2.2.2 hopt
        simp only [Ctx.allUpFn, Bool.and_eq_true, List.all_eq_true] at hall
        exact hall.1 e he_own
    obtain ⟨c, hc_proper, hc_bag⟩ := C.glue_tree x (some e₀) f hf_state hf_agree hf_edges
    refine ⟨c, hc_proper, fun j => ?_⟩
    obtain ⟨τ, hτ⟩ := hc_bag i₀
    have hu := (C.hown e₀).1
    have hv := (C.hown e₀).2
    rw [hτ (C.u e₀) hu j, hτ (C.v e₀) hv (p₀ j), hf_i₀, relPerm_spec, hs₀_perm]
  · rintro ⟨c, hc, hp⟩
    obtain ⟨g, hg, hf_state, hf_match, _⟩ := C.complete_tree x (some e₀) c hc
    let f : Fin C.t → (Fin C.n → Bool × Q) := fun i => normRestrict (C.bag i) g
    have hsub_bag : ∀ i ch : Fin C.t, ch ∈ C.children i →
        normRestrict (C.overlap ch) (f i) = normRestrict (C.overlap ch) (f ch) := by
      intro i ch hch
      have hpc : C.par ch = i := ((C.mem_children_iff i ch).mp hch).2
      dsimp [f]
      unfold Ctx.overlap
      rw [hpc, normRestrict_subset Finset.inter_subset_right,
        normRestrict_subset Finset.inter_subset_left]
    have hup_nonanc : ∀ (k : Nat) (j : Fin C.t), C.t - j.val ≤ k → ¬ Anc C j i₀ →
        C.upFn j (normRestrict (C.overlap j) (f j)) x = true := by
      intro k
      induction k with
      | zero =>
        intro j hj _
        exact False.elim (by have := j.isLt; omega)
      | succ k ih =>
        intro j hj hnanc
        rw [C.upFn_eq]
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨f j, hf_state j, rfl, ?_⟩
        simp only [Ctx.allUpFn, Bool.and_eq_true, List.all_eq_true]
        refine ⟨fun e he => hf_match j e he ?_, fun ch hch => ?_⟩
        · intro hsome
          have heeq : e = e₀ := Option.some.inj hsome
          have he0 : e₀ ∈ C.owned j := heeq ▸ he
          have how : i₀ = j := (C.mem_owned_iff j e₀).mp he0
          rw [← how] at hnanc
          exact hnanc (anc_refl C _)
        · have hgt : j < ch := C.child_gt hch
          have hlt : ch.val < C.t := ch.isLt
          have hch_nanc : ¬ Anc C ch i₀ := by
            intro hanc
            have hpc : C.par ch = j := ((C.mem_children_iff j ch).mp hch).2
            have hstep := anc_par C hanc
            rw [hpc] at hstep
            exact hnanc hstep
          rw [hsub_bag j ch hch]
          exact ih ch (by have : j.val < ch.val := hgt; omega) hch_nanc
    have hdown_anc : ∀ (k : Nat) (j : Fin C.t), j.val ≤ k → Anc C j i₀ →
        j.val ≠ 0 → C.downFn j (normRestrict (C.overlap j) (f j)) x = true := by
      intro k
      induction k with
      | zero =>
        intro j hj _ hj0
        exact False.elim (hj0 (Nat.le_zero.mp hj))
      | succ k ih =>
        intro j hj hanc hj0
        have hp_lt : (C.par j).val < j.val := C.par_lt hj0
        have hp_anc : Anc C (C.par j) i₀ := anc_par C hanc
        have hj_child : j ∈ C.children (C.par j) :=
          (C.mem_children_iff (C.par j) j).mpr
            ⟨fun h => absurd (congrArg Fin.val h).symm (Nat.ne_of_lt hp_lt), rfl⟩
        rw [C.downFn_eq hj0]
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨f (C.par j), hf_state (C.par j), hsub_bag (C.par j) j hj_child, ?_⟩
        simp only [Ctx.omitChildFn, Bool.and_eq_true, List.all_eq_true, List.mem_filter,
          decide_eq_true_eq]
        refine ⟨?_, fun e he => hf_match (C.par j) e he ?_, fun c' ⟨hc', hne⟩ => ?_⟩
        · by_cases hp0 : (C.par j).val = 0
          · simp [hp0]
          · simp only [hp0, ite_false]
            exact ih (C.par j) (by omega) hp_anc hp0
        · intro hsome
          have heeq : e = e₀ := Option.some.inj hsome
          have he0 : e₀ ∈ C.owned (C.par j) := heeq ▸ he
          have how : i₀ = C.par j := (C.mem_owned_iff (C.par j) e₀).mp he0
          have hle : j ≤ i₀ := anc_le C hanc
          rw [how] at hle
          exact False.elim (lt_irrefl (C.par j) (lt_of_lt_of_le (C.par_lt hj0) hle))
        · have hc'_nanc : ¬ Anc C c' i₀ := fun hc'_anc =>
            hne (anc_children_unique C hc' hj_child hc'_anc hanc)
          rw [hsub_bag (C.par j) c' hc']
          exact hup_nonanc C.t c' (Nat.sub_le C.t c'.val) hc'_nanc
    simp only [Ctx.edgePermFn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨f i₀, hf_state i₀, ?_, ?_⟩
    · have hu := (C.hown e₀).1
      have hv := (C.hown e₀).2
      have hnorm : ∃ σ : Bool × Q, ∀ v ∈ C.bag i₀, op σ (f i₀ v) = g v :=
        (normRestrict_eq_iff (C.bag i₀) (f i₀) g).mp (normRestrict_subset Finset.Subset.rfl g)
      obtain ⟨σ, hσ⟩ := hnorm
      ext j
      have heq : toPerm (op σ (f i₀ (C.u e₀))) j = toPerm (op σ (f i₀ (C.v e₀))) (p₀ j) := by
        rw [hσ (C.u e₀) hu, hσ (C.v e₀) hv, hg (C.u e₀) j, hg (C.v e₀) (p₀ j), hp j]
      rw [relPerm_spec] at heq
      exact heq.symm
    · simp only [Ctx.omitEdgeFn, Bool.and_eq_true, List.all_eq_true, List.mem_filter,
        decide_eq_true_eq]
      refine ⟨?_, fun e ⟨he, hne⟩ => hf_match i₀ e he (fun hsome => hne (Option.some.inj hsome)),
        fun ch hch => ?_⟩
      · by_cases hi0 : (C.owner e₀).val = 0
        · simp [hi0]
        · rw [if_neg hi0]
          exact hdown_anc C.t i₀ (Nat.le_of_lt i₀.isLt) (anc_refl C i₀) hi0
      · have hgt : i₀ < ch := C.child_gt hch
        have hch_nanc : ¬ Anc C ch i₀ := fun h =>
          lt_irrefl i₀ (lt_of_lt_of_le hgt (anc_le C h))
        rw [hsub_bag i₀ ch hch]
        exact hup_nonanc C.t ch (Nat.sub_le C.t ch.val) hch_nanc

structure Bank (N : Nat) where
  gates : List PEqualNP.CircuitLowerBounds.Gate
  mono : PEqualNP.MetaComplexity.Monotone2 ⟨gates, 0⟩
  back : ∀ (j : Nat) (h : j < gates.length), ∀ w ∈ (gates.get ⟨j, h⟩).inputs, w < N + j

def Bank.val {N : Nat} (B : Bank N) (i : Nat) (x : Fin N → Bool) : Bool :=
  ((⟨B.gates, 0⟩ : PEqualNP.CircuitLowerBounds.Circuit).wires (List.ofFn x)).getD i false

def Bank.Wire {N : Nat} (B : Bank N) (f : BitFn N) : Prop :=
  ∃ i : Nat, i < N + B.gates.length ∧ ∀ x : Fin N → Bool, B.val i x = f x

def Bank.Ext {N : Nat} (B D : Bank N) : Prop :=
  B.gates.length ≤ D.gates.length ∧ ∀ f, B.Wire f → D.Wire f

def Bank.Grow {N : Nat} (B : Bank N) (cost : Nat) (p : Bank N → Prop) : Prop :=
  ∃ D : Bank N, B.Ext D ∧ D.gates.length ≤ B.gates.length + cost ∧ p D

theorem Bank.Ext.refl {N : Nat} (B : Bank N) : B.Ext B := ⟨le_rfl, fun _ h => h⟩

theorem Bank.Ext.trans {N : Nat} {A B C : Bank N} (h1 : A.Ext B) (h2 : B.Ext C) :
    A.Ext C :=
  ⟨le_trans h1.1 h2.1, fun _ h => h2.2 _ (h1.2 _ h)⟩

theorem Bank.Wire.extend {N : Nat} {B D : Bank N} {f : BitFn N} (h : B.Wire f)
    (ext : B.Ext D) : D.Wire f :=
  ext.2 f h

theorem Bank.Grow.pure {N : Nat} (B : Bank N) {p : Bank N → Prop} (hp : p B) :
    B.Grow 0 p :=
  ⟨B, Bank.Ext.refl B, le_rfl, hp⟩

theorem Bank.Grow.weaken {N : Nat} {B : Bank N} {a b : Nat} {p q : Bank N → Prop}
    (h : B.Grow a p) (hab : a ≤ b) (hpq : ∀ D, p D → q D) : B.Grow b q := by
  obtain ⟨D, hExt, hSize, hp⟩ := h
  exact ⟨D, hExt, le_trans hSize (Nat.add_le_add_left hab _), hpq D hp⟩

theorem Bank.Grow.bind {N : Nat} {B : Bank N} {a b : Nat} {p q : Bank N → Prop}
    (h : B.Grow a p) (k : ∀ D : Bank N, B.Ext D → p D → D.Grow b q) :
    B.Grow (a + b) q := by
  obtain ⟨D, hBD, hDsize, hp⟩ := h
  obtain ⟨E, hDE, hEsize, hq⟩ := k D hBD hp
  exact ⟨E, Bank.Ext.trans hBD hDE, by omega, hq⟩

private theorem wireLen (gs : List PEqualNP.CircuitLowerBounds.Gate) (x : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length =
      x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def Bank.empty (N : Nat) : Bank N :=
  ⟨[], by simp [PEqualNP.MetaComplexity.Monotone2], by intro j h; simp at h⟩

theorem Bank.input {N : Nat} (i : Fin N) : (Bank.empty N).Wire (fun x => x i) := by
  refine ⟨i.val, by simp [Bank.empty, i.isLt], fun x => ?_⟩
  simp [Bank.val, Bank.empty, PEqualNP.CircuitLowerBounds.Circuit.wires,
    List.getD_eq_getElem?_getD, i.isLt]

theorem Bank.input_ofFn {N : Nat} {idx : Nat} (hidx : idx < N) (B : Bank N)
    (hext : (Bank.empty N).Ext B) :
    B.Wire (fun x => (List.ofFn x).getD idx false) := by
  have hi := (Bank.input ⟨idx, hidx⟩).extend hext
  obtain ⟨w, hw, hval⟩ := hi
  refine ⟨w, hw, fun x => ?_⟩
  rw [hval x]
  simp [List.getD_eq_getElem?_getD, hidx]

theorem Bank.gate {N : Nat} (B : Bank N) (g : PEqualNP.CircuitLowerBounds.Gate)
    (opOk : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (lenOk : g.inputs.length ≤ 2)
    (back : ∀ w ∈ g.inputs, w < N + B.gates.length) :
    B.Grow 1 (fun D => D.Wire (fun x => g.op.eval (g.inputs.map fun i => B.val i x))) := by
  have mono : PEqualNP.MetaComplexity.Monotone2 ⟨B.gates ++ [g], 0⟩ := by
    intro g' hg'
    rcases List.mem_append.mp hg' with hB | hG
    · exact B.mono g' hB
    · simp only [List.mem_singleton] at hG
      subst hG
      exact ⟨opOk, lenOk⟩
  let D : Bank N :=
    { gates := B.gates ++ [g]
      mono := mono
      back := by
        intro j hj w hw
        by_cases hB : j < B.gates.length
        · have heq : ((B.gates ++ [g]).get ⟨j, hj⟩) = B.gates.get ⟨j, hB⟩ := by
            simp [List.get_eq_getElem, List.getElem_append_left hB]
          rw [heq] at hw
          exact B.back j hB w hw
        · have hj_eq : j = B.gates.length := by simp at hj; omega
          subst hj_eq
          have heq : ((B.gates ++ [g]).get ⟨B.gates.length, hj⟩) = g := by
            simp [List.get_eq_getElem]
          rw [heq] at hw
          exact back w hw }
  have hv (x : Fin N → Bool) :
      ((⟨D.gates, 0⟩ : PEqualNP.CircuitLowerBounds.Circuit).wires (List.ofFn x)) =
        ((⟨B.gates, 0⟩ : PEqualNP.CircuitLowerBounds.Circuit).wires (List.ofFn x)) ++
        [g.op.eval (g.inputs.map fun i => B.val i x)] := by
    simp [D, Bank.val, PEqualNP.CircuitLowerBounds.Circuit.wires, List.foldl_append]
  have hl (x : Fin N → Bool) :
      ((⟨B.gates, 0⟩ : PEqualNP.CircuitLowerBounds.Circuit).wires (List.ofFn x)).length =
        N + B.gates.length := by
    rw [PEqualNP.CircuitLowerBounds.Circuit.wires, wireLen, List.length_ofFn]
  have hExt : B.Ext D := by
    refine ⟨by simp [D], fun f hf => ?_⟩
    obtain ⟨i, hi, he⟩ := hf
    refine ⟨i, by simp [D]; omega, fun x => ?_⟩
    dsimp [Bank.val]
    rw [hv x, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hl x]; exact hi),
      ← List.getD_eq_getElem?_getD]
    exact he x
  refine ⟨D, hExt, by simp [D], N + B.gates.length, by simp [D], fun x => ?_⟩
  dsimp [Bank.val]
  rw [hv x, List.getD_eq_getElem?_getD, ← hl x, List.getElem?_concat_length]
  rfl

theorem Bank.const {N : Nat} (B : Bank N) (b : Bool) :
    B.Grow 1 (fun D => D.Wire (fun _ => b)) := by
  cases b with
  | false =>
    simpa [PEqualNP.CircuitLowerBounds.GateOp.eval] using
      B.gate ⟨.or, []⟩ (by simp) (by simp) (by simp)
  | true =>
    simpa [PEqualNP.CircuitLowerBounds.GateOp.eval] using
      B.gate ⟨.and, []⟩ (by simp) (by simp) (by simp)

theorem Bank.andWire {N : Nat} {B : Bank N} {f g : BitFn N}
    (hf : B.Wire f) (hg : B.Wire g) :
    B.Grow 1 (fun D => D.Wire (fun x => f x && g x)) := by
  obtain ⟨i, hi, hfi⟩ := hf
  obtain ⟨j, hj, hgj⟩ := hg
  simpa [PEqualNP.CircuitLowerBounds.GateOp.eval, hfi, hgj] using
    B.gate ⟨.and, [i, j]⟩ (by simp) (by simp) (by simp [hi, hj])

theorem Bank.orWire {N : Nat} {B : Bank N} {f g : BitFn N}
    (hf : B.Wire f) (hg : B.Wire g) :
    B.Grow 1 (fun D => D.Wire (fun x => f x || g x)) := by
  obtain ⟨i, hi, hfi⟩ := hf
  obtain ⟨j, hj, hgj⟩ := hg
  simpa [PEqualNP.CircuitLowerBounds.GateOp.eval, hfi, hgj] using
    B.gate ⟨.or, [i, j]⟩ (by simp) (by simp) (by simp [hi, hj])

private theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem Bank.collectListVar {N : Nat} {α : Type} (B : Bank N) (l : List α)
    (cost : α → Nat) (P : α → Bank N → Prop)
    (mono : ∀ {B D : Bank N}, B.Ext D → ∀ a, P a B → P a D)
    (emit : ∀ D : Bank N, B.Ext D → ∀ a ∈ l, D.Grow (cost a) (P a)) :
    B.Grow (l.map cost).sum (fun D => ∀ a ∈ l, P a D) := by
  induction l with
  | nil => simpa using Bank.Grow.pure B (p := fun D => ∀ a ∈ ([] : List α), P a D) (by simp)
  | cons a l ih =>
    obtain ⟨D, hBD, hDsize, haveL⟩ := ih (fun D e b hb => emit D e b (List.mem_cons_of_mem a hb))
    obtain ⟨E, hDE, hEsize, ha⟩ := emit D hBD a List.mem_cons_self
    refine ⟨E, Bank.Ext.trans hBD hDE, ?_, fun b hb => ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact ha
      · exact mono hDE b (haveL b hb')

theorem Bank.collectList {N : Nat} {α : Type} (B : Bank N) (l : List α)
    (cost : Nat) (P : α → Bank N → Prop)
    (mono : ∀ {B D : Bank N}, B.Ext D → ∀ a, P a B → P a D)
    (emit : ∀ D : Bank N, B.Ext D → ∀ a ∈ l, D.Grow cost (P a)) :
    B.Grow (l.length * cost) (fun D => ∀ a ∈ l, P a D) := by
  have h := B.collectListVar l (fun _ => cost) P mono emit
  simpa [sum_map_const] using h

theorem Bank.buildAndList {N : Nat} (B : Bank N) (htrue : B.Wire (fun _ => true))
    (ws : List (BitFn N)) (hw : ∀ f ∈ ws, B.Wire f) :
    B.Grow ws.length (fun D => D.Wire (fun x => ws.all (fun f => f x))) := by
  induction ws with
  | nil => simpa using Bank.Grow.pure B htrue
  | cons f l ih =>
    obtain ⟨D, hBD, hDsize, hAll⟩ := ih (fun g hg => hw g (List.mem_cons_of_mem f hg))
    obtain ⟨E, hDE, hEsize, hwire⟩ := D.andWire ((hw f List.mem_cons_self).extend hBD) hAll
    refine ⟨E, Bank.Ext.trans hBD hDE, by simp only [List.length_cons]; omega, ?_⟩
    simpa [List.all_cons] using hwire

def bucketFn {N : Nat} {α Key : Type} [DecidableEq Key] (items : List α)
    (proj : α → Key) (val : α → BitFn N) (k : Key) : BitFn N :=
  fun x => items.any (fun a => decide (proj a = k) && val a x)

theorem Bank.buildBuckets {N : Nat} {α Key : Type} [DecidableEq Key] (B : Bank N)
    (hfalse : B.Wire (fun _ => false)) (items : List α) (proj : α → Key)
    (val : α → BitFn N) (hw : ∀ a ∈ items, B.Wire (val a)) :
    B.Grow items.length (fun D => ∀ k : Key, D.Wire (bucketFn items proj val k)) := by
  induction items with
  | nil =>
    simpa [bucketFn] using Bank.Grow.pure B (fun _ : Key => hfalse)
  | cons a rest ih =>
    obtain ⟨D, hBD, hDsize, hD⟩ := ih (fun b hb => hw b (List.mem_cons_of_mem a hb))
    obtain ⟨E, hDE, hEsize, hwire⟩ := D.orWire (hD (proj a)) ((hw a List.mem_cons_self).extend hBD)
    refine ⟨E, Bank.Ext.trans hBD hDE, by simp only [List.length_cons]; omega, fun k => ?_⟩
    by_cases hk : k = proj a
    · subst hk
      have heq : (fun x => bucketFn rest proj val (proj a) x || val a x) =
          bucketFn (a :: rest) proj val (proj a) := by
        funext x
        simp only [bucketFn, List.any_cons, decide_true, Bool.true_and, Bool.or_comm]
      rwa [← heq]
    · have heq : bucketFn rest proj val k = bucketFn (a :: rest) proj val k := by
        funext x
        have hne : proj a ≠ k := fun h => hk h.symm
        simp [bucketFn, List.any_cons, hne]
      rw [← heq]
      exact (hD k).extend hDE

def prefFn {N : Nat} (ws : List (BitFn N)) (k : Nat) : BitFn N :=
  fun x => (ws.take k).all (fun f => f x)

def suffFn {N : Nat} (ws : List (BitFn N)) (k : Nat) : BitFn N :=
  fun x => (ws.drop k).all (fun f => f x)

def omitFn {N : Nat} (ws : List (BitFn N)) (k : Nat) : BitFn N :=
  fun x => prefFn ws k x && suffFn ws (k + 1) x

theorem Bank.buildPref {N : Nat} (B : Bank N) (htrue : B.Wire (fun _ => true))
    (ws : List (BitFn N)) (hw : ∀ f ∈ ws, B.Wire f) :
    B.Grow ws.length (fun D => ∀ k ≤ ws.length, D.Wire (prefFn ws k)) := by
  have haux : ∀ m ≤ ws.length,
      B.Grow m (fun D => ∀ k ≤ m, D.Wire (prefFn ws k)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine Bank.Grow.pure B (fun k hk => ?_)
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      have heq : prefFn ws 0 = fun _ => true := by
        funext x; simp [prefFn]
      rw [heq]
      exact htrue
    | succ m ih =>
      intro hm
      obtain ⟨D, hBD, hDsize, hD⟩ := ih (Nat.le_of_succ_le hm)
      have hm_lt : m < ws.length := hm
      have hfm : D.Wire (ws[m]) := (hw (ws[m]) (List.getElem_mem hm_lt)).extend hBD
      obtain ⟨E, hDE, hEsize, hwire⟩ := D.andWire (hD m le_rfl) hfm
      refine ⟨E, Bank.Ext.trans hBD hDE, by omega, fun k hk => ?_⟩
      by_cases hkm : k = m + 1
      · subst hkm
        have heq : (fun x => prefFn ws m x && ws[m] x) = prefFn ws (m + 1) := by
          funext x
          simp only [prefFn, List.take_add_one, List.getElem?_eq_getElem hm_lt,
            Option.toList_some, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        rwa [← heq]
      · exact (hD k (by omega)).extend hDE
  exact haux ws.length le_rfl

theorem Bank.buildSuff {N : Nat} (B : Bank N) (htrue : B.Wire (fun _ => true))
    (ws : List (BitFn N)) (hw : ∀ f ∈ ws, B.Wire f) :
    B.Grow ws.length (fun D => ∀ k ≤ ws.length, D.Wire (suffFn ws k)) := by
  have haux : ∀ d ≤ ws.length,
      B.Grow d (fun D => ∀ j ≤ d, D.Wire (suffFn ws (ws.length - j))) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine Bank.Grow.pure B (fun j hj => ?_)
      have hj0 : j = 0 := Nat.le_zero.mp hj
      subst hj0
      have heq : suffFn ws (ws.length - 0) = fun _ => true := by
        funext x; simp [suffFn]
      rw [heq]
      exact htrue
    | succ d ih =>
      intro hd
      obtain ⟨D, hBD, hDsize, hD⟩ := ih (Nat.le_of_succ_le hd)
      let idx := ws.length - (d + 1)
      have hidx_lt : idx < ws.length := by dsimp [idx]; omega
      have hfm : D.Wire (ws[idx]) := (hw (ws[idx]) (List.getElem_mem hidx_lt)).extend hBD
      have hsuff_next : D.Wire (suffFn ws (ws.length - d)) := hD d le_rfl
      obtain ⟨E, hDE, hEsize, hwire⟩ := D.andWire hfm hsuff_next
      refine ⟨E, Bank.Ext.trans hBD hDE, by omega, fun j hj => ?_⟩
      by_cases hjd : j = d + 1
      · subst hjd
        have heq : (fun x => ws[idx] x && suffFn ws (ws.length - d) x) =
            suffFn ws (ws.length - (d + 1)) := by
          funext x
          have hdrop : ws.drop idx = ws[idx] :: ws.drop (ws.length - d) := by
            have h1 : ws.length - d = idx + 1 := by dsimp [idx]; omega
            rw [h1]
            exact List.drop_eq_getElem_cons hidx_lt
          have hidx_eq : ws.length - (d + 1) = idx := rfl
          rw [hidx_eq]
          dsimp only [suffFn]
          rw [hdrop, List.all_cons]
        rwa [← heq]
      · exact (hD j (by omega)).extend hDE
  refine (haux ws.length le_rfl).weaken le_rfl (fun D hD k hk => ?_)
  have hsub : ws.length - (ws.length - k) = k := by omega
  simpa [hsub] using hD (ws.length - k) (Nat.sub_le ws.length k)

theorem Bank.buildOmit {N : Nat} (B : Bank N) (htrue : B.Wire (fun _ => true))
    (ws : List (BitFn N)) (hw : ∀ f ∈ ws, B.Wire f) :
    B.Grow (3 * ws.length) (fun D => D.Wire (prefFn ws ws.length) ∧
      ∀ k < ws.length, D.Wire (omitFn ws k)) := by
  obtain ⟨D, hBD, hDsize, hP⟩ := B.buildPref htrue ws hw
  obtain ⟨E, hDE, hEsize, hS⟩ := D.buildSuff (htrue.extend hBD) ws (fun f hf => (hw f hf).extend hBD)
  obtain ⟨F, hEF, hFsize, hO⟩ := E.collectList (List.range ws.length) 1
    (fun k F => F.Wire (omitFn ws k))
    (fun hExt _ h => h.extend hExt)
    (fun G hEG k hk => by
      have hk_lt : k < ws.length := List.mem_range.mp hk
      have hPG := ((hP k (by omega)).extend hDE).extend hEG
      have hSG := (hS (k + 1) hk_lt).extend hEG
      exact G.andWire hPG hSG)
  refine ⟨F, Bank.Ext.trans hBD (Bank.Ext.trans hDE hEF), ?_, ?_, ?_⟩
  · simp only [List.length_range] at hFsize; omega
  · exact ((hP ws.length le_rfl).extend hDE).extend hEF
  · intro k hk
    exact hO k (List.mem_range.mpr hk)

noncomputable def nodeWires (C : Ctx) (i : Fin C.t) (s : Fin C.n → Bool × Q) :
    List (BitFn (9 * C.m)) :=
  (C.owned i).map (fun e => C.matchFn e (relPerm s C.u C.v e)) ++
  (C.children i).map (fun c => C.upFn c (normRestrict (C.overlap c) s))

theorem nodeWires_all (C : Ctx) (i : Fin C.t) (s : Fin C.n → Bool × Q) :
    prefFn (nodeWires C i s) (nodeWires C i s).length = C.allUpFn i s := by
  funext x
  rw [prefFn, List.take_length]
  simp [nodeWires, Ctx.allUpFn, List.all_append, List.all_map, Function.comp_def]

theorem omitFn_owned_eq (C : Ctx) (i : Fin C.t) (s : Fin C.n → Bool × Q)
    (e : Fin C.m) (he : e ∈ C.owned i) :
    omitFn (nodeWires C i s) ((C.owned i).idxOf e) =
      fun x => ((C.owned i).filter (· ≠ e)).all (fun e' => C.matchFn e' (relPerm s C.u C.v e') x) &&
        (C.children i).all (fun c' => C.upFn c' (normRestrict (C.overlap c') s) x) := by
  funext x
  let k := (C.owned i).idxOf e
  have hk_lt : k < (C.owned i).length := List.idxOf_lt_length_of_mem he
  have hsplit : C.owned i = (C.owned i).take k ++ e :: (C.owned i).drop (k + 1) := by
    have h1 := List.take_append_drop k (C.owned i)
    have hdrop : (C.owned i).drop k = (C.owned i)[k] :: (C.owned i).drop (k + 1) :=
      List.drop_eq_getElem_cons hk_lt
    rw [List.getElem_idxOf hk_lt] at hdrop
    rw [← hdrop]
    exact h1.symm
  have hnodup := C.owned_nodup i
  have hnot_take : e ∉ (C.owned i).take k := by
    rw [hsplit, List.nodup_append] at hnodup
    exact fun h => hnodup.2.2 e h e List.mem_cons_self rfl
  have hnot_drop : e ∉ (C.owned i).drop (k + 1) := by
    rw [hsplit, List.nodup_append, List.nodup_cons] at hnodup
    exact hnodup.2.1.1
  have hmem_iff : ∀ e', e' ∈ (C.owned i).filter (· ≠ e) ↔
      e' ∈ (C.owned i).take k ++ (C.owned i).drop (k + 1) := by
    intro e'
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_append]
    constructor
    · rintro ⟨he', hne⟩
      rw [hsplit] at he'
      simp only [List.mem_append, List.mem_cons] at he'
      rcases he' with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd rfl hne
      · exact Or.inr h2
    · rintro (h1 | h2)
      · refine ⟨?_, fun h => by rw [h] at h1; exact hnot_take h1⟩
        rw [hsplit]; exact List.mem_append_left _ h1
      · refine ⟨?_, fun h => by rw [h] at h2; exact hnot_drop h2⟩
        rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem e h2)
  have htake : (nodeWires C i s).take k =
      ((C.owned i).take k).map (fun e' => C.matchFn e' (relPerm s C.u C.v e')) := by
    simp only [nodeWires, List.take_append, List.length_map]
    have h1 : k - (C.owned i).length = 0 := by omega
    rw [h1, List.take_zero]
    have h2 : List.take k (List.map (fun e' => C.matchFn e' (relPerm s C.u C.v e')) (C.owned i)) ++ [] =
        List.take k (List.map (fun e' => C.matchFn e' (relPerm s C.u C.v e')) (C.owned i)) :=
      List.append_nil _
    rw [h2, List.map_take]
  have hdrop : (nodeWires C i s).drop (k + 1) =
      ((C.owned i).drop (k + 1)).map (fun e' => C.matchFn e' (relPerm s C.u C.v e')) ++
      (C.children i).map (fun c => C.upFn c (normRestrict (C.overlap c) s)) := by
    simp only [nodeWires, List.drop_append, List.length_map]
    have h1 : k + 1 - (C.owned i).length = 0 := by omega
    rw [h1, List.drop_zero, List.map_drop]
  have hk_def : (C.owned i).idxOf e = k := rfl
  simp only [omitFn, prefFn, suffFn]
  rw [hk_def, htake, hdrop]
  simp only [List.all_append, List.all_map, Function.comp_def, ← Bool.and_assoc]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩ e' he'
    rcases List.mem_append.mp ((hmem_iff e').mp he') with h | h
    · exact h1 e' h
    · exact h2 e' h
  · intro h
    exact ⟨fun e' he' => h e' ((hmem_iff e').mpr (List.mem_append.mpr (Or.inl he'))),
      fun e' he' => h e' ((hmem_iff e').mpr (List.mem_append.mpr (Or.inr he')))⟩

theorem omitFn_child_eq (C : Ctx) (i : Fin C.t) (s : Fin C.n → Bool × Q)
    (c : Fin C.t) (hc : c ∈ C.children i) :
    omitFn (nodeWires C i s) ((C.owned i).length + (C.children i).idxOf c) =
      fun x => (C.owned i).all (fun e' => C.matchFn e' (relPerm s C.u C.v e') x) &&
        ((C.children i).filter (· ≠ c)).all (fun c' => C.upFn c' (normRestrict (C.overlap c') s) x) := by
  funext x
  let k := (C.children i).idxOf c
  have hk_lt : k < (C.children i).length := List.idxOf_lt_length_of_mem hc
  have hsplit : C.children i = (C.children i).take k ++ c :: (C.children i).drop (k + 1) := by
    have h1 := List.take_append_drop k (C.children i)
    have hdrop : (C.children i).drop k = (C.children i)[k] :: (C.children i).drop (k + 1) :=
      List.drop_eq_getElem_cons hk_lt
    rw [List.getElem_idxOf hk_lt] at hdrop
    rw [← hdrop]
    exact h1.symm
  have hnodup := C.children_nodup i
  have hnot_take : c ∉ (C.children i).take k := by
    rw [hsplit, List.nodup_append] at hnodup
    exact fun h => hnodup.2.2 c h c List.mem_cons_self rfl
  have hnot_drop : c ∉ (C.children i).drop (k + 1) := by
    rw [hsplit, List.nodup_append, List.nodup_cons] at hnodup
    exact hnodup.2.1.1
  have hmem_iff : ∀ c', c' ∈ (C.children i).filter (· ≠ c) ↔
      c' ∈ (C.children i).take k ++ (C.children i).drop (k + 1) := by
    intro c'
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_append]
    constructor
    · rintro ⟨hc', hne⟩
      rw [hsplit] at hc'
      simp only [List.mem_append, List.mem_cons] at hc'
      rcases hc' with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd rfl hne
      · exact Or.inr h2
    · rintro (h1 | h2)
      · refine ⟨?_, fun h => by rw [h] at h1; exact hnot_take h1⟩
        rw [hsplit]; exact List.mem_append_left _ h1
      · refine ⟨?_, fun h => by rw [h] at h2; exact hnot_drop h2⟩
        rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem c h2)
  have htake : (nodeWires C i s).take ((C.owned i).length + k) =
      (C.owned i).map (fun e' => C.matchFn e' (relPerm s C.u C.v e')) ++
      ((C.children i).take k).map (fun c' => C.upFn c' (normRestrict (C.overlap c') s)) := by
    simp only [nodeWires, List.take_append, List.length_map]
    simp [Nat.add_sub_cancel_left, List.map_take]
  have hdrop : (nodeWires C i s).drop ((C.owned i).length + k + 1) =
      ((C.children i).drop (k + 1)).map (fun c' => C.upFn c' (normRestrict (C.overlap c') s)) := by
    simp only [nodeWires, List.drop_append, List.length_map]
    have h1 : (C.owned i).length + k + 1 - (C.owned i).length = k + 1 := by omega
    have h2 : ((C.owned i).map (fun e' => C.matchFn e' (relPerm s C.u C.v e'))).drop
        ((C.owned i).length + k + 1) = [] :=
      List.drop_eq_nil_of_le (by simp [List.length_map]; omega)
    rw [h1, h2, List.nil_append, List.map_drop]
  have hk_def : (C.children i).idxOf c = k := rfl
  simp only [omitFn, prefFn, suffFn]
  rw [hk_def, htake, hdrop]
  simp only [List.all_append, List.all_map, Function.comp_def, Bool.and_assoc]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩ c' hc'
    rcases List.mem_append.mp ((hmem_iff c').mp hc') with h | h
    · exact h1 c' h
    · exact h2 c' h
  · intro h
    exact ⟨fun c' hc' => h c' ((hmem_iff c').mpr (List.mem_append.mpr (Or.inl hc'))),
      fun c' hc' => h c' ((hmem_iff c').mpr (List.mem_append.mpr (Or.inr hc')))⟩

noncomputable def Ctx.charged (C : Ctx) (i : Fin C.t) : Nat := by
  classical
  exact 1 + ((Finset.univ : Finset (Fin C.t)).filter (fun j =>
    i ≠ j ∧ (C.par i = j ∨ C.par j = i))).card +
    ((Finset.univ : Finset (Fin C.m)).filter (fun e => C.owner e = i)).card

theorem Ctx.nodeWires_length_le (C : Ctx) (i : Fin C.t) (s : Fin C.n → Bool × Q) :
    (nodeWires C i s).length + 1 ≤ C.charged i := by
  classical
  have hlen : (nodeWires C i s).length = (C.owned i).length + (C.children i).length := by
    simp [nodeWires, List.length_append, List.length_map]
  have hown : (C.owned i).length =
      ((Finset.univ : Finset (Fin C.m)).filter (fun e => C.owner e = i)).card := by
    rw [← List.toFinset_card_of_nodup (C.owned_nodup i)]
    congr 1
    ext e
    simp [C.mem_owned_iff]
  have hch : (C.children i).length ≤
      ((Finset.univ : Finset (Fin C.t)).filter (fun j =>
        i ≠ j ∧ (C.par i = j ∨ C.par j = i))).card := by
    rw [← List.toFinset_card_of_nodup (C.children_nodup i)]
    apply Finset.card_le_card
    intro c hc
    have hmem := (C.mem_children_iff i c).mp (List.mem_toFinset.mp hc)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, hmem.1.symm, Or.inr hmem.2⟩
  unfold Ctx.charged
  have h1 : ∀ (f1 f2 : Fintype (Fin C.t)) (d1 d2 : DecidablePred (fun j : Fin C.t =>
      i ≠ j ∧ (C.par i = j ∨ C.par j = i))),
      (@Finset.filter _ _ d1 (@Finset.univ _ f1)).card =
      (@Finset.filter _ _ d2 (@Finset.univ _ f2)).card := by
    intro f1 f2 d1 d2; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 : ∀ (f1 f2 : Fintype (Fin C.m)) (d1 d2 : DecidablePred (fun e : Fin C.m => C.owner e = i)),
      (@Finset.filter _ _ d1 (@Finset.univ _ f1)).card =
      (@Finset.filter _ _ d2 (@Finset.univ _ f2)).card := by
    intro f1 f2 d1 d2; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hlen]
  calc (C.owned i).length + (C.children i).length + 1
      = 1 + (C.children i).length + (C.owned i).length := by omega
    _ ≤ _ := Nat.add_le_add
        (Nat.add_le_add_left (le_trans hch (le_of_eq (h1 _ _ _ _))) 1)
        (le_of_eq (hown.trans (h2 _ _ _ _)))

def BaseReady (C : Ctx) (B : Bank (9 * C.m)) : Prop :=
  B.Wire (fun _ => false) ∧ B.Wire (fun _ => true) ∧
    ∀ (e : Fin C.m) (p : Equiv.Perm Q), B.Wire (C.matchFn e p)

theorem BaseReady.extend {C : Ctx} {B D : Bank (9 * C.m)} (h : BaseReady C B) (ext : B.Ext D) :
    BaseReady C D :=
  ⟨h.1.extend ext, h.2.1.extend ext, fun e p => (h.2.2 e p).extend ext⟩

theorem buildBase (C : Ctx) :
    (Bank.empty (9 * C.m)).Grow (2 + 12 * C.m) (BaseReady C) := by
  obtain ⟨D0, hED0, hD0size, hf⟩ := (Bank.empty (9 * C.m)).const false
  obtain ⟨D, hD0D, hDsize, ht⟩ := D0.const true
  have hED : (Bank.empty (9 * C.m)).Ext D := Bank.Ext.trans hED0 hD0D
  let perms := (Finset.univ : Finset (Equiv.Perm Q)).toList
  have hperms_len : perms.length = 6 := by
    dsimp [perms]
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_perm, ZMod.card 3]
    decide
  let pairs := (List.finRange C.m).product perms
  have hpairs_len : pairs.length = 6 * C.m := by
    dsimp [pairs, List.product]
    have hlen : ∀ (l₁ : List (Fin C.m)) (l₂ : List (Equiv.Perm Q)),
        (l₁.flatMap (fun a => l₂.map (fun b => (a, b)))).length = l₁.length * l₂.length := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp
      | cons a l₁ ih => simp [List.length_map, ih, Nat.succ_mul, Nat.add_comm]
    rw [hlen, List.length_finRange, hperms_len]
    ring
  obtain ⟨E, hDE, hEsize, hm⟩ := D.collectList pairs 2
    (fun ep E => E.Wire (C.matchFn ep.1 ep.2))
    (fun hExt _ h => h.extend hExt)
    (fun E hExt ep _ => by
      let i0 := 9 * ep.1.val + 3 * (0 : Q).val + (ep.2 0).val
      let i1 := 9 * ep.1.val + 3 * (1 : Q).val + (ep.2 1).val
      let i2 := 9 * ep.1.val + 3 * (2 : Q).val + (ep.2 2).val
      have hi0 : i0 < 9 * C.m := by
        have := ep.1.isLt; have := (ep.2 0).val_lt; have := (0 : Q).val_lt; omega
      have hi1 : i1 < 9 * C.m := by
        have := ep.1.isLt; have := (ep.2 1).val_lt; have := (1 : Q).val_lt; omega
      have hi2 : i2 < 9 * C.m := by
        have := ep.1.isLt; have := (ep.2 2).val_lt; have := (2 : Q).val_lt; omega
      have hext0 := Bank.Ext.trans hED hExt
      have w0 := Bank.input_ofFn hi0 E hext0
      have w1 := Bank.input_ofFn hi1 E hext0
      have w2 := Bank.input_ofFn hi2 E hext0
      obtain ⟨F, hEF, hFsize, w01⟩ := E.andWire w0 w1
      obtain ⟨G, hFG, hGsize, w012⟩ := F.andWire w01 (w2.extend hEF)
      refine ⟨G, Bank.Ext.trans hEF hFG, by omega, ?_⟩
      have heq : (fun x =>
          ((List.ofFn x).getD i0 false && (List.ofFn x).getD i1 false) &&
            (List.ofFn x).getD i2 false) = C.matchFn ep.1 ep.2 := by
        funext x
        simp only [Ctx.matchFn, i0, i1, i2, Bool.and_assoc]
      rwa [← heq])
  refine ⟨E, Bank.Ext.trans hED hDE, ?_, (hf.extend hD0D).extend hDE, ht.extend hDE, fun e p => ?_⟩
  · simp only [Bank.empty, List.length_nil] at hD0size hDsize hEsize ⊢
    rw [hpairs_len] at hEsize
    omega
  · exact hm (e, p) (List.mem_product.mpr ⟨List.mem_finRange e, Finset.mem_toList.mpr (Finset.mem_univ p)⟩)

def UpReady (C : Ctx) (k : Nat) (D : Bank (9 * C.m)) : Prop :=
  BaseReady C D ∧ ∀ i : Fin C.t, C.t - i.val ≤ k → ∀ π, D.Wire (C.upFn i π)

theorem UpReady.extend {C : Ctx} {k : Nat} {B D : Bank (9 * C.m)} (h : UpReady C k B)
    (ext : B.Ext D) : UpReady C k D :=
  ⟨h.1.extend ext, fun i hi π => (h.2 i hi π).extend ext⟩

theorem buildUpNode (C : Ctx) (B : Bank (9 * C.m)) (k : Nat) (hk : k < C.t)
    (hReady : UpReady C k B) :
    let i : Fin C.t := ⟨C.t - 1 - k, by omega⟩
    B.Grow (C.charged i * (C.states i).length) (UpReady C (k + 1)) := by
  classical
  intro i
  have hi_eq : C.t - i.val = k + 1 := by dsimp [i]; omega
  have h1 : B.Grow ((C.states i).length * (C.charged i - 1)) (fun D =>
      UpReady C k D ∧ ∀ s ∈ C.states i, D.Wire (C.allUpFn i s)) := by
    obtain ⟨D, hBD, hDsize, hW⟩ := B.collectListVar (C.states i)
      (fun s => (nodeWires C i s).length)
      (fun s E => E.Wire (C.allUpFn i s))
      (fun hExt _ h => h.extend hExt)
      (fun E hExt s _ => by
        have hRE := hReady.extend hExt
        have hw : ∀ f ∈ nodeWires C i s, E.Wire f := by
          intro f hf
          simp only [nodeWires, List.mem_append, List.mem_map] at hf
          rcases hf with ⟨e, _, rfl⟩ | ⟨c, hc, rfl⟩
          · exact hRE.1.2.2 e _
          · have hgt : i < c := C.child_gt hc
            have hcle : C.t - c.val ≤ k := by have : i.val < c.val := hgt; omega
            exact hRE.2 c hcle _
        refine (E.buildAndList hRE.1.2.1 (nodeWires C i s) hw).weaken le_rfl (fun F hF => ?_)
        have heq : (fun x => (nodeWires C i s).all (fun f => f x)) = C.allUpFn i s := by
          funext x
          simp [nodeWires, Ctx.allUpFn, List.all_append, List.all_map, Function.comp_def]
        rwa [← heq])
    have hsum : ((C.states i).map (fun s => (nodeWires C i s).length)).sum ≤
        (C.states i).length * (C.charged i - 1) := by
      have hle : ∀ s ∈ C.states i, (nodeWires C i s).length ≤ C.charged i - 1 := by
        intro s _
        have := C.nodeWires_length_le i s
        omega
      calc
        ((C.states i).map (fun s => (nodeWires C i s).length)).sum
            ≤ ((C.states i).map (fun _ => C.charged i - 1)).sum := by
          apply List.sum_le_sum
          intro s hs
          exact hle s hs
        _ = (C.states i).length * (C.charged i - 1) := by
          induction (C.states i) with
          | nil => simp
          | cons _ _ ih => simp [List.length_cons, ih]; ring
    exact ⟨D, hBD, le_trans hDsize (Nat.add_le_add_left hsum _), ⟨hReady.extend hBD, hW⟩⟩
  have h2 : B.Grow ((C.states i).length * (C.charged i - 1) + (C.states i).length)
      (UpReady C (k + 1)) := h1.bind (fun D _ ⟨hRD, hAll⟩ => by
    letI : DecidableEq (Fin C.n → Bool × Q) := Classical.decEq _
    obtain ⟨E, hDE, hEsize, hBuck⟩ := D.buildBuckets hRD.1.1 (C.states i)
      (normRestrict (C.overlap i)) (C.allUpFn i) hAll
    refine ⟨E, hDE, hEsize, ⟨(hRD.extend hDE).1, fun j hj π => ?_⟩⟩
    by_cases hjk : C.t - j.val ≤ k
    · exact (hRD.extend hDE).2 j hjk π
    · have hj_eq : j = i := Fin.ext (by omega)
      subst hj_eq
      have heq : bucketFn (C.states i) (normRestrict (C.overlap i)) (C.allUpFn i) π =
          C.upFn i π := by
        funext x
        rw [C.upFn_eq]
        rfl
      rw [← heq]
      exact hBuck π)
  have hcost : (C.states i).length * (C.charged i - 1) + (C.states i).length ≤
      C.charged i * (C.states i).length := by
    have hpos : 1 ≤ C.charged i := by dsimp [Ctx.charged]; omega
    exact le_of_eq (calc
      (C.states i).length * (C.charged i - 1) + (C.states i).length
          = (C.states i).length * (C.charged i - 1 + 1) := by ring
      _ = C.charged i * (C.states i).length := by rw [Nat.sub_add_cancel hpos, Nat.mul_comm])
  exact h2.weaken hcost (fun D hD => hD)

theorem list_range_sum_eq (k : Nat) (g : Nat → Nat) :
    ((List.range k).map g).sum = ∑ m ∈ Finset.range k, g m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

def fin_rev_equiv (n : Nat) : Fin n ≃ Fin n where
  toFun i := ⟨n - 1 - i.val, by have := i.isLt; omega⟩
  invFun i := ⟨n - 1 - i.val, by have := i.isLt; omega⟩
  left_inv i := by have := i.isLt; exact Fin.ext (by dsimp; omega)
  right_inv i := by have := i.isLt; exact Fin.ext (by dsimp; omega)

theorem buildUp (C : Ctx) (B : Bank (9 * C.m)) (hBase : BaseReady C B) :
    B.Grow (∑ i : Fin C.t, C.charged i * (C.states i).length) (UpReady C C.t) := by
  have haux : ∀ k ≤ C.t,
      B.Grow ((List.range k).map (fun m =>
        if hm : m < C.t then
          let i : Fin C.t := ⟨C.t - 1 - m, by omega⟩
          C.charged i * (C.states i).length
        else 0)).sum (UpReady C k) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨B, Bank.Ext.refl _, by simp,
        ⟨hBase, fun i hi => False.elim (by have := i.isLt; omega)⟩⟩
    | succ k ih =>
      intro hk
      have hk_lt : k < C.t := hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hstep := hprev.bind (fun D _ hRD => buildUpNode C D k hk_lt hRD)
      refine hstep.weaken ?_ (fun D hD => hD)
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, dif_pos hk_lt]
      exact le_rfl
  refine (haux C.t le_rfl).weaken ?_ (fun D hD => hD)
  rw [list_range_sum_eq, ← Fin.sum_univ_eq_sum_range]
  have h1 : (∑ k : Fin C.t,
      (if hm : k.val < C.t then
        let i : Fin C.t := ⟨C.t - 1 - k.val, by omega⟩
        C.charged i * (C.states i).length
      else 0)) =
      ∑ k : Fin C.t,
        C.charged ⟨C.t - 1 - k.val, by omega⟩ * (C.states ⟨C.t - 1 - k.val, by omega⟩).length := by
    apply Finset.sum_congr rfl
    intro k _
    exact dif_pos k.isLt
  rw [h1]
  exact le_of_eq (Fintype.sum_equiv (fin_rev_equiv C.t) _ _ (fun k => rfl))

def DownReady (C : Ctx) (k : Nat) (D : Bank (9 * C.m)) : Prop :=
  UpReady C C.t D ∧
  (∀ i : Fin C.t, i.val < k →
    (∀ c ∈ C.children i, ∀ π, D.Wire (C.downFn c π)) ∧
    (∀ e ∈ C.owned i, ∀ p, D.Wire (C.edgePermFn e p))) ∧
  (0 < k → D.Wire C.rootFn)

theorem DownReady.extend {C : Ctx} {k : Nat} {B D : Bank (9 * C.m)} (h : DownReady C k B)
    (ext : B.Ext D) : DownReady C k D :=
  ⟨h.1.extend ext,
    fun i hi => ⟨fun c hc π => (h.2.1 i hi).1 c hc π |>.extend ext,
      fun e he p => (h.2.1 i hi).2 e he p |>.extend ext⟩,
    fun hk => (h.2.2 hk).extend ext⟩

theorem buildDownNode (C : Ctx) (B : Bank (9 * C.m)) (k : Nat) (hk : k < C.t)
    (hReady : DownReady C k B) :
    let i : Fin C.t := ⟨k, hk⟩
    B.Grow (6 * C.charged i * (C.states i).length) (DownReady C (k + 1)) := by
  classical
  intro i
  let dFn (s : Fin C.n → Bool × Q) : BitFn (9 * C.m) :=
    if i.val = 0 then (fun _ => true) else C.downFn i (normRestrict (C.overlap i) s)
  have hdFn : ∀ (D : Bank (9 * C.m)), DownReady C k D → ∀ s, D.Wire (dFn s) := by
    intro D hD s
    by_cases hi0 : i.val = 0
    · simpa [dFn, hi0] using hD.1.1.2.1
    · have hp_lt : (C.par i).val < k := by
        have := C.par_lt hi0
        have : (C.par i).val < i.val := this
        omega
      have hi_ch : i ∈ C.children (C.par i) := by
        have hlt : (C.par i).val < i.val := C.par_lt hi0
        exact (C.mem_children_iff (C.par i) i).mpr
          ⟨fun h => absurd (congrArg Fin.val h).symm (Nat.ne_of_lt hlt), rfl⟩
      simpa [dFn, hi0] using (hD.2.1 (C.par i) hp_lt).1 i hi_ch (normRestrict (C.overlap i) s)
  have h1 : B.Grow ((C.states i).length * (4 * (C.charged i - 1) + 1)) (fun D =>
      DownReady C k D ∧
      ∀ s ∈ C.states i, D.Wire (C.allFullFn i s) ∧
        ∀ idx < (nodeWires C i s).length,
          D.Wire (fun x => dFn s x && omitFn (nodeWires C i s) idx x)) := by
    obtain ⟨D, hBD, hDsize, hW⟩ := B.collectListVar (C.states i)
      (fun s => 4 * (nodeWires C i s).length + 1)
      (fun s E => E.Wire (C.allFullFn i s) ∧
        ∀ idx < (nodeWires C i s).length,
          E.Wire (fun x => dFn s x && omitFn (nodeWires C i s) idx x))
      (fun hExt _ ⟨h1, h2⟩ => ⟨h1.extend hExt, fun idx hi => (h2 idx hi).extend hExt⟩)
      (fun E hExt s _ => by
        have hRE := hReady.extend hExt
        have hw : ∀ f ∈ nodeWires C i s, E.Wire f := by
          intro f hf
          simp only [nodeWires, List.mem_append, List.mem_map] at hf
          rcases hf with ⟨e, _, rfl⟩ | ⟨c, _, rfl⟩
          · exact hRE.1.1.2.2 e _
          · exact hRE.1.2 c (Nat.sub_le C.t c.val) _
        obtain ⟨F, hEF, hFsize, hAllUp, hO⟩ := E.buildOmit hRE.1.1.2.1 (nodeWires C i s) hw
        have hdF := hdFn F (hRE.extend hEF) s
        have hAllUp' : F.Wire (C.allUpFn i s) := by rwa [← nodeWires_all C i s]
        obtain ⟨G, hFG, hGsize, hFullAll⟩ := F.andWire hdF hAllUp'
        obtain ⟨H, hGH, hHsize, hFullOmit⟩ := G.collectList (List.range (nodeWires C i s).length) 1
          (fun idx H => H.Wire (fun x => dFn s x && omitFn (nodeWires C i s) idx x))
          (fun hExt2 _ h => h.extend hExt2)
          (fun H hExt2 idx hidx => by
            have hidx_lt : idx < (nodeWires C i s).length := List.mem_range.mp hidx
            have hdH := (hdF.extend hFG).extend hExt2
            have hoH := ((hO idx hidx_lt).extend hFG).extend hExt2
            exact H.andWire hdH hoH)
        have hEH := Bank.Ext.trans hEF (Bank.Ext.trans hFG hGH)
        have hAllFullH : H.Wire (C.allFullFn i s) := by
          have heq : (fun x => dFn s x && C.allUpFn i s x) = C.allFullFn i s := by
            funext x
            dsimp [dFn, Ctx.allFullFn]
            by_cases h0 : i.val = 0 <;> simp [h0]
          rw [← heq]
          exact hFullAll.extend hGH
        refine ⟨H, hEH, by simp [List.length_range] at hHsize; omega, hAllFullH, fun idx hidx => ?_⟩
        exact hFullOmit idx (List.mem_range.mpr hidx))
    have hsum : ((C.states i).map (fun s => 4 * (nodeWires C i s).length + 1)).sum ≤
        (C.states i).length * (4 * (C.charged i - 1) + 1) := by
      have hle : ∀ s ∈ C.states i,
          4 * (nodeWires C i s).length + 1 ≤ 4 * (C.charged i - 1) + 1 := by
        intro s _
        have := C.nodeWires_length_le i s
        omega
      calc
        ((C.states i).map (fun s => 4 * (nodeWires C i s).length + 1)).sum
            ≤ ((C.states i).map (fun _ => 4 * (C.charged i - 1) + 1)).sum := by
          apply List.sum_le_sum; intro s hs; exact hle s hs
        _ = (C.states i).length * (4 * (C.charged i - 1) + 1) := by
          induction (C.states i) with
          | nil => simp
          | cons _ _ ih => simp [List.length_cons, ih]; ring
    exact ⟨D, hBD, le_trans hDsize (Nat.add_le_add_left hsum _), ⟨hReady.extend hBD, hW⟩⟩
  have h2 : B.Grow ((C.states i).length * (4 * (C.charged i - 1) + 1) +
      (if i.val = 0 then (C.states i).length else 0)) (fun D =>
      DownReady C k D ∧
      (i.val = 0 → D.Wire C.rootFn) ∧
      ∀ s ∈ C.states i, ∀ idx < (nodeWires C i s).length,
        D.Wire (fun x => dFn s x && omitFn (nodeWires C i s) idx x)) := by
    refine h1.bind (fun D _ ⟨hRD, hW⟩ => ?_)
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      have hiz : i = ⟨0, C.htpos⟩ := Fin.ext hi0
      obtain ⟨E, hDE, hEsize, hBuck⟩ := D.buildBuckets hRD.1.1.1 (C.states i)
        (fun _ => ()) (C.allFullFn i) (fun s hs => (hW s hs).1)
      refine ⟨E, hDE, hEsize, ⟨hRD.extend hDE, fun _ => ?_, fun s hs idx hidx => ?_⟩⟩
      · have heq : bucketFn (C.states i) (fun _ => ()) (C.allFullFn i) () = C.rootFn := by
          funext x
          simp [bucketFn, Ctx.rootFn, hiz]
        rw [← heq]
        exact hBuck ()
      · exact ((hW s hs).2 idx hidx).extend hDE
    · simp only [hi0, ↓reduceIte]
      exact ⟨D, Bank.Ext.refl _, by simp,
        ⟨hRD, fun h => False.elim h, fun s hs idx hidx => (hW s hs).2 idx hidx⟩⟩
  have h3 : B.Grow ((C.states i).length * (4 * (C.charged i - 1) + 1) +
      (if i.val = 0 then (C.states i).length else 0) +
      (C.children i).length * (C.states i).length) (fun D =>
      DownReady C k D ∧
      (i.val = 0 → D.Wire C.rootFn) ∧
      (∀ s ∈ C.states i, ∀ idx < (nodeWires C i s).length,
        D.Wire (fun x => dFn s x && omitFn (nodeWires C i s) idx x)) ∧
      ∀ c ∈ C.children i, ∀ π, D.Wire (C.downFn c π)) :=
    h2.bind (fun D _ ⟨hRD, hRoot, hO⟩ => by
    letI : DecidableEq (Fin C.n → Bool × Q) := Classical.decEq _
    obtain ⟨E, hDE, hEsize, hCh⟩ := D.collectList (C.children i) (C.states i).length
      (fun c E => ∀ π, E.Wire (C.downFn c π))
      (fun hExt _ h π => (h π).extend hExt)
      (fun E hExt c hc => by
        have hc_mem : c ∈ C.children i := hc
        have hRE := hRD.extend hExt
        have hidx_lt : (C.owned i).length + (C.children i).idxOf c <
            (C.owned i).length + (C.children i).length := by
          have := List.idxOf_lt_length_of_mem hc_mem
          omega
        have hlen : (nodeWires C i (fun _ => one)).length =
            (C.owned i).length + (C.children i).length := by
          simp [nodeWires, List.length_append, List.length_map]
        have hw : ∀ s ∈ C.states i, E.Wire (fun x => C.omitChildFn i s c x) := by
          intro s hs
          have hlen_s : (nodeWires C i s).length =
              (C.owned i).length + (C.children i).length := by
            simp [nodeWires, List.length_append, List.length_map]
          have hwire := ((hO s hs ((C.owned i).length + (C.children i).idxOf c)
            (by rw [hlen_s]; exact hidx_lt)).extend hExt)
          have heq : (fun x => dFn s x && omitFn (nodeWires C i s)
              ((C.owned i).length + (C.children i).idxOf c) x) = C.omitChildFn i s c := by
            funext x
            rw [omitFn_child_eq C i s c hc_mem]
            dsimp [dFn, Ctx.omitChildFn]
            by_cases h0 : i.val = 0 <;> simp [h0]
          rwa [← heq]
        obtain ⟨F, hEF, hFsize, hBuck⟩ := E.buildBuckets hRE.1.1.1 (C.states i)
          (normRestrict (C.overlap c)) (fun s => C.omitChildFn i s c) hw
        refine ⟨F, hEF, hFsize, fun π => ?_⟩
        have hc0 : c.val ≠ 0 := by
          have hgt : i < c := C.child_gt hc_mem
          have : i.val < c.val := hgt
          omega
        have hpc : C.par c = i := ((C.mem_children_iff i c).mp hc_mem).2
        have heq : bucketFn (C.states i) (normRestrict (C.overlap c))
            (fun s => C.omitChildFn i s c) π = C.downFn c π := by
          funext x
          rw [C.downFn_eq hc0, hpc]
          rfl
        rw [← heq]
        exact hBuck π)
    exact ⟨E, hDE, hEsize, ⟨hRD.extend hDE, fun h => (hRoot h).extend hDE,
      fun s hs idx hidx => (hO s hs idx hidx).extend hDE, hCh⟩⟩)
  have h4 : B.Grow ((C.states i).length * (4 * (C.charged i - 1) + 1) +
      (if i.val = 0 then (C.states i).length else 0) +
      (C.children i).length * (C.states i).length +
      (C.owned i).length * (C.states i).length) (DownReady C (k + 1)) :=
    h3.bind (fun D _ ⟨hRD, hRoot, hO, hCh⟩ => by
    obtain ⟨E, hDE, hEsize, hOwn⟩ := D.collectList (C.owned i) (C.states i).length
      (fun e E => ∀ p : Equiv.Perm Q, E.Wire (C.edgePermFn e p))
      (fun hExt _ h p => (h p).extend hExt)
      (fun E hExt e he => by
        have he_mem : e ∈ C.owned i := he
        have hRE := hRD.extend hExt
        have hidx_lt : (C.owned i).idxOf e < (C.owned i).length :=
          List.idxOf_lt_length_of_mem he_mem
        have hw : ∀ s ∈ C.states i, E.Wire (fun x => C.omitEdgeFn i s e x) := by
          intro s hs
          have hlen_s : (nodeWires C i s).length =
              (C.owned i).length + (C.children i).length := by
            simp [nodeWires, List.length_append, List.length_map]
          have hwire := ((hO s hs ((C.owned i).idxOf e)
            (by rw [hlen_s]; omega)).extend hExt)
          have heq : (fun x => dFn s x && omitFn (nodeWires C i s)
              ((C.owned i).idxOf e) x) = C.omitEdgeFn i s e := by
            funext x
            rw [omitFn_owned_eq C i s e he_mem]
            dsimp [dFn, Ctx.omitEdgeFn]
            by_cases h0 : i.val = 0 <;> simp [h0]
          rwa [← heq]
        obtain ⟨F, hEF, hFsize, hBuck⟩ := E.buildBuckets hRE.1.1.1 (C.states i)
          (fun s => relPerm s C.u C.v e) (fun s => C.omitEdgeFn i s e) hw
        refine ⟨F, hEF, hFsize, fun p => ?_⟩
        have how : C.owner e = i := (C.mem_owned_iff i e).mp he_mem
        have heq : bucketFn (C.states i) (fun s => relPerm s C.u C.v e)
            (fun s => C.omitEdgeFn i s e) p = C.edgePermFn e p := by
          funext x
          simp only [bucketFn, Ctx.edgePermFn, how]
        rw [← heq]
        exact hBuck p)
    refine ⟨E, hDE, hEsize, ⟨(hRD.extend hDE).1, fun j hj => ?_, fun hk1 => ?_⟩⟩
    · by_cases hjk : j.val < k
      · have hj' := (hRD.extend hDE).2.1 j hjk
        exact hj'
      · have hj_eq : j = i := Fin.ext (by dsimp [i]; omega)
        subst hj_eq
        exact ⟨fun c hc π => (hCh c hc π).extend hDE, hOwn⟩
    · by_cases hi0 : i.val = 0
      · exact (hRoot hi0).extend hDE
      · exact ((hRD.extend hDE).2.2 (by dsimp [i] at hi0; omega)))
  have hcost : (C.states i).length * (4 * (C.charged i - 1) + 1) +
      (if i.val = 0 then (C.states i).length else 0) +
      (C.children i).length * (C.states i).length +
      (C.owned i).length * (C.states i).length ≤
      6 * C.charged i * (C.states i).length := by
    have hlen : (C.owned i).length + (C.children i).length + 1 ≤ C.charged i := by
      simpa [nodeWires, List.length_append, List.length_map, Nat.add_comm] using
        C.nodeWires_length_le i (fun _ => one)
    have hpos : 1 ≤ C.charged i := by dsimp [Ctx.charged]; omega
    have hite : (if i.val = 0 then (C.states i).length else 0) ≤ (C.states i).length := by
      split <;> omega
    calc
      (C.states i).length * (4 * (C.charged i - 1) + 1) +
          (if i.val = 0 then (C.states i).length else 0) +
          (C.children i).length * (C.states i).length +
          (C.owned i).length * (C.states i).length
          ≤ (C.states i).length * (4 * (C.charged i - 1) + 1) + (C.states i).length +
            ((C.children i).length + (C.owned i).length) * (C.states i).length := by
        nlinarith
      _ ≤ (C.states i).length * (4 * (C.charged i - 1) + 2) +
          (C.charged i - 1) * (C.states i).length := by
        have hch : (C.children i).length + (C.owned i).length ≤ C.charged i - 1 := by omega
        have := Nat.mul_le_mul_right (C.states i).length hch
        nlinarith
      _ ≤ 6 * C.charged i * (C.states i).length := by
        have h1 : 4 * (C.charged i - 1) + 2 + (C.charged i - 1) ≤ 6 * C.charged i := by omega
        calc
          (C.states i).length * (4 * (C.charged i - 1) + 2) +
              (C.charged i - 1) * (C.states i).length
              = (4 * (C.charged i - 1) + 2 + (C.charged i - 1)) * (C.states i).length := by ring
          _ ≤ (6 * C.charged i) * (C.states i).length := Nat.mul_le_mul_right _ h1
          _ = 6 * C.charged i * (C.states i).length := by ring
  exact h4.weaken hcost (fun D hD => hD)

theorem buildDown (C : Ctx) (B : Bank (9 * C.m)) (hUp : UpReady C C.t B) :
    B.Grow (∑ i : Fin C.t, 6 * C.charged i * (C.states i).length) (DownReady C C.t) := by
  have haux : ∀ k ≤ C.t,
      B.Grow ((List.range k).map (fun m =>
        if hm : m < C.t then
          let i : Fin C.t := ⟨m, hm⟩
          6 * C.charged i * (C.states i).length
        else 0)).sum (DownReady C k) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨B, Bank.Ext.refl _, by simp,
        ⟨hUp, fun i hi => False.elim (by omega), fun h => False.elim (by omega)⟩⟩
    | succ k ih =>
      intro hk
      have hk_lt : k < C.t := hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hstep := hprev.bind (fun D _ hRD => buildDownNode C D k hk_lt hRD)
      refine hstep.weaken ?_ (fun D hD => hD)
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, dif_pos hk_lt]
      exact le_rfl
  refine (haux C.t le_rfl).weaken ?_ (fun D hD => hD)
  rw [list_range_sum_eq, ← Fin.sum_univ_eq_sum_range]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k _
  exact dif_pos k.isLt

theorem filter_univ_card_eq {α : Type*} (f1 f2 : Fintype α) (p : α → Prop)
    (d1 : DecidablePred p) (d2 : DecidablePred p) :
    (@Finset.filter α p d1 (@Finset.univ α f1)).card =
    (@Finset.filter α p d2 (@Finset.univ α f2)).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem image_card_congr {α β : Type*} (d1 d2 : DecidableEq β) (s : Finset α) (f : α → β) :
    (@Finset.image α β d1 f s).card = (@Finset.image α β d2 f s).card := by
  congr 1
  ext y
  simp only [Finset.mem_image]

theorem comp_card_congr {V : Type*} (d1 d2 : DecidableEq (Finset V))
    (p : V → V → Prop) (dp1 dp2 : ∀ i, DecidablePred (p i)) (S : Finset V) :
    (@Finset.image V (Finset V) d1 (fun i => @Finset.filter V (p i) (dp1 i) S) S).card =
    (@Finset.image V (Finset V) d2 (fun i => @Finset.filter V (p i) (dp2 i) S) S).card := by
  congr 1
  ext A
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_⟩
    ext j
    simp only [Finset.mem_filter]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_⟩
    ext j
    simp only [Finset.mem_filter]

theorem powerset_filter_sum_congr {α β : Type*} [AddCommMonoid β] (s : Finset α) (p : α → Prop)
    (d1 d2 : DecidablePred p) (f1 f2 : Finset α → β)
    (hf : ∀ F, f1 F = f2 F) :
    (@Finset.filter α p d1 s).powerset.sum f1 = (@Finset.filter α p d2 s).powerset.sum f2 := by
  have hs : @Finset.filter α p d1 s = @Finset.filter α p d2 s := by
    ext x; simp only [Finset.mem_filter]
  rw [hs]
  exact Finset.sum_congr rfl (fun F _ => hf F)

theorem main (C : Ctx) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let V := Fin C.n
    let E := Fin C.m
    let links := fun (F : Finset E) (i j : V) => ∃ e ∈ F, C.u e = i ∧ C.v e = j
    let inside := fun (S : Finset V) => C.K.filter (fun e => C.u e ∈ S ∧ C.v e ∈ S)
    let comp := fun (S : Finset V) (F : Finset E) =>
      (S.image (fun i => S.filter (fun j => Relation.EqvGen (links F) i j))).card
    let consistent := fun (F : Finset E) => ∃ z : V → Q,
      ∀ e ∈ F, z (C.u e) - z (C.v e) = sign (C.h (C.v e)) * C.shift e
    let count := fun (S : Finset V) =>
      (2 : Int) ^ ((S.image C.tag).card - 1) * (inside S).powerset.sum (fun F =>
        if consistent F then (-1 : Int) ^ F.card * 3 ^ (comp S F - 1) else 0)
    let proper := fun (x : Fin (9 * C.m) → Bool) (skip : Option E) (c : V → Q → Q) =>
      (∀ i : V, Function.Injective (c i)) ∧
      (∀ e ∈ C.K, ∀ j : Q, c (C.u e) j ≠ c (C.v e) (C.shift e + sign (C.flip e) * j)) ∧
      ∀ (e : E) (j k : Q), some e ≠ skip → c (C.u e) j = c (C.v e) k →
        (List.ofFn x).getD (9 * e.val + 3 * j.val + k.val) false = true
    let charged := fun (i : Fin C.t) =>
      1 + ((Finset.univ : Finset (Fin C.t)).filter (fun j =>
        i ≠ j ∧ (C.par i = j ∨ C.par j = i))).card +
      ((Finset.univ : Finset E).filter (fun e => C.owner e = i)).card
    ∃ (Circ : PEqualNP.CircuitLowerBounds.Circuit) (wire : E → Equiv.Perm Q → Nat),
      PEqualNP.MetaComplexity.Monotone2 Circ ∧
      (∀ i : Fin Circ.gates.length, ∀ w ∈ (Circ.gates.get i).inputs, w < 9 * C.m + i.val) ∧
      (∀ e p, wire e p < 9 * C.m + Circ.size) ∧
      Circ.size ≤ 64 * (1 + C.m + ∑ i : Fin C.t, charged i * (count (C.bag i)).toNat) ∧
      ∀ x : Fin (9 * C.m) → Bool,
        (Circ.eval (List.ofFn x) = true ↔ ∃ c : V → Q → Q, proper x none c) ∧
        ∀ (e : E) (p : Equiv.Perm Q),
          ((Circ.wires (List.ofFn x)).getD (wire e p) false = true ↔
            ∃ c : V → Q → Q, proper x (some e) c ∧ ∀ j : Q, c (C.u e) j = c (C.v e) (p j)) := by
  intro V E links inside comp consistent count proper charged
  have hbuild := ((buildBase C).bind (fun D _ hBase => buildUp C D hBase)).bind
    (fun D _ hUp => buildDown C D hUp)
  obtain ⟨D, _, hDsize, hDown⟩ := hbuild
  have hRoot : D.Wire C.rootFn := hDown.2.2 C.htpos
  have hEdge : ∀ (e : Fin C.m) (p : Equiv.Perm Q), D.Wire (C.edgePermFn e p) := by
    intro e p
    exact (hDown.2.1 (C.owner e) (C.owner e).isLt).2 e ((C.mem_owned_iff (C.owner e) e).mpr rfl) p
  let outWire := Classical.choose hRoot
  have houtSpec := Classical.choose_spec hRoot
  let wire : Fin C.m → Equiv.Perm Q → Nat := fun e p => Classical.choose (hEdge e p)
  have hwireSpec : ∀ e p, wire e p < 9 * C.m + D.gates.length ∧
      ∀ x : Fin (9 * C.m) → Bool, D.val (wire e p) x = C.edgePermFn e p x :=
    fun e p => Classical.choose_spec (hEdge e p)
  let Circ : PEqualNP.CircuitLowerBounds.Circuit := ⟨D.gates, outWire⟩
  refine ⟨Circ, wire, D.mono, (fun i => D.back i.val i.isLt), fun e p => (hwireSpec e p).1, ?_, ?_⟩
  · have hstates : ∀ i : Fin C.t, (C.states i).length = (count (C.bag i)).toNat := by
      intro i
      unfold Ctx.states
      rw [Finset.length_toList]
      have hcard := kept_card_eq C.u C.v C.K C.flip C.shift C.tag C.h C.ht C.hh (C.bag i)
      dsimp only at hcard
      refine Eq.trans (filter_univ_card_eq _ _ _ _ _) (Eq.trans hcard (congrArg Int.toNat ?_))
      dsimp only [count, consistent, inside, comp, Inside, Comp, Links, links]
      refine congrArg₂ (· * ·)
        (congrArg (fun k : Nat => (2 : Int) ^ (k - 1)) (image_card_congr _ _ (C.bag i) C.tag)) ?_
      apply powerset_filter_sum_congr
      intro F
      by_cases hF : ∃ z : Fin C.n → Q, ∀ e ∈ F, z (C.u e) - z (C.v e) = sign (C.h (C.v e)) * C.shift e
      · rw [if_pos hF, if_pos hF]
        refine congrArg (fun c : Nat => (-1 : Int) ^ F.card * 3 ^ (c - 1)) ?_
        exact comp_card_congr _ _ _ _ _ (C.bag i)
      · rw [if_neg hF, if_neg hF]
    have hch : ∀ i : Fin C.t, C.charged i = charged i := by
      intro i
      dsimp only [Ctx.charged, charged]
      exact congrArg₂ (· + ·)
        (congrArg (1 + ·) (filter_univ_card_eq _ _ _ _ _))
        (filter_univ_card_eq _ _ _ _ _)
    have hsum_eq : ∑ i : Fin C.t, C.charged i * (C.states i).length =
        ∑ i : Fin C.t, charged i * (count (C.bag i)).toNat := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hch i, hstates i]
    have hsum_mul : ∑ i : Fin C.t, 6 * C.charged i * (C.states i).length =
        6 * ∑ i : Fin C.t, C.charged i * (C.states i).length := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hlen_empty : (Bank.empty (9 * C.m)).gates.length = 0 := rfl
    change D.gates.length ≤ 64 * (1 + C.m + ∑ i : Fin C.t, charged i * (count (C.bag i)).toNat)
    rw [hlen_empty, Nat.zero_add, hsum_mul, hsum_eq] at hDsize
    omega
  · intro x
    refine ⟨?_, ?_⟩
    · have heval : Circ.eval (List.ofFn x) = D.val outWire x := rfl
      rw [heval, houtSpec.2 x, C.rootFn_iff]
      rfl
    · intro e p
      have hw : (Circ.wires (List.ofFn x)).getD (wire e p) false = D.val (wire e p) x := rfl
      rw [hw, (hwireSpec e p).2 x, C.edgePermFn_iff]
      rfl

end PEqualNP.Outside.L_lib_3133

theorem PEqualNP.Outside.L_lib_3133 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m : Nat,
  let V := Fin n
  let E := Fin m
  let Q := ZMod 3
  let sign := fun (s : Bool) => if s then (-1 : Q) else 1
  ∀ (u v : E → V) (K : Finset E) (flip : E → Bool) (shift : E → Q)
    (tag : V → V) (h : V → Bool),
    let links := fun (F : Finset E) (i j : V) => ∃ e ∈ F, u e = i ∧ v e = j
    (∀ i j : V, tag i = tag j ↔ Relation.EqvGen (links K) i j) →
    (∀ e ∈ K, Bool.xor (h (u e)) (h (v e)) = flip e) →
    let inside := fun (S : Finset V) => K.filter (fun e => u e ∈ S ∧ v e ∈ S)
    let comp := fun (S : Finset V) (F : Finset E) =>
      (S.image (fun i => S.filter (fun j => Relation.EqvGen (links F) i j))).card
    let consistent := fun (F : Finset E) => ∃ z : V → Q,
      ∀ e ∈ F, z (u e) - z (v e) = sign (h (v e)) * shift e
    let count := fun (S : Finset V) =>
      (2 : Int) ^ ((S.image tag).card - 1) * (inside S).powerset.sum (fun F =>
        if consistent F then (-1 : Int) ^ F.card * 3 ^ (comp S F - 1) else 0)
    let proper := fun (x : Fin (9 * m) → Bool) (skip : Option E) (c : V → Q → Q) =>
      (∀ i : V, Function.Injective (c i)) ∧
      (∀ e ∈ K, ∀ j : Q, c (u e) j ≠ c (v e) (shift e + sign (flip e) * j)) ∧
      ∀ (e : E) (j k : Q), some e ≠ skip → c (u e) j = c (v e) k →
        (List.ofFn x).getD (9 * e.val + 3 * j.val + k.val) false = true
    ∀ (t : Nat) (par : Fin t → Fin t) (bag : Fin t → Finset V) (owner : E → Fin t),
      0 < t → (∀ i, (i.val = 0 ∧ par i = i) ∨ par i < i) →
      (∀ v₀ : V, ∃ j, v₀ ∈ bag j ∧ ∀ i, v₀ ∈ bag i →
        j ≤ i ∧ (i ≠ j → v₀ ∈ bag (par i))) →
      (∀ e : E, u e ∈ bag (owner e) ∧ v e ∈ bag (owner e)) →
      let charged := fun (i : Fin t) =>
        1 + ((Finset.univ : Finset (Fin t)).filter (fun j =>
          i ≠ j ∧ (par i = j ∨ par j = i))).card +
        ((Finset.univ : Finset E).filter (fun e => owner e = i)).card
      ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (wire : E → Equiv.Perm Q → Nat),
        PEqualNP.MetaComplexity.Monotone2 C ∧
        (∀ i : Fin C.gates.length, ∀ w ∈ (C.gates.get i).inputs, w < 9 * m + i.val) ∧
        (∀ e p, wire e p < 9 * m + C.size) ∧
        C.size ≤ 64 * (1 + m + ∑ i : Fin t, charged i * (count (bag i)).toNat) ∧
        ∀ x : Fin (9 * m) → Bool,
          (C.eval (List.ofFn x) = true ↔ ∃ c : V → Q → Q, proper x none c) ∧
          ∀ (e : E) (p : Equiv.Perm Q),
            ((C.wires (List.ofFn x)).getD (wire e p) false = true ↔
              ∃ c : V → Q → Q, proper x (some e) c ∧ ∀ j : Q, c (u e) j = c (v e) (p j))) := by
  intro n m V E Q sign u v K flip shift tag h links ht hh inside comp consistent count proper t par bag owner htpos hpar hrip hown charged
  have hsign : ∀ s : Bool, sign s = PEqualNP.Outside.L_lib_3133.sign s := fun s => by
    cases s <;> simp [sign, PEqualNP.Outside.L_lib_3133.sign]
  have hmain := PEqualNP.Outside.L_lib_3133.main
    ⟨n, m, u, v, K, flip, shift, tag, h, ht, hh, t, par, bag, owner, htpos, hpar, hrip, hown⟩
  dsimp only at hmain
  obtain ⟨Circ, wire, hmono, hback, hwire, hsize, hspec⟩ := hmain
  refine ⟨Circ, wire, hmono, hback, hwire, ?_, fun x => ?_⟩
  · refine le_trans hsize (Nat.mul_le_mul_left 64 (Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => ?_)) _))
    dsimp only [charged, count, consistent, comp, inside, links]
    simp only [hsign]
    refine Nat.mul_le_mul (le_of_eq (congrArg₂ (· + ·)
      (congrArg (1 + ·) (PEqualNP.Outside.L_lib_3133.filter_univ_card_eq _ _ _ _ _))
      (PEqualNP.Outside.L_lib_3133.filter_univ_card_eq _ _ _ _ _)))
      (le_of_eq (congrArg Int.toNat ?_))
    refine congrArg₂ (· * ·)
      (congrArg (fun k : Nat => (2 : Int) ^ (k - 1))
        (PEqualNP.Outside.L_lib_3133.image_card_congr _ _ (bag i) tag)) ?_
    apply PEqualNP.Outside.L_lib_3133.powerset_filter_sum_congr
    intro F
    by_cases hF : ∃ z : V → Q, ∀ e ∈ F,
        z (u e) - z (v e) = PEqualNP.Outside.L_lib_3133.sign (h (v e)) * shift e
    · rw [if_pos hF, if_pos hF]
    · rw [if_neg hF, if_neg hF]
  · dsimp only [proper]
    simp only [hsign]
    exact hspec x
