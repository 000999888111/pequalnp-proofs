import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.CongrExclamation

namespace PEqualNP.Outside.L_lib_3132_aux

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

noncomputable def count {α : Type} [Fintype α] (p : α → Prop) : Nat := by
  classical
  exact (Finset.univ.filter p).card

theorem count_filter_eq {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    count p = (Finset.univ.filter p).card := by
  unfold count
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

theorem count_subtype {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    count p = Fintype.card {x // p x} := by
  rw [Fintype.card_subtype]
  exact count_filter_eq p

def Valid {n m : Nat} (S : Finset (Fin n)) (u v : Fin m → Fin n)
    (delta : Fin m → Q) (F : Finset (Fin m)) (z : Fin n → Q) : Prop :=
  GoodOffset S z ∧ ∀ e ∈ F, z (u e) - z (v e) ≠ delta e

end PEqualNP.Outside.L_lib_3132_aux

namespace PEqualNP.Outside.L_lib_3132_aux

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
    [Fintype {x // p x}] : Fintype.card {x // p x} = count p := by
  unfold count
  apply Fintype.card_of_subtype
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem normalCard {n m : Nat} (S : Finset (Fin n)) (tag : Fin n → Fin n)
    (h : Fin n → Bool) (u v : Fin m → Fin n) (K : Finset (Fin m))
    (flip : Fin m → Bool) (shift : Fin m → Q)
    (ht : ∀ i j, tag i = tag j ↔ Relation.EqvGen (Links u v K) i j)
    (hh : ∀ e ∈ K, Bool.xor (h (u e)) (h (v e)) = flip e) :
    count (Kept S tag h u v K flip shift) =
      count (GoodSign S tag h) *
        count (Valid S u v (fun e => sign (h (v e)) * shift e) (Inside S K u v)) := by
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

end PEqualNP.Outside.L_lib_3132_aux

namespace PEqualNP.Outside.L_lib_3132_aux

private theorem signCard_xor_cancel (a b : Bool) :
    Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> rfl

theorem signCard {n : Nat} (S : Finset (Fin n)) (tag : Fin n → Fin n)
    (h : Fin n → Bool) : count (GoodSign S tag h) = 2 ^ ((S.image tag).card - 1) := by
  classical
  have hcount : count (GoodSign S tag h) = Fintype.card {a // GoodSign S tag h a} := by
    rw [Fintype.card_subtype] <;> unfold count <;>
      congr 1 <;> exact Finset.filter_congr_decidable _ _ _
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
    simp [hS, Fintype.card_unit]

end PEqualNP.Outside.L_lib_3132_aux

namespace PEqualNP.Outside.L_lib_3132_aux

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

open scoped Classical in
theorem eqCard {n m : Nat} (S : Finset (Fin n)) (u v : Fin m → Fin n)
    (delta : Fin m → Q) (F : Finset (Fin m)) (hF : ∀ e ∈ F, u e ∈ S ∧ v e ∈ S) :
    (count (fun z => GoodOffset S z ∧ EqSys u v delta F z) : Int) =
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

      have hcount : count p = 3 ^ (Comp S u v F - 1) := by
        calc
          count p = Fintype.card {z // p z} := count_subtype p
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
      rw [count_filter_eq, hfilter] <;> simp [Comp]
  · rw [if_neg hconsistent]
    have hz : count (fun z => GoodOffset S z ∧ EqSys u v delta F z) = 0 := by
      rw [count_filter_eq]
      apply Finset.card_filter_eq_zero_iff.mpr
      exact fun z _ hz => hconsistent ⟨z, hz.2⟩
    simp [hz]

end PEqualNP.Outside.L_lib_3132_aux

namespace PEqualNP.Outside.L_lib_3132_aux

open scoped Classical in
private theorem includeCount_eq_sum {α : Type} [Fintype α] (p : α → Prop) :
    (count p : Int) = Finset.univ.sum (fun x => if p x then 1 else 0) := by
  unfold count
  exact Finset.natCast_card_filter p Finset.univ

theorem includeCard {n m : Nat} (S : Finset (Fin n)) (u v : Fin m → Fin n)
    (delta : Fin m → Q) (F : Finset (Fin m)) :
    (count (Valid S u v delta F) : Int) =
      F.powerset.sum (fun J => (-1 : Int) ^ J.card *
        ((count (fun z => GoodOffset S z ∧ EqSys u v delta J z) : Nat) : Int)) := by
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
    _ = (count (Valid S u v delta F) : Int) := (includeCount_eq_sum _).symm

end PEqualNP.Outside.L_lib_3132_aux

open PEqualNP.Outside.L_lib_3132_aux in
theorem PEqualNP.Outside.L_lib_3132 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
    ∀ S : Finset V,
      let kept := (Finset.univ : Finset (V → Bool × Q)).filter (fun f =>
        (∀ i : V, i ∉ S → f i = (false, 0)) ∧
        (∀ i ∈ S, (∀ j ∈ S, i ≤ j) → f i = (false, 0)) ∧
        (∀ i ∈ S, ∀ j ∈ S, tag i = tag j →
          Bool.xor (f i).1 (h i) = Bool.xor (f j).1 (h j)) ∧
        ∀ e ∈ inside S, ∀ j : Q,
          (f (u e)).2 + sign (f (u e)).1 * j ≠
          (f (v e)).2 + sign (f (v e)).1 * (shift e + sign (flip e) * j))
      (kept.card : Int) = count S) := by
  dsimp only
  intro n m u v K flip shift tag h ht hh S
  classical
  let delta : Fin m → Q := fun e => sign (h (v e)) * shift e
  have hresult :
      (count (Kept S tag h u v K flip shift) : Int) =
        (2 : Int) ^ ((S.image tag).card - 1) * (Inside S K u v).powerset.sum (fun J =>
          if ∃ z, EqSys u v delta J z then (-1 : Int) ^ J.card * 3 ^ (Comp S u v J - 1)
          else 0) := by
    have hnormal := congrArg (fun c : Nat => (c : Int))
      (normalCard S tag h u v K flip shift ht hh)
    calc
      _ = (2 : Int) ^ ((S.image tag).card - 1) *
          (count (Valid S u v delta (Inside S K u v)) : Int) := by
        simpa only [signCard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hnormal
      _ = _ := by
        rw [includeCard S u v delta (Inside S K u v)]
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
        · simp only [if_pos hC]
        · simp only [if_neg hC, mul_zero]

  dsimp only [count, Kept, Inside, Comp, Links, EqSys, delta, sign] at hresult
  convert hresult using 1 <;> congr!
  · rename_i f
    simp only [Kept, Inside, Finset.mem_filter]
    constructor <;> rintro ⟨hOut, hAnchor, hTag, hEdges⟩ <;>
      refine ⟨hOut, hAnchor, hTag, ?_⟩
    all_goals
      intro e he j
      specialize hEdges e he j
      cases hU : (f (u e)).1 <;> cases hV : (f (v e)).1 <;>
        cases hF : flip e <;> simpa [sign, hU, hV, hF] using hEdges
  · funext l r
    split
    · rename_i hTrue
      refine (if_pos ?_).symm
      obtain ⟨z, hz⟩ := hTrue
      refine ⟨z, ?_⟩
      intro e he
      specialize hz e he
      cases hb : h (v e) <;> simpa [hb] using hz
    · rename_i hFalse
      refine (if_neg ?_).symm
      intro hTrue
      apply hFalse
      obtain ⟨z, hz⟩ := hTrue
      refine ⟨z, ?_⟩
      intro e he
      specialize hz e he
      cases hb : h (v e) <;> simpa [hb] using hz
