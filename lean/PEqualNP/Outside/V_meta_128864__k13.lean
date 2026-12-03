import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128864__k13_aux
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez, as used in the merged V_meta_127264__k13.lean
   (odinfree). Namespace and row payload changed. Counted-NOT split (ZE, ZcO, ZdE) added. -/
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def ZbZ (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
lemma ZY {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
lemma ZiY {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (ZbZ d) b a := by
  rcases ZY h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, ZbZ, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
lemma ZpW {u d} (h : allowed u d) : allowed u (ZbZ d) ∧ ZbZ (ZbZ d) = d := by
  rcases ZY h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def ZT (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ ZT u target k (insert (bin d a b) U)
lemma ZT.stop {u} {target : Sig} (hp : proper target) : ZT u target 0 {target} := ⟨rfl, hp⟩
lemma ZT.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZT u target k (insert (bin d a b) U)) :
    ZT u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
lemma ZT.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), ZT u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (ZT.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZT u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (ZT.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : ZT u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma Zdl {u target k S} (h : ZT u target k S) : ∀ a ∈ S, proper a := by
  induction h using ZT.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma ZpX {u target k S} (h : ZT u target k S) : S.card ≤ k + 1 := by
  induction h using ZT.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma Zaq (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma ZaE (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma Zai (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma Zau (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
lemma Zan {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
lemma ZbG (a : Sig) : nrm false a = a := rfl
lemma ZtX (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, Zai, Bool.not_true]
lemma ZpY {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
lemma ZiZ (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
lemma Zki (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, Zai, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, ZiZ]
lemma Zcf {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
lemma Zkz {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact Zcf h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
lemma ZaT (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
lemma ZpZ (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply Zan
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ZaT, ha, hb, Zau, Zai, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def ZaJ (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma Zja (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Zan <;> intro i <;>
    simp only [Zau, Zaq, ZaE, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma Zsd : neg zero = one ∧ neg one = zero := by decide
private lemma Zcx {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma Zkj {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := Zja a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := Zja b
  by_cases he : a = b
  · subst b
    left
    rcases ZY hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases Zcx ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases ZY hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases ZY hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases Zcx hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases ZY hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases ZY hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
lemma Zdm (a : Sig) : nrm true a ≠ one := by
  intro h
  have := ZtX a
  rw [h, ZaE] at this
  exact Bool.noConfusion this
lemma Zht {u w a b} (d : Bool) (ha : ZaJ u w a) (hb : ZaJ u w b) :
    ZaJ u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := Zkj (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold ZaJ
    simp only [ZbG] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := ZpZ d a b
    unfold ZaJ
    rw [eq]
    exact Zkj e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨Zdm a, Zdm b⟩)
lemma ZaV {u w} {v : Sig} (h : v = zero ∨ v = one) : ZaJ u w v := by
  refine Or.inr fun hp => ?_
  have := Zkz hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma ZcP {u} (w : List Sig) (i : Nat) : ZaJ u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact ZaV (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
lemma Zse {w a} (h : ZaJ true w a) : ZaJ true w (neg a) := by
  unfold ZaJ
  rwa [Zki]
def ZK (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma Zsf (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ZK g = false) :
    ZaJ u (w.map (nrm u)) (gv w g) ∨ (ZK g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : ZaJ u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply Zan
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ZaT, ZaE, Bool.and_true]; simp only [ite_true, ZaT, Zaq, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (ZaV (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (ZcP w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact Zht d (ZcP w i) (ZcP w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact ZaV (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, Zsd]))
    | cons i l => exact Zse (ZcP w i)
private lemma Zqa {u target} {w : List Sig} {z : Sig} {k S c} (h : ZT u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ ZT u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := Zdl h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : ZT u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, ZT.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma Zqb (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (Zaq _).symm
  | some a => rfl
private lemma ZtY (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, Zqb]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact ZaE _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [ZaT]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact Zaq _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [ZaT]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [Zai, Zaq]
    | cons a l => exact Zai _ _
private lemma Zjb (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, ZtY i g w (hg g (List.mem_cons_self ..))]
abbrev Zv (R : Type) := R → Bool
def inv {R} (a : Zv R) : Zv R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Zv R) : Zv R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Zv R) : Zv R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Zz {R} (a : Zv R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Zv R) : Nat := by
  classical exact if Zz a then 1 else 0
noncomputable def mass {R} (xs : List (Zv R)) : Nat := (xs.map cost).sum
def Zn {R} (u : Bool) (pool : List (Zv R)) (v : Zv R) : Prop :=
  v ∈ pool ∨ Zz v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Zv R)) := ∀ a ∈ xs, Zn u pool a
def ZD {R} (u : Bool) (roots : List (Zv R)) : Nat → List (Zv R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Zv R)) (a b : Zv R), ZD u roots p bank ∧ Zn u bank a ∧
      Zn u bank b ∧ c = combine op a b :: bank
lemma ZD.start {R u} {roots : List (Zv R)} : ZD u roots 0 roots := rfl
lemma ZD.two {R u} {roots : List (Zv R)} {p bank a b} (op : Bool) (h : ZD u roots p bank)
    (ha : Zn u bank a) (hb : Zn u bank b) : ZD u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
lemma ZD.ind {R u} {roots : List (Zv R)} {motive : ∀ p bank, ZD u roots p bank → Prop}
    (start : motive 0 roots ZD.start)
    (two : ∀ {p bank a b} (op : Bool) (h : ZD u roots p bank) (ha : Zn u bank a)
      (hb : Zn u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (ZD.two op h ha hb))
    {p bank} (h : ZD u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Zv R) : Nat → List (Zv R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Zv R) (rest : List (Zv R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
lemma Run.stop {R u} {goal : Zv R} : Run u goal 0 [goal] := List.Perm.refl _
lemma Run.perm {R u} {goal : Zv R} {s : Nat} {xs zs : List (Zv R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
lemma Run.two {R u} {goal : Zv R} {s : Nat} {a b : Zv R} {rest : List (Zv R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
lemma Run.ind {R u} {goal : Zv R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
lemma Zbk {R} (a : Zv R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
lemma Zhu {R} (a : Zv R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
lemma Zaz {R} {a : Zv R} (h : Zz a) : Zz (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma ZaR {R} (a : Zv R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
lemma Zdt {R} (a : Zv R) : cost (inv a) = cost a := by
  have : Zz (inv a) ↔ Zz a := ⟨fun h => ZaR a ▸ Zaz h, Zaz⟩
  by_cases h : Zz a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Zz (inv a) from fun x => h (this.mp x), ite_false]
lemma ZaU {R u} {bank : List (Zv R)} {a} (hu : u = true) (h : Zn u bank a) : Zn u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (ZaR a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (Zaz h))
  · exact Or.inl h
lemma Ziq {R} {a b : Zv R} (op) (h : Zz a) (g : Zz b) : Zz (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
lemma Zir {R u} (op) {a b : Zv R} {bank}
    (h : Zz a ∨ Zz b) (ha : Zn u bank a) (hb : Zn u bank b) : Zn u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
lemma ZaF {R u} {bank v} (w : Zv R) (h : Zn u bank v) : Zn u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
lemma ZkA {R u} (roots : List (Zv R)) {p bank a b} (op) (hp : ZD u roots p bank)
    (ha : Zn u bank a) (hb : Zn u bank b) :
    ∃ q next, ZD u roots q next ∧ Zn u next (combine op a b) ∧
      (∀ v, Zn u bank v → Zn u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Zz a ∨ Zz b
  · refine ⟨p, bank, hp, Zir op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Zz a <;> by_cases cb : Zz b
    · simp only [cost, ca, cb, Ziq op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Zz a := fun h => c (Or.inl h)
    have cb : ¬Zz b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ZD.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => ZaF _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
lemma ZdF {R u} {bank : List (Zv R)} {d a b} (hd : allowed u d) (ha : Zn u bank a) (hb : Zn u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Zn u bank x ∧ Zn u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases ZY hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, ZaU hu hb, rfl, Zdt b⟩
  · exact ⟨false, inv a, b, rfl, ZaU hu ha, hb, Zdt a, rfl⟩
lemma Zdn {R u} (roots : List (Zv R)) {p bank a b} (d) (hd : allowed u d) (hp : ZD u roots p bank)
    (ha : Zn u bank a) (hb : Zn u bank b) :
    ∃ q next, ZD u roots q next ∧ Zn u next (comb d a b) ∧
      (∀ v, Zn u bank v → Zn u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := ZdF hd ha hb
  rw [e, ← cx, ← cy]
  exact ZkA roots op hp hx hy
lemma ZaA {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
lemma contraction {R u} {goal : Zv R} (nc : ¬Zz goal) {s ws}
    (h : Run u goal s ws) (roots : List (Zv R)) {p bank}
    (hp : ZD u roots p bank) (hs : supply u bank ws) :
    ∃ q next, ZD u roots q next ∧ Zn u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := Zdn roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases ZaA hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (ZaA hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := Zhu a (kept kb b rest) ka
    have hlen' := Zhu b rest kb
    rw [Zbk] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [Zbk, Zbk]
    omega
def observe (a : Sig) : Zv Row := fun r => bit r a
def table (f : Zv Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
lemma ZaB (f : Zv Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma Zbn (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact ZaB (observe v) ⟨j, hj⟩
lemma Zis (f : Zv Row) : observe (table f) = f := by funext r; exact ZaB f r
lemma Zkk (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact Zai _ _
lemma Zgu (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, Zau, comb]; split_ifs <;> rfl
lemma Zcg {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
lemma ZaG {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
lemma ZaS (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma ZaK (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
lemma Zsg {u} {T : Sig} {k S} (h : ZT u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using ZT.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := ZaG kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := ZaG ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [ZaS, ZaS, er]
      exact ZaK a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, Zcg, Zcg, Zgu] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
lemma Zqc (f : Zv Row) : table (inv f) = neg (table f) := by
  rw [← Zbn (neg (table f)), Zkk, Zis]
lemma Zkd (d : Bool) (f g : Zv Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply Zan; intro r; rw [ZaB, ZaT, ZaB, ZaB]; cases d <;> rfl
lemma Zbo {u} {bank : List (Zv Row)} {a} (h : Zn u bank a) :
    ZaJ u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply ZaV
    cases b
    · exact Or.inl (Zan fun i => (ZaB _ i).trans (Zaq i).symm)
    · exact Or.inr (Zan fun i => (ZaB _ i).trans (ZaE i).symm)
  · have := Zqc a
    refine Or.inl ?_
    rw [← Zki, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
lemma Zgv {u} {roots : List (Zv Row)} {p bank}
    (h : ZD u roots p bank) {T k S} (run : ZT u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ ZT u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using ZD.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, Zkd] at sub
    have rep := Zht d (Zbo ha) (Zbo hb)
    obtain ⟨k', S', hk, run', sub'⟩ := Zqa (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def Zad (a : Sig) : Bool := !(bit 0 a)
lemma ZtZ {u} {w : List Sig} (h : w.all Zad = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact ZpY (by have hw := List.all_eq_true.mp h a ha; simp only [Zad, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
lemma ZkB {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : Zad T = true) (nR : roots.all Zad = true)
    (h : ZD u (roots.map observe) p bank) (hit : Zn u bank (observe T)) :
    ∃ k S, k ≤ p ∧ ZT u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := Zbo hit
  rw [Zbn] at hm
  unfold ZaJ at hm
  rw [ZpY (by simp only [Zad, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := Zgv h (ZT.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, Zbn, List.map_id']
  rw [e, ZtZ nR] at hs
  exact hs
lemma Zba {u T k S} (h : ZT u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using ZT.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [Zau, Zau, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
lemma Zjc {u T k S} (h : ZT u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := Zba h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
lemma Zcy {u T k S} (h : ZT u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using ZT.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [Zau] at hp hn
      subst none
      rcases ZY hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Ztr (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ZD u (roots.map observe) p bank → Zn u bank (observe T) → L ≤ p
def ZB (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬ZT u T k S
def ZcA (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
lemma Zdu {u roots T L} (hp : proper T) (nT : Zad T = true) (nR : roots.all Zad = true)
    (essential : ∀ a ∈ roots, ZcA T roots a)
    (noRun : ZB u T L roots.toFinset) : Ztr u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := ZkB hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact Zjc run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
lemma Zbb {v : Sig} (hv : proper v) : ¬Zz (observe v) := by
  rintro ⟨b, h⟩
  have hr : ZaJ false [] v := by
    apply ZaV
    cases b
    · exact Or.inl (Zan fun i => (congrFun h i).trans (Zaq i).symm)
    · exact Or.inr (Zan fun i => (congrFun h i).trans (ZaE i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
lemma Zqd (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
lemma ZkC (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def ZcB (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
lemma ZC (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
lemma ZQ (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
lemma Zal (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
lemma ZaW (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
lemma nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
lemma ZaL (w p : Nat) : ZcB w (Nat.pow 2 p) = w.testBit p := by
  unfold ZcB
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [ZQ, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [ZQ, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
lemma Zgw (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply Zan; intro r; rw [Zau, ZC, ZC, ZC]
  by_cases h0 : o = 0
  · subst h0; exact ZQ a b _
  by_cases h1 : o = 1
  · subst h1; exact Zal a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [ZaW, ZQ]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [ZaW, ZQ]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
lemma Zsh (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
lemma Zqe : W full = one := by
  apply Zan; intro r; rw [ZC, ZaE]; revert r; decide +kernel
lemma ZcQ {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def Zaf (R : List Nat) : List Sig := R.map fun i => W (xN i)
def ZS (u : Bool) (R : List Nat) (T L : Nat) : Prop := Ztr u (Zaf R) (W T) L
def Zx (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (Zaf R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev ZAl (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ Zad (W T) = true ∧ (Zaf R).Nodup ∧ (Zaf R).all Zad = true ∧
  (∀ a ∈ Zaf R, ZcA (W T) (Zaf R) a) ∧ proper (W T)
lemma ZbH {T R E} (h : Zx T R E = true) : ZAl T R := by
  simp only [Zx, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ Zaf R, ZcA (W T) (Zaf R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [ZC, ZC]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [ZC, ZC]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (ZC 0 T).trans h0; simp only [Zad, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (ZC 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [Zad, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, Zaq, Zaq] at hd; exact hd rfl
      · intro hh; rw [hh, ZaE, ZaE] at hd; exact hd rfl
lemma ZAm {u T R E K} (hB : Zx T R E = true) (h : ZB u (W T) K (Zaf R).toFinset) :
    ZS u R T (K + 1) := by
  have b := ZbH hB
  exact Zdu b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
lemma Zbr : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def Zaj (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma Zbl {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
lemma Zqf {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (Zaj ws a b d ka kb).length ≤ cap →
      ZB u T (cap - 1) (Zaj ws a b d ka kb).toFinset) :
    ZB u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using ZT.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := Zdl tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, Zbl (hn.erase _) b, Zbl hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [ZaS, ZaS, er, he, her]
      exact ZaK a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := ZaG kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (Zaj ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ZaG ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (Zaj ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := ZpX tail
    have len : (Zaj ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Zch (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def Zab (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def ZO (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def Zaa (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
lemma Zci (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zaa rest a b z ka kb).map W).toFinset = (Zab rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [Zaa, Zab, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
lemma ZdG (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (Zaa rest a b z ka kb).length = (Zab rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [Zaa, Zab, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
lemma ZkD {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ Zaa rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [Zaa, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
lemma Zhv {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (Zab rest a b z ka kb).Nodup) :
    ((Zaa rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((Zaa rest a b z ka kb).map W).toFinset.card = (Zab rest a b z ka kb).length := by
    rw [Zci, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, ZdG]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
lemma Zbz : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (Zbz h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
lemma Zjd {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
lemma Zhw {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := Zjd h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => ZcQ (h2 x hx) (h2 y hy) e⟩
def Zq (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ZB u (W T) k (s.map W).toFinset
lemma Zr (u T k) : Zq u T k [] := fun _ h => by cases h
private lemma Zav {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || ZO z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || ZO z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact Zqe))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
lemma Zt {u R T E K W'} (hB : Zx T R E = true) (hI : Zq u T K W')
    (h : W'.contains (R.map xN) = true) : ZS u R T (K + 1) := by
  apply ZAm hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [Zaf, List.map_map, Function.comp_def] using this
def Zm {R S : Type} (rows : S → R) (a : Zv R) : Zv S := fun r => a (rows r)
lemma Zit {R S : Type} (rows : S → R) (k : Bool) (a : Zv R) (ws) :
    (kept k a ws).map (Zm rows) = kept k (Zm rows a) (ws.map (Zm rows)) := by cases k <;> rfl
lemma Zbp {R S : Type} (rows : S → R) (d) (a b : Zv R) :
    Zm rows (comb d a b) = comb d (Zm rows a) (Zm rows b) := by unfold comb; split_ifs <;> rfl
lemma Zje {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (Zm rows goal) s (ws.map (Zm rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, Zit, Zbp] at ih ⊢; exact Run.two op hd ka kb ih
lemma ZdH {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Zz (Zm rows goal)) {roots : List (Zv S)} {p bank L}
    (hp : ZD u roots p bank) (hs : supply u bank (ws.map (Zm rows)))
    (hl : ∀ q bs, ZD u roots q bs → Zn u bs (Zm rows goal) → L ≤ q) :
    L + mass (ws.map (Zm rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (Zje rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev ZG := Nat × Nat × List Nat × Bool
def Zd (u : Bool) (R : List Nat) (T : Nat) (s : ZG) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ Zaf R, Zn u (roots.map observe) (Zm f (observe a))) ∧
    ¬Zz (Zm f (observe (W T))) ∧
    ∀ p bank, ZD u (roots.map observe) p bank → Zn u bank (Zm f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def ZdI : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && ZdI xs
lemma Zqg {l : List Nat} (h : ZdI l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [ZdI, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def Zbs : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => Zbs vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
lemma Zcj (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
lemma Zsi (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    Zbs vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
lemma ZbA (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (Zbs vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [Zbs, ih _ _ hni, Zal, Zcj, decide_eq_false hne, Bool.and_false, Bool.or_false]
lemma Zjf (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (Zbs vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [Zbs, List.getElem_cons_zero]
      rw [ZbA vs _ _ v hv_not, Zal, Zcj, hw v (List.mem_cons_self ..), ZkC, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [Zbs, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [Zal, Zcj, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def Zjg (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  ZdI vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := Zbs vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
lemma Zo {u R T E R' E' G d L vs w flip} (_hB : Zx T R E = true) (hB' : Zx G R' E' = true)
    (hL : ZS u R' G L) (h : Zjg u R T R' G d vs w flip = true) : Zd u R T (d, L, vs, flip) := by
  have b' := ZbH hB'
  simp only [Zjg, Zqd, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := Zqg hnd
  let f : Row → Row := fun r => ⟨Zbs vs w r.val, Zsi vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := ZC _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ Zaf R, Zn u ((Zaf R').map observe) (Zm f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : Zm f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, ZC, Zbr ⟨vs[j], hi6⟩ (f r), Zbr ⟨j, hj6⟩ r]
        exact Zjf vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : Zm f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, Zbr ⟨i, hi6⟩ (f r)]
        exact ZbA vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, Zaf R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : Zm f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZC]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact Zbb b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zm f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZC]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => Zbb b'.2.2.2.2.2 (by rw [← ZaR (observe (W G))]; exact Zaz hc)
  · cases flip
    · have obs : Zm f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZC]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zm f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZC]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := ZaU hu ha
      rw [ZaR] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def Zjh (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => Zjh u (bif Zch u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def Zji (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Zv Row := Zm f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Zv Row)) (P : List Nat) : Prop := ∀ v ∈ P, Zn u bank (RF f v)
lemma ZbB (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := ZC _ _
lemma Zgx {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [ZC] at h; rw [ZbB, ZbB]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
lemma Zgy {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [ZbB]; exact Nat.zero_testBit _
lemma Zqh {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
lemma ZxK {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [ZC] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [ZbB, ZbB]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
lemma ZkE {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Zz (RF f v) := by
      rw [← Zgx dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, Zgy]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, Zqh dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
lemma ZAn {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Zn u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← Zgx dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, Zgy]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, Zqh dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, ZxK dom] at e
    have e' := ZaU hu e; rwa [ZaR] at e'
lemma Zqi {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : Zch u o = true) (hr : ZD u roots p bank) (hP : PS u f bank P)
    (ha : Zn u bank (RF f a)) (hb : Zn u bank (RF f b)) :
    ∃ next, ZD u roots (p + 1) next ∧ PS u f next P ∧ Zn u next (RF f (nb o a b)) ∧ ∀ v, Zn u bank v → Zn u next v := by
  obtain ⟨e, he, heq⟩ := Zsh u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [Zgw, heq, Zgu, Zbp]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := ZdF (d := e) he ha hb
  refine ⟨_, ZD.two op hr hx hy, fun v hv => ZaF _ (hP v hv), ?_, fun v hv => ZaF _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
lemma Zkl {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Zn u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, Zgy⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
lemma Zqj {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : ZD u roots p bank)
    (hP : PS u f bank P) : ∃ next, ZD u roots (p + cs.length) next ∧ PS u f next (Zjh u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, ZD u roots (p + 1) next ∧ PS u f next (bif Zch u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : Zch u c.1
      · refine ⟨_, ZD.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => ZaF _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := Zqi c.1 _ _ ho hr hP (Zkl hP c.2.1) (Zkl hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev ZP := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def Zao (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then Zao u d P vs (Nat.add acc 1)
    else if avD u d P m then Zao u d P vs acc
    else none
def ZbI (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def Zgz (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : ZP) : Bool :=
  match Zao u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
lemma ZbC {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Zn u bank (RF f v) :=
  ZAn dom hP (by simpa only [av, avD] using h)
lemma Zbt {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), Zao u d P l acc = some s0 →
      (∀ v ∈ l, Zn u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [Zao, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold Zao at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := Zbt dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ZbC dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := Zbt dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ZbC dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
lemma Zkm {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, Zbk]; exact Nat.add_le_add (ZkE dom v) ih
lemma Zhx {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Zv Row)) :
    ZbI d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [ZbI, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (ZkE dom a) _
lemma Zkn (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zab rest a b z ka kb).map observe).map (Zm f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [Zab, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def ZbW (u : Bool) (_R : List Nat) (T : Nat) (c : ZP) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Zv Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Zz (Zm f (observe (W T))) ∧ ZD u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, ZD u (roots.map observe) p bank → Zn u bank (Zm f (observe (W T))) → c.2.1 ≤ p
lemma Zqk {u R T c k rest a b o ka kb} (hc : ZbW u R T c) (ho : Zch u o = true)
    (nd : (Zab rest a b (nb o a b) ka kb).Nodup)
    (h : Zgz u k rest a b (nb o a b) ka kb c = true) :
    ZB u (W T) k (Zab rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold Zgz at h
  cases hr0 : Zao u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := Zbt dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (ZbI c.1 ka a + ZbI c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = ZbI c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = ZbI c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ZD u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Zn u bank' (RF f (nb o a b)) ∧
        (∀ v, Zn u bank v → Zn u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (ZbI c.1 ka a + ZbI c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := Zqi o a b ho hr hP (ZbC dom hP ha') (ZbC dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, ZbC dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((Zab rest a b (nb o a b) ka kb).map observe).map (Zm f)) := by
      rw [Zkn]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Zn u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact ZbC dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact ZbC dom r2 (hka rfl)
        · exact kb' v hv
    have bound := ZdH f (Zsg run _ nd rfl) nc r1 supp lo
    rw [Zkn, Zbk] at bound
    have m1 := Zhx dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := Zhx dom kb b (rest.map (RF f))
    have m3 := Zkm dom rest
    have m4 := ZkE dom (nb o a b)
    omega
def ZM (u : Bool) (Z : List ZG) (c : Nat × List (Nat × Nat × Nat)) : ZP :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, Zjh u (Zji s.1 s.2.2.1) c.2)
lemma Zw {u R T} {Z : List ZG} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, Zd u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ZM u Z), ZbW u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (Zji (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [Zgx dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := Zqj q.2 (ZD.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [ZM, Nat.zero_add] using b1, b2, lo⟩
def Zbf (_l : List Nat) (v : Nat) : Nat := v
lemma Zql : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (Zbf l a) = W (Zbf l b) → W a = W b := by
  intro l hl a b h
  exact h
def Ziu (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
lemma ZkF {u T k} (l : List Nat) (hT : Ziu T l = true) (s : List Nat)
    (h : ZB u (W T) k ((s.map (Zbf l)).map W).toFinset) : ZB u (W T) k (s.map W).toFinset := by
  rw [show (s.map (Zbf l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def Zy (q : KwD) : KwM := q
def ZkG (_T : Nat) (_q : KwD) : Bool := false
def Zqm (_l : List Nat) (_q : KwM) : Bool := false
lemma Zsj {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : ZkG T q = true) (h : Zqm l (Zy q) = true) : ZB false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
lemma Zcz (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
lemma ZgA (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := Zcz (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
lemma Zbg {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
lemma ZaM (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := ZgA b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
lemma Zdo {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
lemma Zjj {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [ZQ, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
lemma Zdp {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← Zjj hv]
  rw [ZaM, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
lemma Zbc {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def ZU (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (ZU N m) (Nat.pow 2 N))
lemma ZcC (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (ZU N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [ZU, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := ZcC N m x hx
    change x * (1 + ZU N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (ZU N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * ZU N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + ZU N m * x * 2 ^ N < 2 ^ N + ZU N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = ZU N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * ZU N m + 1) * 2 ^ N := by rw [Nat.mul_comm (ZU N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
lemma ZcD (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (ZU N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (ZU N (m + 1)) = 2 ^ N * Nat.mul x (ZU N m) + x := by
      change x * (1 + ZU N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (ZU N m)]
      rw [Nat.mul_comm (ZU N m) x, Nat.mul_comm (x * ZU N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact ZcD N m x hx i' j (by omega) hj
def Zag (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif ZcB w m then blkM else 0) (Nat.mul (Zag blkM pow2N w ms) pow2N)
lemma Zjk (N w : Nat) : ∀ P : List Nat,
    Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, Zag, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := Zjk N w ps
    simp only [List.map_cons, Zag, List.length_cons, Nat.succ_mul, ZaL]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
lemma Zjl (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, Zag, Zal, ZaL]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact Zjl N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def ZN (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif ZcB w m then 1 else 0) (Nat.mul (ZN w ms) 2)
lemma ZbX (w : Nat) : ∀ Q : List Nat, ZN w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, ZN, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := ZbX w qs
    simp only [List.map_cons, ZN, List.length_cons, Nat.pow_succ, ZaL]
    change ((bif w.testBit q then 1 else 0) ||| (ZN w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
lemma Zdq (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (ZN w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, ZN, Zal, ZaL]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (ZN w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (ZN w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show ZN w (qs.map (Nat.pow 2)) * 2 = ZN w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (ZN w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show ZN w (qs.map (Nat.pow 2)) * 2 = ZN w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact Zdq w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
lemma ZgB {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ZB uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := Zbc hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := Zcy run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZC]; exact hpi.2) (by rw [ZC]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [ZC] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := Zba run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZC, ZC, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [ZC, ZC]; exact hw0 x hx
def Zck : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: Zck 15 [x] xs
  | n + 1, acc, x :: xs => Zck n (x :: acc) xs
def Zg (l : List α) : List (List α) := Zck 16 [] l
lemma Zqn {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ Zck k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold Zck at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold Zck at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold Zck at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
lemma Zqo {l b : List α} {x : α} (hb : b ∈ Zg l) (hx : x ∈ b) : x ∈ l := by
  rcases Zqn hb hx with h | h
  · cases h
  · exact h
def Zbu (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
lemma ZcE {l : List α} {i : Nat} {x : α} (h : Zbu (Zg l) i = some x) : x ∈ l := by
  unfold Zbu at h
  cases hb : nth (Zg l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact Zqo (Zbz hb) (Zbz h)
abbrev ZL := List ZP × List KwD × List (List Nat) × List Nat × List Nat
def ZL.cuts (t : ZL) : List ZP := t.1
def ZL.kws (t : ZL) : List KwD := t.2.1
def ZL.perms (t : ZL) : List (List Nat) := t.2.2.1
def ZL.mts (t : ZL) : List Nat := t.2.2.2.1
def ZL.xts (t : ZL) : List Nat := t.2.2.2.2
def ZdJ (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match Zbu cuts i with
    | some c => Zgz u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match Zbu kwms (Nat.sub i n0) with
      | some q => Zqm (Zaa rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), Zbu nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := Zaa rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => ZO w s) else kd.all (fun w => ZO (Zbf l w) s))
    | _, _ => false
def ZR : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match ZR ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def Zbv (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if ZdJ u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def ZZ (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match Zbv u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match Zbv u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match Zbv u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  Zbv u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def ZaC (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZO z0 s then some hs
      else ZZ true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || ZO z1 s then some hs1
      else ZZ true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || ZO z2 s then some hs2
      else ZZ true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || ZO z3 s then some hs3
    else ZZ true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZO z0 s then some hs
      else ZZ false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || ZO z1 s then some hs1
    else ZZ false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def Zdv (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match ZaC u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => Zdv u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def ZgC (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match Zdv u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => ZgC u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def ZxL (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := Zag blkM pow2N w PM
  let vw := Nat.mul (ZN w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def ZkH (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(ZO T s)) then none
  else
    let winfo := s.map (ZxL u blkM pow2N repM allM PM QM)
    ZgC u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (ZR winfo) 0 hs
def ZbJ (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZP)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match ZkH u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => ZbJ u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev ZH (u : Bool) (R : List Nat) (T : Nat) (t : ZL) : Prop :=
  (∀ c ∈ t.cuts, ZbW u R T c) ∧ t.kws.all (ZkG T) = true ∧ t.perms.all (Ziu T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def ZdK (T : Nat) (t : ZL) : Bool :=
  t.kws.all (ZkG T) && t.perms.all (Ziu T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
lemma ZF {u R T t} (hc : ∀ c ∈ t.cuts, ZbW u R T c) (h : ZdK T t = true) : ZH u R T t := by
  simp only [ZdK, Zqd, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
lemma ZkI {u R T t k next o rest a b ja jb i} (ht : ZH u R T t)
    (hn : ∀ s ∈ next, ZB u (W T) k (s.map W).toFinset)
    (ho4 : Zch u o = true) (nk : (Zab rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zaa rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : ZdJ u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zg t.cuts) (Zg (t.kws.map Zy)) t.perms (Zg next) rest a b (nb o a b) ja jb i = true) :
    ZB u (W T) k (Zab rest a b (nb o a b) ja jb).toFinset := by
  unfold ZdJ at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : Zbu (Zg next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ Zaa rest a b (nb o a b) ja jb, ZO (Zbf l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (Zbz hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [Ziu, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← Zci]
          apply ZkF l hsym
          have hsub : (((Zaa rest a b (nb o a b) ja jb).map (Zbf l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((Zaa rest a b (nb o a b) ja jb).map (Zbf l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (Zbf l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, Zql l hlt5 he⟩
            exact hgen _ (Zhv nk)
          have hcard : (s.map W).toFinset.card ≤ (((Zaa rest a b (nb o a b) ja jb).map (Zbf l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (ZcE hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : Zbu (Zg (t.kws.map Zy)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← Zci]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (ZcE hg)
          have hqok : ZkG T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (Zaa rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [ZdG]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [Zab, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact Zsj (Zhv nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : Zbu (Zg t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact Zqk (ht.1 q (ZcE hg)) ho4 nk hi
def ZaX (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ZI (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
lemma ZdL (u : Bool) (P Q : List Nat) : ZI u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
lemma ZW {u P Q m1 m2 l1 l2} (h1 : ZI u P Q m1 l1) (h2 : ZI u P Q m2 l2) :
    ZI u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [Zal, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
lemma ZaD {u P Q x} (hx : ZaX u P Q x) : ZI u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
lemma Zua (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (ZN w (Q.map (Nat.pow 2))) (ZU Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    ZaX u P Q (w, Zag (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (Zag (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (Zag (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (ZN w (Q.map (Nat.pow 2))) (ZU N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := Zjk N w P
  have hvw : vw < 2 ^ (M * N) := ZcC N M (ZN w (Q.map (Nat.pow 2))) (ZbX w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact Zdo
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := Zjl N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [ZcD N M (ZN w (Q.map (Nat.pow 2))) (ZbX w Q) i j hi hj, Zdq w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, Zdp hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, ZQ, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, ZaW, etu, etv']
    simp only [↓reduceIte]
lemma Zhy (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, ZaX u P Q x) →
    ZI u P Q ((ZR ws).headD 0) (ws.map Prod.fst)
  | [], _ => ZdL u P Q
  | x :: xs, hxs => by
    have ih := Zhy u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := ZaD (hxs x (List.mem_cons_self ..))
    unfold ZR
    cases hs : ZR xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [Zal, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact ZW hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using ZW hx ih
lemma ZdM {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ZI u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
lemma ZdN {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ZI u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ Zdo
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [ZQ, Zdp hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [ZaW, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
lemma Zay (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (Zab rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [Zab, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
lemma Zcl {u : Bool} {R : List Nat} {T0 : Nat} {t : ZL} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : ZH u R T0 t) (hn : ∀ sx ∈ next, ZB u (W T0) k (sx.map W).toFinset)
    (ho4 : Zch u o = true) (nk : (Zab (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zaa (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : ZI u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (Zab (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : Zbv u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zg t.cuts) (Zg (t.kws.map Zy)) t.perms (Zg next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    ZB u (W T0) k (Zab (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold Zbv at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : ZdJ u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zg t.cuts) (Zg (t.kws.map Zy)) t.perms (Zg next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact ZkI ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact ZgB ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
lemma Zjm {u : Bool} {R : List Nat} {T0 : Nat} {t : ZL} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : ZH u R T0 t) (hn : ∀ sx ∈ next, ZB u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : ZI u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : ZI u t.mts t.xts kaM [a]) (hkb : ZI u t.mts t.xts kbM [b])
    (hkz : ZI u t.mts t.xts kz [nb o a b])
    (hchk : ZZ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zg t.cuts) (Zg (t.kws.map Zy)) t.perms (Zg next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    ZB u (W T0) k (Zab (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : Zch u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [Zch, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (Zab (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := ZaG jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, ZaG ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases ZaA hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases ZaA h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ Zaa (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases ZkD hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold ZZ at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := Zg t.cuts
  set kwms := Zg (t.kws.map Zy)
  set nx := Zg next
  set m0 := Nat.lor kRest kz
  cases h1 : Zbv u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : Zbv u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : Zbv u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact Zcl ht hn opk nk sub rlen_eq hfit (ZW hkR hkz) (Zay (prefWs ++ bsWs) a b z false false) hchk
        · exact Zcl ht hn opk nk sub rlen_eq hfit (by have h := ZW (ZW hkR hkz) hkb; rwa [List.append_assoc] at h) (Zay (prefWs ++ bsWs) a b z false true) h3
        · exact Zcl ht hn opk nk sub rlen_eq hfit (by have h := ZW (ZW hkR hkz) hka; rwa [List.append_assoc] at h) (Zay (prefWs ++ bsWs) a b z true false) h2
        · exact Zcl ht hn opk nk sub rlen_eq hfit (by have h := ZW (ZW hkR hkz) (ZW hka hkb); rwa [List.append_assoc] at h) (Zay (prefWs ++ bsWs) a b z true true) h1
lemma Zke {u : Bool} {R : List Nat} {T : Nat} {t : ZL} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : ZH u R T t) (hn : ∀ sx ∈ next, ZB u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : ZaX u t.mts t.xts (a, ua, va, kaM)) (hb : ZaX u t.mts t.xts (b, ub, vb, kbM))
    (hkR : ZI u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : ZaC u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zg t.cuts) (Zg (t.kws.map Zy)) t.perms (Zg next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    ZB u (W T) k (Zab (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    Zjm ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (ZaD ha) (ZaD hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold ZaC at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s then some hs
        else ZZ false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zg t.cuts) (Zg (t.kws.map Zy)) t.perms (Zg next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := Zav hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := ZdM (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [ZQ, ZQ, Zal, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ZQ, ZQ]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := Zav hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZO (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := ZdM (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [ZQ, Zal, ZQ, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [Zal, Zal]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s then some hs
        else ZZ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zg t.cuts) (Zg (t.kws.map Zy)) t.perms (Zg next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZO (Nat.lor a b) s then some hs1
          else ZZ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (Zg t.cuts) (Zg (t.kws.map Zy)) t.perms (Zg next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZO (Nat.xor a (Nat.land a b)) s then some hs2
            else ZZ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (Zg t.cuts) (Zg (t.kws.map Zy)) t.perms (Zg next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := Zav hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := ZdN (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [ZQ, ZQ]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := Zav hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZO (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := ZdN (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [Zal, Zal]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := Zav hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZO (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := ZdN (u := true) (z := nb 2 a b) (@Zbg ua ub _ ha.1) (@Zbg va vb _ ha.2.1) (fun i j hi hj => by
              rw [ZaM, ZaM, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [ZaW, ZQ, ZaW, ZQ]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := Zav hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || ZO (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := ZdN (u := true) (z := nb 3 a b) (@Zbg ub ua _ hb.1) (@Zbg vb va _ hb.2.1) (fun i j hi hj => by
              rw [ZaM, ZaM, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [ZaW, ZQ, ZaW, ZQ]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
lemma Zko {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZP)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaX u P Q x) → ZI u P Q prefK prefWs →
    Zdv u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (ZR ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      ZI u P Q kRest (pW ++ bW) ∧
      ZaC u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaX u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, ZaX u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := Zhy u P Q tl htl
      unfold Zdv at hgo
      cases hst : ZR tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZR l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZR; cases ZR tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZR (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZR; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ZI u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := ZW hkP hsf_cov
        cases hpk_eq : ZaC u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : ZI u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZW (ZaD hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : Zdv u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (ZR tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
lemma Zub {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZP)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaX u P Q x) → ZI u P Q prefK prefWs →
    ZgC u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (ZR ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZI u P Q kRest (pW ++ bW) ∧
        ZaC u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZI u P Q kRest (pW ++ bW) ∧
        ZaC u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaX u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, ZaX u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold ZgC at hgo
      cases hst : ZR tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZR l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZR; cases ZR tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZR (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZR; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : Zdv u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : Zdv u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (ZR tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := Zko tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := Zko tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : ZI u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZW (ZaD hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : ZgC u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (ZR tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
lemma ZxM {u R T E t k next s hs hs_out} (hB : Zx T R E = true) (ht : ZH u R T t)
    (hn : ∀ sx ∈ next, ZB u (W T) k (sx.map W).toFinset)
    (h : ZkH u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zg t.cuts) (Zg (t.kws.map Zy)) t.perms (Zg next) s hs = some hs_out) :
    ZB u (W T) (k + 1) (s.map W).toFinset := by
  have b := ZbH hB
  unfold ZkH at h
  dsimp only at h
  cases hpre : asc s && !(ZO T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := Zhw ha
    have lt := (Zjd ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := ZcQ (lt x hx) b.1 e; subst this
      have : ZO x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (ZxL u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (ZU t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, ZaX u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact Zua u t.mts t.xts (lt w hw)
    apply Zqf ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : ZgC u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (Zg t.cuts) (Zg (t.kws.map Zy)) t.perms (Zg next)
        s [] winfo s (ZR winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := Zub winfo s [] 0 hs hs_out hfst.symm hwinfo (ZdL u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        ZaX u t.mts t.xts (p1, u1, v1, k1) → ZaX u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ZI u t.mts t.xts kRest (pW ++ bW) →
        ZaC u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zg t.cuts) (Zg (t.kws.map Zy)) t.perms (Zg next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ZB u (W T) k (Zab (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact Zke ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold Zaj at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (Zgw d a c) fits
      have e : (Zaj (s.map W) (W a) (W c) d ka kb).toFinset = (Zab (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold Zaj Zab; rw [Zgw]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold Zaj at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := ZpW hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [Zgw]; exact (ZiY hd _ _).symm) fits
      have e : (Zaj (s.map W) (W a) (W c) d ka kb).toFinset = (Zab (pW ++ bW) c a (nb (ZbZ d) c a) kb ka).toFinset := by
        unfold Zaj Zab; rw [Zgw, ZiY hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
lemma ZcF {u R T E t k next} (hB : Zx T R E = true) (ht : ZH u R T t)
    (hn : ∀ sx ∈ next, ZB u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    ZbJ u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zg t.cuts) (Zg (t.kws.map Zy)) t.perms (Zg next) Ws hs = true →
    Zq u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold ZbJ at hl
    cases h1 : ZkH u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (Zg t.cuts) (Zg (t.kws.map Zy)) t.perms (Zg next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact ZxM hB ht hn h1
      · exact ZcF hB ht hn ss hs' hl st hst
def Zqp (t : ZL) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ZU t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ZJ (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : ZL)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List ZP)) (kwms : List (List KwM)) : Prop :=
  Zx T R E = true ∧ ZH u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = ZU t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = Zg t.cuts ∧ kwms = Zg (t.kws.map Zy)
lemma ZA {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : Zx T R E = true) (ht : ZH u R T t)
    (hc : Zqp t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    ZJ u R T E t n0 n1 blkM M N pow2N repM allM PM QM (Zg t.cuts) (Zg (t.kws.map Zy)) := by
  simp only [Zqp, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
lemma Zj {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : ZJ u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : Zq u T k next) (hnl : nl = next.length) (hnx : nx = Zg next)
    (h : ZbJ u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    Zq u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact ZcF hB ht hI Wpart hs h
def ZdO (cs : List (List Nat)) (i : Nat) : Nat :=
  match Zbu cs i with | some v => v | none => 0
def Zjn : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: Zjn ws
def ZgD (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => ZgD v n (v :: acc)
def Zbw (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := ZdO pal b
      Zbw pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := ZdO pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        Zbw pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            Zbw pal prev n rest2 (ZgD prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else Zbw pal prev n rest (ZgD prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := ZdO pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            Zbw pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            Zbw pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            Zbw pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            Zbw pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def Zb (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  Zbw pal 0 tokens (Zjn ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ZX : List Sig := Zaf [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (ZX.getD i.val zero)
lemma Zuc : List.ofFn (fun i : Fin 6 => ZX.getD i.val zero) = ZX := rfl
lemma sampled (r : Row) : List.ofFn (sample r) = ZX.map (bit r) := by rw [← Zuc, List.map_ofFn]; rfl
lemma Zqq : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
lemma Zhz (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (ZC r (xN 0)).trans (Zbr 0 r)
  | ⟨1, _⟩ => exact (ZC r (xN 1)).trans (Zbr 1 r)
  | ⟨2, _⟩ => exact (ZC r (xN 2)).trans (Zbr 2 r)
  | ⟨3, _⟩ => exact (ZC r (xN 3)).trans (Zbr 3 r)
  | ⟨4, _⟩ => exact (ZC r (xN 4)).trans (Zbr 4 r)
  | ⟨5, _⟩ => exact (ZC r (xN 5)).trans (Zbr 5 r)
lemma Zqr (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (Zhz r)
  rw [he]; exact Zqq r
lemma Zjo (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [ZC]; simp only [fOf, Zqr]
lemma Zkp (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates ZX).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← Zqb, Zjb _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def Ziv (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
lemma Zjp (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (Ziv b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [Zhz]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
lemma Zkf (x : Fin 6 → Bool) :
    sample (Ziv (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [Zjp]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
lemma Zkg {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates ZX).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates ZX).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← Zkf x]
  change (C.wires (List.ofFn (sample (Ziv (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← Zkp C h C.output (Ziv (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', Zjo]
lemma Zqs (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
lemma ZaH (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact Zqs g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma Zbd (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, ZK g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [ZK, h, Bool.true_eq_false] at this
private lemma ZdP (gs : List Gate) (h : gs.countP ZK = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ ZK g = true ∧
      (∀ x ∈ pre, ZK x = false) ∧ (∀ x ∈ post, ZK x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : ZK g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP ZK = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : ZK x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma ZbK (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma ZbL (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma ZdQ {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma Zbq (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma Zjq (gs : List Gate) :
    gs.countP ZK + gs.countP (fun q => !ZK q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases ZK g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def ZkJ (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
def ZE (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ ZE T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        ZE T n k (m - 1) (insert (neg a) U))
lemma ZE.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, ZE T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
lemma ZE.stop' {T : Sig} (n k m : Nat) (hp : proper T) : ZE T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
lemma ZE.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : ZE T n k m (insert (bin d a b) U)) :
    ZE T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZE.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : ZE T n k m (insert (neg a) U)) : ZE T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZE.mono {T : Sig} : ∀ {n k m S}, ZE T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → ZE T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
lemma ZE.proper_mem {T : Sig} {n k m S} (h : ZE T n k m S) : ∀ x ∈ S, proper x := by
  refine ZE.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
  · intro _ _ hp x hx; rw [Finset.mem_singleton.mp hx]; exact hp
  · intro k m U a b d _ _ ha hb _ _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    · exact ih x (Finset.mem_insert_of_mem hx)
  · intro k m U a _ ha _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact ih x (Finset.mem_insert_of_mem hx)
lemma ZE.size {T : Sig} {n k m S} (h : ZE T n k m S) : S.card ≤ k + 1 := by
  refine ZE.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
  · intro _ _ _; simp only [Finset.card_singleton]; omega
  · intro k m U a b d _ hk _ _ _ hf ih
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
  · intro k m U a _ _ hf ih
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    omega
lemma ZE.diff {T : Sig} {n k m S} (h : ZE T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine ZE.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [Zau, Zau, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [Zai, Zai, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
lemma ZcR {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [Zau] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
lemma ZE.markov {T : Sig} {n k m S} (h : ZE T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine ZE.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (ZcR hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (ZcR hd h12) (ZcR hd h23) (ZcR hd h34)⟩
  · intro k m U a hm0 _ _ ih
    refine ⟨fun hm => absurd hm (by omega), fun hm r1 r2 r3 r4 h12 h23 h34 t1 t2 t3 t4 => ?_⟩
    have m1 : m - 1 = 0 := by omega
    have mono := ih.1 m1
    have sub : ∀ {r s}, LeS (insert a U) r s → ∀ e ∈ U, bit r e = true → bit s e = true :=
      fun hl e he => hl e (Finset.mem_insert_of_mem he)
    have ha := fun {r s : Row} (hl : LeS (insert a U) r s) => hl a (Finset.mem_insert_self _ _)
    cases e2 : bit r2 a
    · have e1 : bit r1 a = false := by
        cases e1 : bit r1 a
        · rfl
        · have := ha h12 e1; rw [e2] at this; exact Bool.noConfusion this
      have l : LeS (insert (neg a) U) r1 r2 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [Zai, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [Zai, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this
noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (Zm f (observe s))
lemma ZaY (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (Zm f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
lemma ZcG (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (Zm f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
lemma Zar (f : Row → Row) (a : Sig) :
    Zm f (observe (neg a)) = inv (Zm f (observe a)) := by
  rw [Zkk]; rfl
lemma ZE.contract {T : Sig} {n k m S} (h : ZE T n k m S) (f : Row → Row)
    (nc : ¬Zz (Zm f (observe T))) :
    ∀ {roots : List (Zv Row)} {p bank}, ZD true roots p bank →
      (∀ s ∈ S, Zn true bank (Zm f (observe s))) →
      ∃ q next, ZD true roots q next ∧ Zn true next (Zm f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine ZE.ind (motive := fun k _ S => ∀ {roots : List (Zv Row)} {p bank}, ZD true roots p bank →
      (∀ s ∈ S, Zn true bank (Zm f (observe s))) →
      ∃ q next, ZD true roots q next ∧ Zn true next (Zm f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := Zdn roots d (Or.inl hd) hp ha hb
    rw [← Zbp, ← Zgu] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Zn true n1 (Zm f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [ZcG f hu] at le2
    have m1 := ZaY f a (insert b U)
    have m2 := ZaY f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Zn true bank (Zm f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [Zar]; exact ZaU rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [ZcG f hu, Zar, Zdt] at le2
    have m1 := ZaY f a U
    exact ⟨q, nx, r2, hT, by omega⟩
def ZaN (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
lemma ZdR {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply Zan; intro r; rw [Zai, ZC, ZC, ZaW]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
lemma ZcS {T Tp : Nat} (h : ZaN T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [ZaN, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, ZdR])
lemma ZhA {T Tp : Nat} (h : ZaN T Tp = true) (f : Row → Row) {bank : List (Zv Row)}
    (ha : Zn true bank (Zm f (observe (W T)))) : Zn true bank (Zm f (observe (W Tp))) := by
  rcases ZcS h with e | e
  · rwa [← e]
  · rw [e, Zar] at ha
    have := ZaU rfl ha; rwa [ZaR] at this
lemma ZxN {T Tp : Nat} (h : ZaN T Tp = true) (f : Row → Row)
    (nc : ¬Zz (Zm f (observe (W Tp)))) : ¬Zz (Zm f (observe (W T))) := by
  rcases ZcS h with e | e
  · rwa [e]
  · rw [e, Zar]; intro hc; exact nc (ZaR (Zm f (observe (W Tp))) ▸ Zaz hc)
def ZbD (k : Nat) (l : List Nat) (c : ZP) : Bool :=
  match Zao true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma ZkK (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
lemma Zsk {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : ZP} (hc : ZbW true R Tp c) (hr : ZaN T Tp = true)
    (nd : (l.map W).Nodup) (h : ZbD k l c = true) : ∀ n m, ¬ZE (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold ZbD at h
  cases hr0 : Zao true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := Zbt dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Zn true bank (Zm f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (ZxN hr f nc) hreach hs
    have hb := lo q nx r2 (ZhA hr f hT)
    rw [ZkK f nd] at le2
    have := Zkm dom l
    omega
def tbP (w r : Nat) : Bool := ZcB w (Nat.pow 2 r)
lemma Zqt (w r : Nat) : tbP w r = w.testBit r := ZaL w r
def ZcT (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma Zjr {T k m p q : Nat} {l : List Nat} (h : ZcT T m p q l = true) :
    ∀ n, ¬ZE (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZcT, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, Zqt] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, tp⟩, tq⟩, hl⟩ := h
  let r : Row := ⟨p, hp⟩
  let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (ZC r T).trans tp
  have ts : bit s (W T) = false := (ZC s T).trans tq
  cases hm : Nat.beq m 0
  · obtain ⟨v, hv, hne⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have c := hl x hx
    simp only [hm, Bool.cond_false, beq_iff_eq] at c
    exact hne (by rw [ZC, ZC]; exact c)
  · have lr : LeS (l.map W).toFinset r s := by
      intro e he hre
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have c := hl x hx
      simp only [hm, Bool.cond_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rw [ZC] at hre ⊢
      rcases c with c | c
      · change x.testBit p = true at hre; rw [c] at hre; exact Bool.noConfusion hre
      · exact c
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def Zca (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
lemma ZhB {T k m c : Nat} {l : List Nat} (h : Zca T m c l = true) :
    ∀ n, ¬ZE (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [Zca, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, Zqt, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, t1⟩, t2⟩, t3⟩, t4⟩, hl⟩ := h
  have l64 : ∀ x, x % 64 < 64 := fun x => Nat.mod_lt _ (by omega)
  let r1 : Row := ⟨c % 64, l64 _⟩
  let r2 : Row := ⟨c / 64 % 64, l64 _⟩
  let r3 : Row := ⟨c / 4096 % 64, l64 _⟩
  let r4 : Row := ⟨c / 262144 % 64, l64 _⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [ZC] at hre ⊢; exact hij x hx hre
  have imp : ∀ {a b : Bool}, (a = false ∨ b = true) → a = true → b = true := by
    intro a b h ha; rcases h with h | h
    · rw [ha] at h; exact Bool.noConfusion h
    · exact h
  exact (run.markov).2 hm r1 r2 r3 r4
    (le r1 r2 fun x hx => imp (hl x hx).1.1) (le r2 r3 fun x hx => imp (hl x hx).1.2) (le r3 r4 fun x hx => imp (hl x hx).2)
    ((ZC _ _).trans t1) ((ZC _ _).trans t2) ((ZC _ _).trans t3) ((ZC _ _).trans t4)
def ZkL (T p q : Nat) : Bool := Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q)
def Ziw (m p q : Nat) (l : List Nat) : Bool :=
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma Zsl {T m p q : Nat} {l : List Nat} (h1 : ZkL T p q = true) (h2 : Ziw m p q l = true) :
    ZcT T m p q l = true := by
  unfold ZcT; unfold ZkL at h1; unfold Ziw at h2; rw [h1, h2]; rfl
def Zjs (T c : Nat) : Bool :=
  tbP T (c % 64) && !(tbP T (c / 64 % 64)) && tbP T (c / 4096 % 64) && !(tbP T (c / 262144 % 64))
def ZdS (m c : Nat) (l : List Nat) : Bool :=
  Nat.ble m 1 && l.all (fun e => (!(tbP e (c % 64)) || tbP e (c / 64 % 64)) && (!(tbP e (c / 64 % 64)) || tbP e (c / 4096 % 64)) &&
    (!(tbP e (c / 4096 % 64)) || tbP e (c / 262144 % 64)))
lemma Zqu {T m c : Nat} {l : List Nat} (h1 : Zjs T c = true) (h2 : ZdS m c l = true) :
    Zca T m c l = true := by
  unfold Zjs at h1; unfold ZdS at h2; unfold Zca
  simp only [Bool.and_eq_true] at h1 h2 ⊢
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  exact ⟨⟨⟨⟨⟨b1, a1⟩, a2⟩, a3⟩, a4⟩, b2⟩
def ZaZ (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: ZaZ w xs
def ZcU (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || ZO z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def ZcV (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif ZO z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def Zbm (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then ZcU s k m a b (ZaZ b (ZaZ a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => ZcV s k m a (ZaZ a s)) else [])
abbrev Zi := List Nat × Nat × Nat
def Zbe (T : Nat) (cuts : List ZP) (D : List Zi) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => ZbD k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => ZO x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then ZcT T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => Zca T m c kid
  | none => false
def ZcW (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then Ziw m (c / 64) (c % 64) kid else ZdS m (c - 4096) kid)
def ZcX (T : Nat) (CP : List Nat) : Bool :=
  CP.all (fun c => bif Nat.blt c 4096 then ZkL T (c / 64) (c % 64) else Zjs T (c - 4096))
def Zap (T : Nat) (cuts : List ZP) (D : List Zi) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || ZcW T CP kid m then Zap T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif Zbe T cuts D CH kid k m h then Zap T cuts D CH CP ks hs' else none
def Zcm (T : Nat) (cuts : List ZP) (D : List Zi) (CH CP : List Nat) (e : Zi) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZO T e.1) then Zap T cuts D CH CP (Zbm e.1 e.2.1 e.2.2) hs else none
def ZcO (T : Nat) (cuts : List ZP) (D : List Zi) (CH CP : List Nat) : List Zi → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match Zcm T cuts D CH CP e hs with
    | none => false
    | some hs' => ZcO T cuts D CH CP es hs'
def Zts (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else ZdO WS (c % B - 1) :: Zts WS B f (c / B)
def Zl (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List Zi :=
  cs.map (fun c => (Zts WS B 16 (c / 4), t - c % 4, c % 4))
def unW (n : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => n % 18446744073709551616 :: unW (n / 18446744073709551616) f
def unB (b x : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => x % 2 ^ b :: unB b (x / 2 ^ b) f
def Zk (nc nD : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | p, h :: hs =>
    bif Nat.ble 1048576 h then (nc + (p + (h - 1048576) - 128)) :: Zk nc nD (p + (h - 1048576) - 128) hs
    else h :: Zk nc nD (bif Nat.ble nc h && Nat.blt h (nc + nD) then h - nc else p) hs
def Ztt (T : Nat) (e : Zi) : Prop := ∀ n, ¬ZE (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def Zc (T : Nat) (D : List Zi) : Prop := ∀ e ∈ D, Ztt T e
lemma ZdT (T : Nat) : Zc T [] := fun _ h => by cases h
lemma Za {T D1 D2} (h1 : Zc T D1) (h2 : Zc T D2) : Zc T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
lemma ZbE {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    Zap T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || ZcW T CP x.1 x.2.2) = true ∨
      ∃ h, Zbe T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold Zap at hc
    cases he : (Nat.blt (k + 1) kid.length || ZcW T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : Zbe T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact ZbE ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact ZbE ks hs r hc x hx
lemma Zsm {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zi} {CH CP : List Nat}
    (hraw : ZaN T Tp = true) (hcuts : ∀ x ∈ cuts, ZbW true R Tp x) (hD : Zc T D) (hH : ZcX T CP = true)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || ZcW T CP kid m) = true ∨ ∃ h, Zbe T cuts D CH kid k m h = true) :
    ∀ n, ¬ZE (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, hcm, hc⟩ := List.any_eq_true.mp h
      have hh := List.all_eq_true.mp hH c hcm
      cases hb : Nat.blt c 4096
      · rw [hb] at hc hh; exact ZhB (Zqu hh hc) n run
      · rw [hb] at hc hh; exact Zjr (Zsl hh hc) n run
  unfold Zbe at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact ZhB h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact Zjr h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (Zbz hn)
        have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have := hsub x hx
          simp only [ZO, List.any_eq_true] at this
          obtain ⟨y', hy', e'⟩ := this
          rw [← Nat.eq_of_beq_eq_true e']
          exact List.mem_toFinset.mpr (List.mem_map_of_mem hy')
        have eq : (kid.map W).toFinset = (e.1.map W).toFinset := by
          apply Finset.eq_of_subset_of_card_le sub
          rw [List.toFinset_card_of_nodup nd, List.length_map, ← Nat.eq_of_beq_eq_true hl]
          exact (List.toFinset_card_le _).trans (by rw [List.length_map])
        exact de n (eq ▸ run.mono hk hm)
  · rw [hb] at h; simp only [Bool.cond_true] at h
    cases hn : nth cuts hh with
    | none => rw [hn] at h; exact Bool.noConfusion h
    | some c =>
      rw [hn] at h
      exact Zsk (hcuts c (Zbz hn)) hraw nd h n m run
lemma Zcn {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (ZaZ w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := Zcn hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [ZaZ, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (ZcQ (h x (List.mem_cons_self ..)) hw h')
      simp only [ZaZ, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
lemma Zjt (w : Nat) : ∀ (l : List Nat), ∀ x ∈ ZaZ w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold ZaZ at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (Zjt w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
lemma Zqv {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
lemma Zkq {z : Nat} {s : List Nat} (h : z ∈ s) : ZO z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
lemma Zsn (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
lemma Zju {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : ZO z s = false := by
  cases hm1 : ZO z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)
lemma ZkM {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zi} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaN T Tp = true) (hcuts : ∀ x ∈ cuts, ZbW true R Tp x) (hD : Zc T D) (hH : ZcX T CP = true)
    {e : Zi} {hs r : List Nat} (h : Zcm T cuts D CH CP e hs = some r) : Ztt T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold Zcm at h
  cases hst : (asc s && !(ZO T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := Zhw hasc
  have s64 := (Zjd hasc).2
  have allk := ZbE _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ Zbm s k m, (x.1.map W).Nodup → ∀ n, ¬ZE (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => Zsm hraw hcuts hD hH nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcQ (s64 a ha) hT ea] at ha
    rw [Zkq ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcQ (s64 a ha) hT ea] at ha
    rw [Zkq ha] at hTs; exact Bool.noConfusion hTs
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    obtain ⟨b, hb, rfl⟩ := memS (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hab : a ≠ b := fun e => hAB (by rw [e])
    have zp := tail.proper_mem _ (Finset.mem_insert_self _ _)
    have key : ∀ x y : Nat, x ∈ s → y ∈ s → x < y → (W x = W a ∧ W y = W b ∨ W x = W b ∧ W y = W a) → False := by
      intro x y hx hy hxy hcase
      have Seq : (s.map W).toFinset = insert (W x) (insert (W y) U) := by
        rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]; exact hS
        · rw [ex, ey, hS, Finset.insert_comm]
      have Zeq : bin d (W a) (W b) = W (nb d x y) := by
        rw [Zgw]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, Zqv hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := ZaZ y (ZaZ x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := Zcn (s64 x hx) s s64'
        have h2 := Zcn (s64 y hy) (ZaZ x s) (fun t ht => s64 t (Zjt _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ Zbm s k m := by
        unfold Zbm
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold ZcU
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || ZO (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, Zqe])⟩, Zju hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, Zcg, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [Zbl (swnd.erase _), Zbl swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (ZcQ (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, ZaS, ZaS, restS, Zeq]
        congr 1
        exact ZaK (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, ZaG ka _ _ (ZaG kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases ZaA hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases ZaA hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases ZaA hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := ZdR.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := ZaZ a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := Zcn (s64 a ha) s s64'
    have kmem : kid ∈ Zbm s k m := by
      unfold Zbm
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold ZcV
      dsimp only; rw [Zju hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, Zcg, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, ZaS, Zbl swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact Zsn (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, ZaG ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases ZaA hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
lemma Zjv {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zi} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaN T Tp = true) (hcuts : ∀ x ∈ cuts, ZbW true R Tp x) (hD : Zc T D) (hH : ZcX T CP = true) :
    ∀ (D' : List Zi) (hs : List Nat), ZcO T cuts D CH CP D' hs = true → Zc T D'
  | [], _, _ => ZdT T
  | e :: es, hs, h => by
    unfold ZcO at h
    cases hst : Zcm T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ZkM hT hraw hcuts hD hH hst
      · exact Zjv hT hraw hcuts hD hH es hs' h x hx
lemma Zdr {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
lemma ZkN (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (ZK g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (ZK g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : ZK g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => ZbG a)
    have r := Zsf false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold ZaJ represented at r; rw [ZbG] at r
      exact absurd hp (r.resolve_left hn)
    · rw [ZbG] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [ZK] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := Zcf hp
      exact ⟨w.getD i zero, Zdr rfl pa.1, pa, rfl⟩
lemma Zso {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, ZE T n (gs.countP (fun g => !ZK g)) (gs.countP ZK) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, ZE.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !ZK g) = gs.countP (fun g => !ZK g) + (if ZK g then 0 else 1) := by
      rw [List.countP_cons]; try (cases ZK g <;> simp)
    have c2 : (g :: gs).countP ZK = gs.countP ZK + (if ZK g then 1 else 0) := by
      rw [List.countP_cons]; try (cases ZK g <;> simp)
    rw [c1, c2]
    set z := gv w g
    by_cases hz : z ∈ S ∧ z ∉ w
    · obtain ⟨hzS, hzw⟩ := hz
      have zp := run.proper_mem z hzS
      have hU : ∀ a ∈ S.erase z, a ∈ w := by
        intro a ha
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
        exact (List.mem_append.mp (sub a hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
      have hSz : insert z (S.erase z) = S := Finset.insert_erase hzS
      rcases ZkN w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply ZE.two' hd pa pb hab
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact hb)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hb
          · exact hU v hv
      · rw [hg]; simp only [ite_true, Nat.add_zero]
        refine ⟨n + 1, insert a (S.erase z), ?_, ?_⟩
        · apply ZE.one' pa
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          · exact hU v hv
    · refine ⟨n, S, run.mono (by split <;> omega) (by split <;> omega), ?_⟩
      intro a ha
      rcases List.mem_append.mp (sub a ha) with h | h
      · exact h
      · have := List.mem_singleton.mp h; subst this
        by_contra hw; exact hz ⟨ha, hw⟩
lemma Zkh {T p0 p1 p2 p3 : Nat} (hnm : ZkJ T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP ZK := by
  classical
  simp only [ZkJ, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  have twoNots : 2 ≤ C.gates.countP ZK := by
    by_contra hlt2
    have hle1 : C.gates.countP ZK ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := Zqq ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP ZK) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, ZK g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        ZaH C.gates (Zbd C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (ZbL p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP ZK = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := ZdP C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [ZK, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        ZaH pre (Zbd pre lgpre hpre) (x p0) (x p1) rfl (ZbL p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        ZaH pre (Zbd pre lgpre hpre) (x p1) (x p2) rfl (ZbL p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        ZaH pre (Zbd pre lgpre hpre) (x p2) (x p3) rfl (ZbL p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [ZbK, ZbK]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [ZbK, ZbK]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := Zbq g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := Zbq g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := ZdQ l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply ZaH post (Zbd post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := Zbq g hgop hpre01 hv1
        have hstep01 := ZdQ l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply ZaH post (Zbd post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
lemma ZdE {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : ZaN T Tp = true) (hnm : ZkJ T p0 p1 p2 p3 = true)
    (hB : Zx Tp [0, 1, 2, 3, 4, 5] E = true) (hf : ZS true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : Zc T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := Zkh hnm C legal correct
  have hsum := Zjq C.gates
  have b := ZbH hB
  have hT64 : T < 2 ^ 64 := by simp only [ZaN, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases ZcS hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply Zcf; rw [ZiZ]; exact b.2.2.2.2.2
  have goalEq : (execute C.gates ZX).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (Zkp C legal C.output r).trans ((correct (sample r)).trans (Zjo T r).symm)
  obtain ⟨n, S, run, sub⟩ := Zso C.gates ZX legal pT (Zdr goalEq pT.1)
  have eqS : S = ZX.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases ZcS hraw with e | e
        · rwa [e]
        · rw [e, Zai, Zai]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP ZK
  · have nc : ¬Zz (Zm id (observe (W T))) := Zbb pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (ZD.start (u := true) (roots := ZX.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (ZhA hraw id hT)
    omega
  · have m2 : C.gates.countP ZK = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = ZX.toFinset := by
      simp only [ZX, Zaf, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
noncomputable def ZgE (p : Nat → Bool) (l : List Nat) : Bool := List.rec true (fun h _ r => p h && r) l
lemma ZcY (p : Nat → Bool) : ∀ l, ZgE p l = l.all p
  | [] => rfl
  | h :: t => by show (p h && ZgE p t) = _; rw [ZcY p t]; rfl
noncomputable def Zdw (z : Nat) (l : List Nat) : Bool := List.rec false (fun x _ r => Nat.beq x z || r) l
lemma Zcb (z : Nat) : ∀ l, Zdw z l = ZO z l
  | [] => rfl
  | h :: t => by show (Nat.beq h z || Zdw z t) = _; rw [Zcb z t]; unfold ZO; rfl
noncomputable def ZbY {α : Type} (l : List α) : Nat := List.rec 0 (fun _ _ r => r + 1) l
lemma ZcZ {α : Type} : ∀ l : List α, ZbY l = l.length
  | [] => rfl
  | _ :: t => by show ZbY t + 1 = _; rw [ZcZ t]; rfl
noncomputable def Zjw {α : Type} (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none) (fun x _ r n => bif Nat.beq n 0 then some x else r (n - 1)) l
lemma Zkr {α : Type} : ∀ (l : List α) (n : Nat), Zjw l n = nth l n
  | [], _ => rfl
  | x :: t, 0 => rfl
  | x :: t, n + 1 => by
    show (bif Nat.beq (n + 1) 0 then some x else Zjw t (n + 1 - 1)) = _
    rw [show Nat.beq (n + 1) 0 = false from rfl, Nat.add_sub_cancel, Zkr t n]; rfl
abbrev ZbF := List (List Nat × Nat × Nat)
noncomputable def ZgF (l1 l2 : ZbF) : ZbF := List.rec l2 (fun h _ r => h :: r) l1
lemma Zda (l2 : ZbF) : ∀ l1, ZgF l1 l2 = l1 ++ l2
  | [] => rfl
  | h :: t => by show h :: ZgF t l2 = _; rw [Zda l2 t]; rfl
noncomputable def fmR (f : Nat → ZbF) (l : List Nat) : ZbF := List.rec [] (fun h _ r => ZgF (f h) r) l
lemma Zqw (f : Nat → ZbF) : ∀ l, fmR f l = l.flatMap f
  | [] => rfl
  | h :: t => by show ZgF (f h) (fmR f t) = _; rw [Zda, Zqw f t, List.flatMap_cons]
noncomputable def Zjx (w : Nat) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun x xs r => bif Nat.beq x w then xs else x :: r) l
lemma Zks (w : Nat) : ∀ l, Zjx w l = ZaZ w l
  | [] => rfl
  | x :: t => by show (bif Nat.beq x w then t else x :: Zjx w t) = _; rw [Zks w t]; rfl
noncomputable def Zsp (s : List Nat) (k m a b : Nat) (rest : List Nat) : ZbF :=
  ZgF (let z := Nat.land a b
    bif Nat.beq z 0 || Nat.beq z full || Zdw z s then [] else
    [(z :: a :: b :: rest, k - 1, m), (z :: a :: rest, k - 1, m), (z :: b :: rest, k - 1, m), (z :: rest, k - 1, m)])
   (let z := Nat.lor a b
    bif Nat.beq z 0 || Nat.beq z full || Zdw z s then [] else
    [(z :: a :: b :: rest, k - 1, m), (z :: a :: rest, k - 1, m), (z :: b :: rest, k - 1, m), (z :: rest, k - 1, m)])
lemma Zud (s : List Nat) (k m a b : Nat) (rest : List Nat) : Zsp s k m a b rest = ZcU s k m a b rest := by
  unfold Zsp ZcU
  have e10 : Nat.beq 1 0 = false := rfl
  simp only [e10, Zda, Zcb, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, nb, kept, List.append_nil,
    Nat.beq_refl, Bool.false_eq_true, cond_true, cond_false, ite_true, ite_false, List.cons_append, List.nil_append]
noncomputable def Zsq (s : List Nat) (k m a : Nat) (rest : List Nat) : ZbF :=
  let z := Nat.xor a full
  bif Zdw z s then [] else [(z :: a :: rest, k, m - 1), (z :: rest, k, m - 1)]
lemma Zue (s : List Nat) (k m a : Nat) (rest : List Nat) : Zsq s k m a rest = ZcV s k m a rest := by
  unfold Zsq ZcV
  simp only [Zcb, List.map_cons, List.map_nil, kept, ite_true, Bool.false_eq_true, ite_false]
noncomputable def ZkO (s : List Nat) (k m : Nat) : ZbF :=
  ZgF (bif Nat.blt 0 k then fmR (fun a => fmR (fun b =>
      bif Nat.blt a b then Zsp s k m a b (Zjx b (Zjx a s)) else []) s) s else [])
  (bif Nat.blt 0 m then fmR (fun a => Zsq s k m a (Zjx a s)) s else [])
lemma Zsr (s : List Nat) (k m : Nat) : ZkO s k m = Zbm s k m := by
  unfold ZkO Zbm
  simp only [Zda, Zqw, Zks, Zud, Zue]
noncomputable def Zss (p : Nat → Bool) (l : List Nat) : Bool := List.rec false (fun h _ r => p h || r) l
lemma Zkt (p : Nat → Bool) : ∀ l, Zss p l = l.any p
  | [] => rfl
  | h :: t => by show (p h || Zss p t) = _; rw [Zkt p t]; rfl
noncomputable def Zix (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  Zss (fun c => bif Nat.blt c 4096 then
      (bif Nat.beq m 0 then ZgE (fun e => !(tbP e (c / 64)) || tbP e (c % 64)) kid else ZgE (fun e => !(xor (tbP e (c / 64)) (tbP e (c % 64)))) kid)
    else Nat.ble m 1 && ZgE (fun e => (!(tbP e ((c - 4096) % 64)) || tbP e ((c - 4096) / 64 % 64)) &&
      (!(tbP e ((c - 4096) / 64 % 64)) || tbP e ((c - 4096) / 4096 % 64)) &&
      (!(tbP e ((c - 4096) / 4096 % 64)) || tbP e ((c - 4096) / 262144 % 64))) kid) CP
lemma Zuf (x y : Bool) : (!(xor x y)) = (x == y) := by cases x <;> cases y <;> rfl
lemma Zjy (T : Nat) (CP kid : List Nat) (m : Nat) : Zix CP kid m = ZcW T CP kid m := by
  unfold Zix ZcW Ziw ZdS; rw [Zkt]; congr 1; funext c
  cases Nat.blt c 4096
  · simp only [Bool.cond_false, ZcY]
  · cases Nat.beq m 0 <;> simp only [Bool.cond_true, Bool.cond_false, ZcY, Zuf]
noncomputable def avR (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ r => (Nat.beq x m || (u && Nat.beq x (Nat.xor d m))) || r) P
lemma Zqx (u : Bool) (d : Nat) (m : Nat) : ∀ P, avR u d P m = avD u d P m
  | [] => rfl
  | x :: t => by
    show ((Nat.beq x m || (u && Nat.beq x (Nat.xor d m))) || avR u d t m) = _
    rw [Zqx u d m t]; unfold avD; rfl
noncomputable def Ziy (u : Bool) (d : Nat) (P : List Nat) (l : List Nat) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun acc => some acc) (fun v _ r acc =>
    bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then r (Nat.add acc 1)
    else bif avR u d P (Nat.land v d) then r acc else none) l
lemma Zdx (u : Bool) (d : Nat) (P : List Nat) : ∀ (l : List Nat) (acc : Nat), Ziy u d P l acc = Zao u d P l acc
  | [], _ => rfl
  | v :: vs, acc => by
    show (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then Ziy u d P vs (Nat.add acc 1)
      else bif avR u d P (Nat.land v d) then Ziy u d P vs acc else none) = _
    rw [Zao, Zqx, Zdx u d P vs, Zdx u d P vs]
    cases (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) <;> cases avD u d P (Nat.land v d) <;> rfl
noncomputable def Zjz (k : Nat) (l : List Nat) (c : ZP) : Bool :=
  match Ziy true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma Zqy (k : Nat) (l : List Nat) (c : ZP) : Zjz k l c = ZbD k l c := by
  unfold Zjz ZbD; rw [Zdx]
noncomputable def Ziz (T : Nat) (cuts : List ZP) (D : List Zi) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h (ZbY cuts) then (match Zjw cuts h with | some c => Zjz k kid c | none => false) else
  let h1 := h - ZbY cuts
  bif Nat.blt h1 (ZbY D) then (match Zjw D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq (ZbY e.1) (ZbY kid) && ZgE (fun x => Zdw x e.1) kid
    | none => false) else
  let h2 := h1 - ZbY D
  bif Nat.blt h2 4096 then ZcT T m (h2 / 64) (h2 % 64) kid else
  match Zjw CH (h2 - 4096) with
  | some c => Zca T m c kid
  | none => false
lemma Zst (T : Nat) (cuts : List ZP) (D : List Zi) (CH : List Nat) (kid : List Nat) (k m h : Nat) :
    Ziz T cuts D CH kid k m h = Zbe T cuts D CH kid k m h := by
  unfold Ziz Zbe; simp only [ZcZ, Zkr, ZcY, Zcb, Zqy]
noncomputable def ZdU (T : Nat) (cuts : List ZP) (D : List Zi) (CH CP : List Nat) (ks : ZbF) : List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → Option (List Nat)) (fun hs => some hs) (fun x _ r hs =>
    bif Nat.blt (x.2.1 + 1) (ZbY x.1) || Zix CP x.1 x.2.2 then r hs else
    match hs with
    | [] => none
    | h :: hs' => bif Ziz T cuts D CH x.1 x.2.1 x.2.2 h then r hs' else none) ks
lemma ZcH (T : Nat) (cuts : List ZP) (D : List Zi) (CH CP : List Nat) :
    ∀ (ks : ZbF) (hs : List Nat), ZdU T cuts D CH CP ks hs = Zap T cuts D CH CP ks hs
  | [], _ => rfl
  | (kid, k, m) :: ks, hs => by
    show (bif Nat.blt (k + 1) (ZbY kid) || Zix CP kid m then ZdU T cuts D CH CP ks hs else
      match hs with
      | [] => none
      | h :: hs' => bif Ziz T cuts D CH kid k m h then ZdU T cuts D CH CP ks hs' else none) = _
    cases hs with
    | nil => rw [Zap.eq_2, ZcZ, Zjy T]; simp only [ZcH T cuts D CH CP ks]
    | cons h hs' => rw [Zap.eq_3, ZcZ, Zjy T]; simp only [Zst, ZcH T cuts D CH CP ks]
noncomputable def stR (T : Nat) (cuts : List ZP) (D : List Zi) (CH CP : List Nat) (e : Zi) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(Zdw T e.1) then ZdU T cuts D CH CP (ZkO e.1 e.2.1 e.2.2) hs else none
noncomputable def ZdV (T : Nat) (cuts : List ZP) (D : List Zi) (CH CP : List Nat) (D' : List Zi) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true) (fun e _ r hs =>
    match stR T cuts D CH CP e hs with
    | none => false
    | some hs' => r hs') D'
lemma ZjA (T : Nat) (cuts : List ZP) (D : List Zi) (CH CP : List Nat) :
    ∀ (D' : List Zi) (hs : List Nat), ZdV T cuts D CH CP D' hs = ZcO T cuts D CH CP D' hs
  | [], _ => rfl
  | e :: es, hs => by
    have hst : stR T cuts D CH CP e hs = Zcm T cuts D CH CP e hs := by
      unfold stR Zcm; rw [Zcb, Zsr, ZcH]
    show (match stR T cuts D CH CP e hs with
      | none => false
      | some hs' => ZdV T cuts D CH CP es hs') = _
    rw [hst, ZcO]
    cases Zcm T cuts D CH CP e hs with
    | none => rfl
    | some hs' => exact ZjA T cuts D CH CP es hs'
lemma ZjB {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zi} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaN T Tp = true) (hcuts : ∀ x ∈ cuts, ZbW true R Tp x) (hD : Zc T D) (hH : ZcX T CP = true)
    (D' : List Zi) (hs : List Nat) (h : ZdV T cuts D CH CP D' hs = true) : Zc T D' :=
  Zjv hT hraw hcuts hD hH D' hs (by rw [← ZjA]; exact h)
def w0 : Nat := 0xffff0000ffff0000
def w1 : Nat := 0xaaaaaaaaaaaaaaaa
def w2 : Nat := 0xcccccccccccccccc
def w3 : Nat := 0xffffffff00000000
def w4 : Nat := 0xf0f0f0f0f0f0f0f0
def w5 : Nat := 0xff00ff00ff00ff00
def w6 : Nat := 0xaa00aa00aa00aa00
def w7 : Nat := 0xffffaaaaffffaaaa
def w8 : Nat := 0xcccccccc00000000
def w9 : Nat := 0xffffffff
def w10 : Nat := 0xffff000000000000
def w11 : Nat := 0xffffffffffff
def w12 : Nat := 0xf0f0f0f000000000
def w13 : Nat := 0xf0f00000f0f00000
def w14 : Nat := 0x55ff55ff55ff55ff
def w15 : Nat := 0xaaaa0000aaaa0000
def w16 : Nat := 0xff00aa00ff00aa00
def w17 : Nat := 0xaaaaaaaaaaaa
def w18 : Nat := 0xf0f0000000000000
def w19 : Nat := 0xffffaaaaaaaaaaaa
def w20 : Nat := 0xffffaaaa00000000
def w21 : Nat := 0xff000000ff0000
def w22 : Nat := 0xcccc0000cccc0000
def w23 : Nat := 0xeeeeeeeeaaaaaaaa
def w24 : Nat := 0xffffccccffffcccc
def w25 : Nat := 0xffff0000ffffffff
def w26 : Nat := 0xaaaaaaaa00000000
def w27 : Nat := 0x8888888888888888
def w28 : Nat := 0x5555ffffffff
def w29 : Nat := 0xffffaa00ffffaa00
def w30 : Nat := 0xccccccccffffffff
def w31 : Nat := 0x55555555ffffffff
def w32 : Nat := 0xff000000ff000000
def w33 : Nat := 0xeeeeeeeeeeeeeeee
def w34 : Nat := 0xffffccccffff0000
def w35 : Nat := 0xaa000000aa000000
def w36 : Nat := 0xffffcccc00000000
def w37 : Nat := 0xf0f0ffff00000000
def w38 : Nat := 0xaaaaffffaaaa
def w39 : Nat := 0xaa00aa0000000000
def w40 : Nat := 0xf0f0a0a0f0f0a0a0
def w41 : Nat := 0xf0f00000ffffffff
def w42 : Nat := 0xffffff00ffffff00
def w43 : Nat := 0xf0f0ffffffffffff
def w44 : Nat := 0xa0a0a0a0a0a0a0a0
def w45 : Nat := 0xeeeeeeee00000000
def w46 : Nat := 0xffccffccffccffcc
def w47 : Nat := 0xffff00000000
def w48 : Nat := 0xff00aa00aa00aa00
def w49 : Nat := 0xffffaaaaffff0000
def w50 : Nat := 0xf0f0f0f0ffffffff
def w51 : Nat := 0x8800880088008800
def w52 : Nat := 0xee00ee00aa00aa00
def w53 : Nat := 0x3300330033003300
def w54 : Nat := 0xaaaa0000aaaa
def w55 : Nat := 0xffffffffaa00aa00
def w56 : Nat := 0x5f5f00005f5f0000
def w57 : Nat := 0x11111111ffffffff
def w58 : Nat := 0xaa00aaaaaa00aaaa
def w59 : Nat := 0xeecceecceecceecc
def w60 : Nat := 0xaaaa000000000000
def w61 : Nat := 0xeeeeaaaaeeeeaaaa
def w62 : Nat := 0xffff8888ffff8888
def w63 : Nat := 0x3333ffffffff
def w64 : Nat := 0xffffaa00aa00aa00
def w65 : Nat := 0xf0f0a0a000000000
def w66 : Nat := 0xffffffffffff0000
def w67 : Nat := 0xee00ee00ee00ee00
def w68 : Nat := 0xcccc0000ffffffff
def w69 : Nat := 0xffffaa0000000000
def w70 : Nat := 0xf0f00000f0f0000
def w71 : Nat := 0xff000000ff00
def w72 : Nat := 0x55ff55ff55ff
def w73 : Nat := 0xccffccccccffcccc
def w74 : Nat := 0xcccc000000000000
def w75 : Nat := 0x55ff55ffffffffff
def w76 : Nat := 0xffffeeeeffffaaaa
def w77 : Nat := 0xc0c0c0c0c0c0c0c0
def w78 : Nat := 0x55ffffff55ffffff
def w79 : Nat := 0x55ffffffffff
def w80 : Nat := 0x55ff00aa55ff00aa
def w81 : Nat := 0xaa00aa00aa00aa
def w82 : Nat := 0xeeee0000eeee0000
def w83 : Nat := 0x5555ffffffffffff
def w84 : Nat := 0xaa00000000000000
def w85 : Nat := 0xf0f0aaaaffffaaaa
def w86 : Nat := 0xaa000000aa0000
def w87 : Nat := 0xcccc8888cccc8888
def w88 : Nat := 0x2222222222222222
def w89 : Nat := 0xaaaa8888aaaa8888
def w90 : Nat := 0xffff0000cccc0000
def w91 : Nat := 0xffff3333ffff
def w92 : Nat := 0xa0a0aaaaa0a0aaaa
def w93 : Nat := 0xcc00cccccc00cccc
def w94 : Nat := 0xaaaaaa00aaaaaa00
def w95 : Nat := 0xffffcccccccccccc
def w96 : Nat := 0xffff55ffffff
def w97 : Nat := 0xffaaff00ffaaff00
def w98 : Nat := 0xff000000ff00ff00
def w99 : Nat := 0xffff0000aa000000
def w100 : Nat := 0xf0f0c0c000000000
def w101 : Nat := 0xffffeeeeaaaaaaaa
def w102 : Nat := 0xcccceeeeeeeeeeee
def w103 : Nat := 0x55ffaaaa55ffaaaa
def w104 : Nat := 0xcccccccccccc0000
def w105 : Nat := 0x3030303030303030
def w106 : Nat := 0xccccffccccccffcc
def w107 : Nat := 0xff00ffaaff00ffaa
def w108 : Nat := 0x55ff000055ff0000
def w109 : Nat := 0xffffffffaaaaaaaa
def w110 : Nat := 0x55ff55ff
def w111 : Nat := 0x88888888aaaaaaaa
def w112 : Nat := 0xaaaa0000aaaaaaaa
def w113 : Nat := 0xcc00cc00ff00ff00
def w114 : Nat := 0xeeeeccccaaaa0000
def w115 : Nat := 0xee00aa00ee00aa00
def w116 : Nat := 0xffffeeeeffff0000
def w117 : Nat := 0x88008800aa00aa00
def w118 : Nat := 0xaa000000aa00aa00
def w119 : Nat := 0xaa00aa00aa00
def w120 : Nat := 0xa0a0a0a0a0a0a0a
def w121 : Nat := 0xaa88aa88aa88aa88
def w122 : Nat := 0x3333000033330000
def w123 : Nat := 0xc0f0c0f0c0f0c0f0
def w124 : Nat := 0xffc0ffc0ffc0ffc0
def w125 : Nat := 0xeecceecc00000000
def w126 : Nat := 0xf0f0a000f0f0a000
def w127 : Nat := 0xddffddff55ff55ff
def w128 : Nat := 0xffcc0000ffcc0000
def w129 : Nat := 0xa0a00000a0a0000
def w130 : Nat := 0xccff0000ccff0000
def w131 : Nat := 0xcccccccccccc
def w132 : Nat := 0xeecceeccaa00aa00
def w133 : Nat := 0xeeee0000aaaa0000
def w134 : Nat := 0xeeeeaaaaaaaaaaaa
def w135 : Nat := 0xf0f0a0a0a0a0a0a0
def w136 : Nat := 0x1133113355ff55ff
def w137 : Nat := 0x2a2a2a2a2a2a2a2a
def w138 : Nat := 0xffff3300ffff3300
def w139 : Nat := 0xcc00cc00cc00cc
def w140 : Nat := 0xf000f000f000f0
def w141 : Nat := 0xaaaaaaaa
def w142 : Nat := 0xcccc0000ffff0000
def w143 : Nat := 0xaaaaffffffffffff
def w144 : Nat := 0x55550000ffff0000
def w145 : Nat := 0xffff8800ffff8800
def w146 : Nat := 0xffffaa00ffff0000
def w147 : Nat := 0xcc000000ff00ff00
def w148 : Nat := 0xf0f0f5f5ffffffff
def w149 : Nat := 0x8888aaaaaaaaaaaa
def w150 : Nat := 0x8888cccccccccccc
def w151 : Nat := 0xaa00ffffffffffff
def w152 : Nat := 0x55ffffffffffffff
def w153 : Nat := 0xffff55ff55ff55ff
def w154 : Nat := 0xf8f0f8f088008800
def w155 : Nat := 0xfafafafafafafafa
def w156 : Nat := 0xffcc0000ffcc
def w157 : Nat := 0xcc00cc00cc00cc00
def w158 : Nat := 0xffffffffcccccccc
def w159 : Nat := 0xcccccccc88888888
def w160 : Nat := 0xccccffffffffffff
def w161 : Nat := 0x11ff11ff11ff11ff
def w162 : Nat := 0xcccccccc88008800
def w163 : Nat := 0xeecc0000eecc0000
def w164 : Nat := 0xffffaaaaeeeeaaaa
def w165 : Nat := 0xf0f0fafafafafafa
def w166 : Nat := 0xeeeeeeeeeeee
def w167 : Nat := 0x1133ffff1133ffff
def w168 : Nat := 0xf0f0a00000000000
def w169 : Nat := 0xf8f08800f8f08800
def w170 : Nat := 0xf0f0aaaaaaaaaaaa
def w171 : Nat := 0xcccceeee00000000
def w172 : Nat := 0xeeeeaaaaaaaa
def w173 : Nat := 0x8800cccccccccccc
def w174 : Nat := 0xf8f0000088000000
def w175 : Nat := 0x70fffff77ffffff
def w176 : Nat := 0xfcfcfcfcfcfcfcfc
def w177 : Nat := 0xc0c0c0c0c0c0c0c
def w178 : Nat := 0x5050505050505050
def w179 : Nat := 0xffff0000ffff00
def w180 : Nat := 0x22aa222222aa2222
def w181 : Nat := 0x22ff222222ff2222
def w182 : Nat := 0x88aa888888aa8888
def w183 : Nat := 0xf0f0fafaf0f0fafa
def w184 : Nat := 0x5500ff005500ff00
def w185 : Nat := 0xf0f0f000f0f0f00
def w186 : Nat := 0xf000f000f000f000
def w187 : Nat := 0xffccccccffcccccc
def w188 : Nat := 0xaaaaaaaaffffffff
def w189 : Nat := 0xffff0000aaaa0000
def w190 : Nat := 0xffffaaaa
def w191 : Nat := 0xaa00aa00ff00ff00
def w192 : Nat := 0xaaaa0000ffffffff
def w193 : Nat := 0x55ff55ff00000000
def w194 : Nat := 0xeeccaa00eeccaa00
def w195 : Nat := 0xf0f0a0a0f0f00000
def w196 : Nat := 0xffff888800000000
def w197 : Nat := 0xffff8888ffffaaaa
def w198 : Nat := 0x7777ffffffff
def w199 : Nat := 0x11331133ffffffff
def w200 : Nat := 0x113355ff113355ff
def w201 : Nat := 0x11ff11ff55ff55ff
def w202 : Nat := 0xee00aa00aa00aa00
def w203 : Nat := 0x8800aa00aa00aa00
def w204 : Nat := 0xaa00ffffaa00aa00
def w205 : Nat := 0x70f070f77ff77ff
def w206 : Nat := 0x5555aaaaffffaaaa
def w207 : Nat := 0xb0b0b0b0b0b0b0b0
def w208 : Nat := 0xd0d0d0d0d0d0d0d0
def w209 : Nat := 0xf2f2f2f2f2f2f2f2
def w210 : Nat := 0xf4f4f4f4f4f4f4f4
def w211 : Nat := 0x4444444444444444
def w212 : Nat := 0xa0a0a0aaa0a0a0aa
def w213 : Nat := 0xddccffccddccffcc
def w214 : Nat := 0x2200222222002222
def w215 : Nat := 0x2200aaaa2200aaaa
def w216 : Nat := 0x8800888888008888
def w217 : Nat := 0xaaffaa00aaffaa00
def w218 : Nat := 0xaaaaaa00aaaaaa
def w219 : Nat := 0x88aa88aa88aa88aa
def w220 : Nat := 0xaaaa00aaaaaa00aa
def w221 : Nat := 0xff550000ff550000
def w222 : Nat := 0x3300332233003322
def w223 : Nat := 0xcceecccccceecccc
def w224 : Nat := 0x88ff888888ff8888
def w225 : Nat := 0xff002200ff0022
def w226 : Nat := 0x5f5f5f005f5f5f00
def w227 : Nat := 0xaa000000aa
def w228 : Nat := 0xdddd0000dddd0000
def w229 : Nat := 0xffff2222ffff2222
def w230 : Nat := 0xc0f0f0f0c0f0f0f0
def w231 : Nat := 0xcccccc00cccccc
def w232 : Nat := 0x3300000033000000
def w233 : Nat := 0xf3f0f3f0f3f0f3f0
def w234 : Nat := 0x3f003f003f003f00
def w235 : Nat := 0xaa22aa22aa22aa22
def w236 : Nat := 0xcc000000cc000000
def w237 : Nat := 0xf030f030f030f030
def w238 : Nat := 0xff00cc00ff00cc
def w239 : Nat := 0xaaaaaaaaaaaa0000
def w240 : Nat := 0xff00ff00aa00aa00
def w241 : Nat := 0xaa00aa00
def w242 : Nat := 0xaa00aa00ffffffff
def w243 : Nat := 0xaaaa0000ffff0000
def w244 : Nat := 0x5555555500000000
def w245 : Nat := 0xffffffff55ff55ff
def w246 : Nat := 0xf0f0c0c0f0f00000
def w247 : Nat := 0xeeee000000000000
def w248 : Nat := 0xf0f08080f0f08080
def w249 : Nat := 0xeeeeaaaaffffaaaa
def w250 : Nat := 0xffff5555ffffffff
def w251 : Nat := 0xaaaaffffaaaaaaaa
def w252 : Nat := 0xcc00ff00ff00ff00
def w253 : Nat := 0xff55ff55ff55ff
def w254 : Nat := 0x1111ffffffffffff
def w255 : Nat := 0xf0f0a000a000a000
def w256 : Nat := 0xf0f0fffff5ffffff
def w257 : Nat := 0xcccceecceecceecc
def w258 : Nat := 0xccccaaaaffffaaaa
def w259 : Nat := 0xf0f0aaaafafaaaaa
def w260 : Nat := 0xfafaffffaaaaaaaa
def w261 : Nat := 0xcccceeeeaaaaaaaa
def w262 : Nat := 0xcccceeeeffffeeee
def w263 : Nat := 0x70f77ff070f77ff
def w264 : Nat := 0xddddccccffff0000
def w265 : Nat := 0x5555aaaaaaaaaaaa
def w266 : Nat := 0xddffcceeddffccee
def w267 : Nat := 0x55ff00aaffffaaaa
def w268 : Nat := 0xf8f0880000000000
def w269 : Nat := 0xffffaaaa55ff00aa
def w270 : Nat := 0xfa00ff00aa00aa00
def w271 : Nat := 0xfaf0ffffaa00aa00
def w272 : Nat := 0xfcfceeeeffffeeee
def w273 : Nat := 0x55ffaaaaffffaaaa
def w274 : Nat := 0xddffccee55ff00aa

def Zco : Nat := 9114861777597660798
def ZjC : List Nat := [0,1,2]
def ZxO : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zdy : Zx Zco ZjC ZxO = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZxP : List ZG := []
lemma Zug : ∀ p ∈ ZxP, Zd true ZjC Zco p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBH : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZkP : ZL := (ZBH.map (ZM true ZxP),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAo : ZH true ZjC Zco ZkP := ZF (Zw Zug (by decide +kernel)) (by decide +kernel)
def ZAp : List Nat := [2,4,8,16,32,64]
def ZAq : List Nat := [1,128]
def ZxQ := Zg ZkP.cuts
def ZxR := Zg (ZkP.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjD : ZJ true ZjC Zco ZxO ZkP 0 0 3 6 2 4 1365 4095 ZAp ZAq ZxQ ZxR := ZA Zdy ZAo (by decide +kernel)
set_option maxRecDepth 16384 in
def Zsu : List (List Nat) := [[0,1,2,11,7,5,9,8,3,10,6,4,13,14,12]]
set_option maxRecDepth 16384 in
def ZjE : List (List Nat) := [[w27,w33,w4],[w44,w2,w155],[w1,w77,w176],[0x8a8a8a8a8a8a8a8a,w2,w4],[0x8c8c8c8c8c8c8c8c,w1,w4],[0xa2a2a2a2a2a2a2a2,w2,w4],[w1,w207,w2],[w1,0xc4c4c4c4c4c4c4c4,w4],[w1,w2,w208],[w1,w2,w209],[w1,w2,w210],[w1,0xcececececececece,w4],[w1,0xdcdcdcdcdcdcdcdc,w4],[0xaeaeaeaeaeaeaeae,w2,w4],[0xbabababababababa,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxS : Zq true Zco 2 ZjE := Zj (nl := 0) (nx := []) (Zb Zsu 0 []) ZjD (Zr true Zco 1) rfl rfl (by decide +kernel)
def ZxT := Zg ZjE
set_option maxRecDepth 16384 in
lemma ZxU : 15 = ZjE.length := rfl
set_option maxRecDepth 16384 in
def ZjF : List (List Nat) := [[w120,w1,w2,w4],[w177,w1,w2,w4],[w88,w1,w2,w4],[w105,w1,w2,w4],[w211,w1,w2,w4],[w178,w1,w2,w4],[w27,w1,w2,w4],[w44,w1,w2,w4],[w1,w77,w2,w4],[w1,w2,w33,w4],[w1,w2,w4,w155],[w1,w2,w4,w176]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxV : Zq true Zco 3 ZjF := Zj (nl := 15) (nx := ZxT) (Zb Zsu 18 [0xb3ba982b7651b43,0x210210]) ZjD ZxS ZxU rfl (by decide +kernel)
def ZxW := Zg ZjF
set_option maxRecDepth 16384 in
lemma ZxX : 12 = ZjF.length := rfl
set_option maxRecDepth 16384 in
def ZjG : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxY : Zq true Zco 4 ZjG := Zj (nl := 12) (nx := ZxW) (Zb Zsu 12 [0x813750940b26a]) ZjD ZxV ZxX rfl (by decide +kernel)
def ZCM := Zg ZjG
set_option maxRecDepth 16384 in
lemma ZCN : 1 = ZjG.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjH : ZS true ZjC Zco 5 := Zt Zdy ZxY (by decide +kernel)

def ZcI : Nat := 3092894237917457132
def ZgG : List Nat := [0,1,2,3]
def ZxZ : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZjI : Zx ZcI ZgG ZxZ = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zya : Zd true ZgG ZcI (43690,5,[1,2,3],false) := Zo (w := 1) ZjI Zdy ZjH (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zsv : List ZG := [(43690,5,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuh : ∀ p ∈ Zsv, Zd true ZgG ZcI p := by
  intro p hp
  simp only [Zsv, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zya
set_option maxRecDepth 16384 in
def ZBI : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkQ : ZL := (ZBI.map (ZM true Zsv),[],[[]],[2,3,5,6,7,9,11,13],[0,1,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAr : ZH true ZgG ZcI ZkQ := ZF (Zw Zuh (by decide +kernel)) (by decide +kernel)
def ZAs : List Nat := [4,8,32,64,128,512,2048,8192]
def ZAt : List Nat := [1,2,16,256,1024,4096,16384,32768]
def Zyb := Zg ZkQ.cuts
def Zyc := Zg (ZkQ.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyd : ZJ true ZgG ZcI ZxZ ZkQ 1 1 255 8 8 256 72340172838076673 18446744073709551615 ZAs ZAt Zyb Zyc := ZA ZjI ZAr (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBJ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjJ : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zye : Zq true ZcI 5 ZjJ := Zj (nl := 0) (nx := []) (Zb ZBJ 2 [36832]) Zyd (Zr true ZcI 4) rfl rfl (by decide +kernel)
def ZCO := Zg ZjJ
set_option maxRecDepth 16384 in
lemma ZCP : 1 = ZjJ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyf : ZS true ZgG ZcI 6 := Zt ZjI Zye (by decide +kernel)

def Zcp : Nat := 1736164148113840152
def ZjK : List Nat := [0,1,2]
def Zyg : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zdz : Zx Zcp ZjK Zyg = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zyh : List ZG := []
lemma Zui : ∀ p ∈ Zyh, Zd true ZjK Zcp p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBK : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZkR : ZL := (ZBK.map (ZM true Zyh),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAu : ZH true ZjK Zcp ZkR := ZF (Zw Zui (by decide +kernel)) (by decide +kernel)
def ZAv : List Nat := [8,16]
def ZAw : List Nat := [1,2,4,32,64,128]
def Zyi := Zg ZkR.cuts
def Zyj := Zg (ZkR.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjL : ZJ true ZjK Zcp Zyg ZkR 0 0 63 2 6 64 65 4095 ZAv ZAw Zyi Zyj := ZA Zdz ZAu (by decide +kernel)
set_option maxRecDepth 16384 in
def Zsw : List (List Nat) := [[0,1,2,11,10,8,5,3,9,4,7,6,12,13,14]]
set_option maxRecDepth 16384 in
def ZjM : List (List Nat) := [[w120,w178,w2],[w177,w105,w1],[w27,w33,w4],[w137,w2,w4],[0x3232323232323232,w1,w4],[0x4c4c4c4c4c4c4c4c,w1,w4],[0x5454545454545454,w2,w4],[0xa8a8a8a8a8a8a8a8,w2,w4],[w1,w207,w2],[w1,0xc8c8c8c8c8c8c8c8,w4],[w1,w2,w208],[w1,w2,w209],[w1,w2,w210],[w1,0xecececececececec,w4],[w2,0xeaeaeaeaeaeaeaea,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyk : Zq true Zcp 2 ZjM := Zj (nl := 0) (nx := []) (Zb Zsw 0 []) ZjL (Zr true Zcp 1) rfl rfl (by decide +kernel)
def Zyl := Zg ZjM
set_option maxRecDepth 16384 in
lemma Zym : 15 = ZjM.length := rfl
set_option maxRecDepth 16384 in
def ZjN : List (List Nat) := [[w120,w1,w2,w4],[w177,w1,w2,w4],[w88,w1,w2,w4],[w105,w1,w2,w4],[w211,w1,w2,w4],[w178,w1,w2,w4],[w27,w1,w2,w4],[w44,w1,w2,w4],[w1,w77,w2,w4],[w1,w2,w33,w4],[w1,w2,w4,w155],[w1,w2,w4,w176]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyn : Zq true Zcp 3 ZjN := Zj (nl := 15) (nx := Zyl) (Zb Zsw 18 [0x73b62b2051b14310,764290]) ZjL Zyk Zym rfl (by decide +kernel)
def Zyo := Zg ZjN
set_option maxRecDepth 16384 in
lemma Zyp : 12 = ZjN.length := rfl
set_option maxRecDepth 16384 in
def ZjO : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyq : Zq true Zcp 4 ZjO := Zj (nl := 12) (nx := Zyo) (Zb Zsw 12 [0x7135604a9280b]) ZjL Zyn Zyp rfl (by decide +kernel)
def ZCQ := Zg ZjO
set_option maxRecDepth 16384 in
lemma ZCR : 1 = ZjO.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjP : ZS true ZjK Zcp 5 := Zt Zdz Zyq (by decide +kernel)

def ZcJ : Nat := 1781200831592798392
def ZgH : List Nat := [0,1,2,3]
def Zyr : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
lemma ZkS : Zx ZcJ ZgH Zyr = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zys : Zd true ZgH ZcJ (65280,5,[0,1,2],false) := Zo (w := 8) ZkS Zdz ZjP (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zsx : List ZG := [(65280,5,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuj : ∀ p ∈ Zsx, Zd true ZgH ZcJ p := by
  intro p hp
  simp only [Zsx, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zys
set_option maxRecDepth 16384 in
def ZBL : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkT : ZL := (ZBL.map (ZM true Zsx),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAx : ZH true ZgH ZcJ ZkT := ZF (Zw Zuj (by decide +kernel)) (by decide +kernel)
def ZAy : List Nat := [8,16,32,128,2048,4096]
def ZAz : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def Zyt := Zg ZkT.cuts
def Zyu := Zg (ZkT.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyv : ZJ true ZgH ZcJ Zyr ZkT 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 ZAy ZAz Zyt Zyu := ZA ZkS ZAx (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBM : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjQ : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyw : Zq true ZcJ 5 ZjQ := Zj (nl := 0) (nx := []) (Zb ZBM 2 [45024]) Zyv (Zr true ZcJ 4) rfl rfl (by decide +kernel)
def ZCS := Zg ZjQ
set_option maxRecDepth 16384 in
lemma ZCT : 1 = ZjQ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBN : ZS true ZgH ZcJ 6 := Zt ZkS Zyw (by decide +kernel)

def ZcK : Nat := 571402921639282670
def ZgI : List Nat := [0,1,2,3]
def Zyx : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
lemma ZkU : Zx ZcK ZgI Zyx = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zyy : Zd true ZgI ZcK (3855,5,[0,1,3],false) := Zo (w := 0) ZkU Zdy ZjH (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zsy : List ZG := [(3855,5,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuk : ∀ p ∈ Zsy, Zd true ZgI ZcK p := by
  intro p hp
  simp only [Zsy, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zyy
set_option maxRecDepth 16384 in
def ZBO : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkV : ZL := (ZBO.map (ZM true Zsy),[],[[]],[1,2,3,5,6,7,8,9,10],[0,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAA : ZH true ZgI ZcK ZkV := ZF (Zw Zuk (by decide +kernel)) (by decide +kernel)
def ZAB : List Nat := [2,4,8,32,64,128,256,512,1024]
def ZAC : List Nat := [1,16,2048,4096,8192,16384,32768]
def Zyz := Zg ZkV.cuts
def ZyA := Zg (ZkV.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyB : ZJ true ZgI ZcK Zyx ZkV 1 1 127 9 7 128 72624976668147841 9223372036854775807 ZAB ZAC Zyz ZyA := ZA ZkU ZAA (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBP : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjR : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyC : Zq true ZcK 5 ZjR := Zj (nl := 0) (nx := []) (Zb ZBP 2 [36832]) ZyB (Zr true ZcK 4) rfl rfl (by decide +kernel)
def ZCU := Zg ZjR
set_option maxRecDepth 16384 in
lemma ZCV : 1 = ZjR.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBQ : ZS true ZgI ZcK 6 := Zt ZkU ZyC (by decide +kernel)

def ZcL : Nat := 272471935047697352
def ZgJ : List Nat := [0,1,2,3]
def ZyD : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
lemma ZjS : Zx ZcL ZgJ ZyD = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZyE : Zd true ZgJ ZcL (21845,5,[1,2,3],false) := Zo (w := 0) ZjS Zdz ZjP (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zsz : List ZG := [(21845,5,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zul : ∀ p ∈ Zsz, Zd true ZgJ ZcL p := by
  intro p hp
  simp only [Zsz, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZyE
set_option maxRecDepth 16384 in
def ZBR : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkW : ZL := (ZBR.map (ZM true Zsz),[],[[]],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAD : ZH true ZgJ ZcL ZkW := ZF (Zw Zul (by decide +kernel)) (by decide +kernel)
def ZAE : List Nat := [8,64,128,256,512]
def ZAF : List Nat := [1,2,4,16,32,1024,2048,4096,8192,16384,32768]
def ZyF := Zg ZkW.cuts
def ZyG := Zg (ZkW.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyH : ZJ true ZgJ ZcL ZyD ZkW 1 1 2047 5 11 2048 17600780175361 36028797018963967 ZAE ZAF ZyF ZyG := ZA ZjS ZAD (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBS : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjT : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyI : Zq true ZcL 5 ZjT := Zj (nl := 0) (nx := []) (Zb ZBS 2 [53216]) ZyH (Zr true ZcL 4) rfl rfl (by decide +kernel)
def ZCW := Zg ZjT
set_option maxRecDepth 16384 in
lemma ZCX : 1 = ZjT.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyJ : ZS true ZgJ ZcL 6 := Zt ZjS ZyI (by decide +kernel)

def ZdA : Nat := 7378697629483820646
def ZjU : List Nat := [0,1]
def ZyK : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
lemma Zcq : Zx ZdA ZjU ZyK = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZyL : List ZG := []
lemma Zum : ∀ p ∈ ZyL, Zd true ZjU ZdA p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBT : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZkX : ZL := (ZBT.map (ZM true ZyL),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAG : ZH true ZjU ZdA ZkX := ZF (Zw Zum (by decide +kernel)) (by decide +kernel)
def ZAH : List Nat := [2,4]
def ZAI : List Nat := [1,8]
def ZyM := Zg ZkX.cuts
def ZyN := Zg (ZkX.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyO : ZJ true ZjU ZdA ZyK ZkX 0 0 3 2 2 4 5 15 ZAH ZAI ZyM ZyN := ZA Zcq ZAG (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBU : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjV : List (List Nat) := [[w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyP : Zq true ZdA 2 ZjV := Zj (nl := 0) (nx := []) (Zb ZBU 0 []) ZyO (Zr true ZdA 1) rfl rfl (by decide +kernel)
def ZCY := Zg ZjV
set_option maxRecDepth 16384 in
lemma ZCZ : 1 = ZjV.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZdB : ZS true ZjU ZdA 3 := Zt Zcq ZyP (by decide +kernel)

def ZcM : Nat := 3182967604875373612
def ZgK : List Nat := [0,1,2]
def ZyQ : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma ZjW : Zx ZcM ZgK ZyQ = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZyR : Zd true ZgK ZcM (170,3,[1,2],false) := Zo (w := 1) ZjW Zcq ZdB (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZsA : List ZG := [(170,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zun : ∀ p ∈ ZsA, Zd true ZgK ZcM p := by
  intro p hp
  simp only [ZsA, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZyR
set_option maxRecDepth 16384 in
def ZBV : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkY : ZL := (ZBV.map (ZM true ZsA),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAJ : ZH true ZgK ZcM ZkY := ZF (Zw Zun (by decide +kernel)) (by decide +kernel)
def ZAK : List Nat := [4,8,32]
def ZAL : List Nat := [1,2,16,64,128]
def ZyS := Zg ZkY.cuts
def ZyT := Zg (ZkY.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyU : ZJ true ZgK ZcM ZyQ ZkY 1 1 31 3 5 32 1057 32767 ZAK ZAL ZyS ZyT := ZA ZjW ZAJ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBW : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjX : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyV : Zq true ZcM 3 ZjX := Zj (nl := 0) (nx := []) (Zb ZBW 2 [480]) ZyU (Zr true ZcM 2) rfl rfl (by decide +kernel)
def ZDa := Zg ZjX
set_option maxRecDepth 16384 in
lemma ZDb : 1 = ZjX.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyW : ZS true ZgK ZcM 4 := Zt ZjW ZyV (by decide +kernel)

def ZcN : Nat := 3237011625050123500
def ZgL : List Nat := [0,1,2,3]
def ZyX : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
lemma ZkZ : Zx ZcN ZgL ZyX = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZyY : Zd true ZgL ZcN (65280,4,[0,1,2],false) := Zo (w := 8) ZkZ ZjW ZyW (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZsB : List ZG := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuo : ∀ p ∈ ZsB, Zd true ZgL ZcN p := by
  intro p hp
  simp only [ZsB, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZyY
set_option maxRecDepth 16384 in
def ZBX : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zla : ZL := (ZBX.map (ZM true ZsB),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAM : ZH true ZgL ZcN Zla := ZF (Zw Zuo (by decide +kernel)) (by decide +kernel)
def ZAN : List Nat := [4,8,32,64,128,1024,2048,8192]
def ZAO : List Nat := [1,2,16,256,512,4096,16384,32768]
def ZyZ := Zg Zla.cuts
def Zza := Zg (Zla.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzb : ZJ true ZgL ZcN ZyX Zla 1 1 255 8 8 256 72340172838076673 18446744073709551615 ZAN ZAO ZyZ Zza := ZA ZkZ ZAM (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBY : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjY : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzc : Zq true ZcN 4 ZjY := Zj (nl := 0) (nx := []) (Zb ZBY 2 [1504]) Zzb (Zr true ZcN 3) rfl rfl (by decide +kernel)
def ZDc := Zg ZjY
set_option maxRecDepth 16384 in
lemma ZDd : 1 = ZjY.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBZ : ZS true ZgL ZcN 5 := Zt ZkZ Zzc (by decide +kernel)

def ZdC : Nat := 16918593107414149834
def ZjZ : List Nat := [0,1,2,3]
def Zzd : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
lemma Zka : Zx ZdC ZjZ Zzd = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zze : List ZG := []
lemma Zup : ∀ p ∈ Zze, Zd true ZjZ ZdC p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZCa : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zlb : ZL := (ZCa.map (ZM true Zze),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAP : ZH true ZjZ ZdC Zlb := ZF (Zw Zup (by decide +kernel)) (by decide +kernel)
def ZAQ : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def ZAR : List Nat := [1,4,16,32,256,1024,4096]
def Zzf := Zg Zlb.cuts
def Zzg := Zg (Zlb.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzh : ZJ true ZjZ ZdC Zzd Zlb 0 0 127 9 7 128 72624976668147841 9223372036854775807 ZAQ ZAR Zzf Zzg := ZA Zka ZAP (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCb : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zkb : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzi : Zq true ZdC 3 Zkb := Zj (nl := 0) (nx := []) (Zb ZCb 0 []) Zzh (Zr true ZdC 2) rfl rfl (by decide +kernel)
def ZDe := Zg Zkb
set_option maxRecDepth 16384 in
lemma ZDf : 1 = Zkb.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsC : ZS true ZjZ ZdC 4 := Zt Zka Zzi (by decide +kernel)

def ZbM : Nat := 7957419012188434030
def Zdb : List Nat := [0,1,2]
def Ztu : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
lemma ZiA : Zx ZbM Zdb Ztu = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zuq : Zd true Zdb ZbM (240,3,[0,1],false) := Zo (w := 4) ZiA Zcq ZdB (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlc : List ZG := [(240,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsD : ∀ p ∈ Zlc, Zd true Zdb ZbM p := by
  intro p hp
  simp only [Zlc, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zuq
set_option maxRecDepth 16384 in
def ZAS : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiB : ZL := (ZAS.map (ZM true Zlc),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzj : ZH true Zdb ZbM ZiB := ZF (Zw ZsD (by decide +kernel)) (by decide +kernel)
def Zzk : List Nat := [2,4,8,32,64]
def Zzl : List Nat := [1,16,128]
def Zur := Zg ZiB.cuts
def Zus := Zg (ZiB.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zut : ZJ true Zdb ZbM Ztu ZiB 1 1 7 5 3 8 4681 32767 Zzk Zzl Zur Zus := ZA ZiA Zzj (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAT : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgM : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuu : Zq true ZbM 3 ZgM := Zj (nl := 0) (nx := []) (Zb ZAT 2 [480]) Zut (Zr true ZbM 2) rfl rfl (by decide +kernel)
def ZCc := Zg ZgM
set_option maxRecDepth 16384 in
lemma ZCd : 1 = ZgM.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAU : ZS true Zdb ZbM 4 := Zt ZiA Zuu (by decide +kernel)

def Zcr : Nat := 12442509728149187756
def ZdW : List Nat := [0,1,2]
def Ztv : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zbh : Zx Zcr ZdW Ztv = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Ztw : List ZG := []
lemma ZsE : ∀ p ∈ Ztw, Zd true ZdW Zcr p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAV : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiC : ZL := (ZAV.map (ZM true Ztw),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzm : ZH true ZdW Zcr ZiC := ZF (Zw ZsE (by decide +kernel)) (by decide +kernel)
def Zzn : List Nat := [4,8,32,128]
def Zzo : List Nat := [1,2,16,64]
def Zuv := Zg ZiC.cuts
def Zuw := Zg (ZiC.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zux : ZJ true ZdW Zcr Ztv ZiC 0 0 15 4 4 16 4369 65535 Zzn Zzo Zuv Zuw := ZA Zbh Zzm (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAW : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgN : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuy : Zq true Zcr 2 ZgN := Zj (nl := 0) (nx := []) (Zb ZAW 0 []) Zux (Zr true Zcr 1) rfl rfl (by decide +kernel)
def ZCe := Zg ZgN
set_option maxRecDepth 16384 in
lemma ZCf : 1 = ZgN.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZbN : ZS true ZdW Zcr 3 := Zt Zbh Zuy (by decide +kernel)

def Zcs : Nat := 3327647950551526958
def ZdX : List Nat := [0,1,2]
def Ztx : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
lemma Zam : Zx Zcs ZdX Ztx = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zty : List ZG := []
lemma ZsF : ∀ p ∈ Zty, Zd true ZdX Zcs p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAX : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiD : ZL := (ZAX.map (ZM true Zty),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzp : ZH true ZdX Zcs ZiD := ZF (Zw ZsF (by decide +kernel)) (by decide +kernel)
def Zzq : List Nat := [2,4,8,32]
def Zzr : List Nat := [1,16,64,128]
def Zuz := Zg ZiD.cuts
def ZuA := Zg (ZiD.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuB : ZJ true ZdX Zcs Ztx ZiD 0 0 15 4 4 16 4369 65535 Zzq Zzr Zuz ZuA := ZA Zam Zzp (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAY : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgO : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuC : Zq true Zcs 2 ZgO := Zj (nl := 0) (nx := []) (Zb ZAY 0 []) ZuB (Zr true Zcs 1) rfl rfl (by decide +kernel)
def ZCg := Zg ZgO
set_option maxRecDepth 16384 in
lemma ZCh : 1 = ZgO.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zas : ZS true ZdX Zcs 3 := Zt Zam ZuC (by decide +kernel)

def ZbO : Nat := 1880844493789993498
def Zdc : List Nat := [0,1,2]
def Ztz : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zdd : Zx ZbO Zdc Ztz = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuD : Zd true Zdc ZbO (51,3,[0,2],false) := Zo (w := 0) Zdd Zcq ZdB (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zld : List ZG := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsG : ∀ p ∈ Zld, Zd true Zdc ZbO p := by
  intro p hp
  simp only [Zld, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuD
set_option maxRecDepth 16384 in
def ZAZ : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiE : ZL := (ZAZ.map (ZM true Zld),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzs : ZH true Zdc ZbO ZiE := ZF (Zw ZsG (by decide +kernel)) (by decide +kernel)
def Zzt : List Nat := [2,8,16]
def Zzu : List Nat := [1,4,32,64,128]
def ZuE := Zg ZiE.cuts
def ZuF := Zg (ZiE.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuG : ZJ true Zdc ZbO Ztz ZiE 1 1 31 3 5 32 1057 32767 Zzt Zzu ZuE ZuF := ZA Zdd Zzs (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBa : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgP : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuH : Zq true ZbO 3 ZgP := Zj (nl := 0) (nx := []) (Zb ZBa 2 [480]) ZuG (Zr true ZbO 2) rfl rfl (by decide +kernel)
def ZCi := Zg ZgP
set_option maxRecDepth 16384 in
lemma ZCj : 1 = ZgP.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zle : ZS true Zdc ZbO 4 := Zt Zdd ZuH (by decide +kernel)

def ZV : Nat := 171042811995466376
def Zae : List Nat := [0,1,2,3,4]
def ZtA : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
lemma Zah : Zx ZV Zae ZtA = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuI : Zd true Zae ZV (252645135,6,[0,4,1,3],false) := Zo (w := 0) Zah ZjI Zyf (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuJ : Zd true Zae ZV (858993459,6,[0,3,4,2],false) := Zo (w := 0) Zah ZkS ZBN (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuK : Zd true Zae ZV (2863311530,6,[1,3,2,4],false) := Zo (w := 1) Zah ZkU ZBQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuL : Zd true Zae ZV (4042322160,6,[1,0,3,4],false) := Zo (w := 4) Zah ZjS ZyJ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuM : Zd true Zae ZV (16711935,5,[1,4,0,2],false) := Zo (w := 0) Zah ZkZ ZBZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuN : Zd true Zae ZV (4294901760,4,[3,2,0,1],true) := Zo (w := 16) Zah Zka ZsC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuO : Zd true Zae ZV (13369548,4,[0,4,2],false) := Zo (w := 2) Zah ZiA ZAU (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuP : Zd true Zae ZV (168430090,5,[1,3,4],false) := Zo (w := 1) Zah Zdy ZjH (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuQ : Zd true Zae ZV (808464432,5,[0,3,4],false) := Zo (w := 4) Zah Zdz ZjP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuR : Zd true Zae ZV (858980352,3,[2,3,0],true) := Zo (w := 16) Zah Zbh ZbN (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsH : Zd true Zae ZV (572662306,3,[3,4,2],false) := Zo (w := 1) Zah Zam Zas (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsI : Zd true Zae ZV (3233857728,4,[0,3,4],false) := Zo (w := 6) Zah Zdd Zle (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsJ : Zd true Zae ZV (12583104,3,[0,4],false) := Zo (w := 6) Zah Zcq ZdB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsK : Zd true Zae ZV (11141290,3,[1,4,2],false) := Zo (w := 1) Zah Zam Zas (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsL : Zd true Zae ZV (202116108,3,[0,4,3],false) := Zo (w := 2) Zah Zam Zas (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlf : List ZG := [(252645135,6,[0,4,1,3],false),(858993459,6,[0,3,4,2],false),(2863311530,6,[1,3,2,4],false),(4042322160,6,[1,0,3,4],false),(16711935,5,[1,4,0,2],false),(4294901760,4,[3,2,0,1],true),(13369548,4,[0,4,2],false),(168430090,5,[1,3,4],false),(808464432,5,[0,3,4],false),(858980352,3,[2,3,0],true),(572662306,3,[3,4,2],false),(3233857728,4,[0,3,4],false),(12583104,3,[0,4],false),(11141290,3,[1,4,2],false),(202116108,3,[0,4,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsM : ∀ p ∈ Zlf, Zd true Zae ZV p := by
  intro p hp
  simp only [Zlf, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZuI
  · exact ZuJ
  · exact ZuK
  · exact ZuL
  · exact ZuM
  · exact ZuN
  · exact ZuO
  · exact ZuP
  · exact ZuQ
  · exact ZuR
  · exact ZsH
  · exact ZsI
  · exact ZsJ
  · exact ZsK
  · exact ZsL
set_option maxRecDepth 16384 in
def ZBb : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(1,1,2)]),(2,[(1,1,3)]),(0,[(1,1,3)]),(3,[(1,2,3)]),(5,[]),(2,[(3,1,3)]),(6,[]),(1,[(3,1,2)]),(0,[(2,1,3)]),(3,[(3,2,3)]),(3,[(0,0,1)]),(7,[]),(8,[]),(1,[(0,1,2)]),(7,[(0,1,2)]),(8,[(0,1,2)]),(9,[]),(7,[(1,1,2)]),(8,[(1,1,2),(0,0,3)]),(2,[(2,1,3),(1,0,4)]),(2,[(2,1,3)]),(2,[(3,1,3),(1,0,4)]),(7,[(3,1,2),(1,0,3)]),(8,[(3,1,2)]),(7,[(3,1,2)]),(2,[(2,0,3)]),(2,[(2,0,3),(1,1,4)]),(1,[(3,0,2)]),(2,[(0,0,3)]),(7,[(0,0,2)]),(8,[(3,0,2)]),(10,[]),(7,[(2,0,2)]),(11,[]),(7,[(2,0,2),(1,1,3)]),(11,[(3,1,2)]),(12,[]),(7,[(3,1,2),(2,0,3)]),(0,[(3,1,3)]),(0,[(1,2,3)]),(2,[(1,0,1)]),(0,[(1,2,3),(0,0,4)]),(1,[(0,0,3),(0,0,1)]),(0,[(3,2,3)]),(2,[(3,0,1)]),(0,[(3,2,3),(1,1,4)]),(0,[(3,2,3),(2,1,4)]),(0,[(1,1,2)]),(2,[(1,0,3)]),(0,[(2,1,2)]),(2,[(3,0,3)]),(2,[(2,1,3),(1,2,4)]),(0,[(3,1,3),(1,2,4)]),(1,[(2,0,1)]),(13,[]),(1,[(0,0,2),(1,1,4)]),(1,[(0,0,2)]),(14,[]),(3,[(0,1,3)]),(1,[(0,0,2),(2,1,4)]),(7,[(2,1,2)]),(1,[(0,0,1)]),(7,[(1,0,1)]),(7,[(3,0,1)]),(7,[(3,0,1),(1,2,3)]),(7,[(3,0,1),(2,2,3)]),(7,[(1,0,2)]),(7,[(3,0,2)]),(7,[(2,1,2),(1,0,3)])]
set_option maxRecDepth 16384 in
def ZiF : ZL := (ZBb.map (ZM true Zlf),[],[[]],[3,7,9,11,13,15,16,17,18,19,20,22,25],[0,1,2,4,5,6,8,10,12,14,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzv : ZH true Zae ZV ZiF := ZF (Zw ZsM (by decide +kernel)) (by decide +kernel)
def Zzw : List Nat := [8,128,512,2048,8192,32768,65536,131072,262144,524288,1048576,4194304,33554432]
def Zzx : List Nat := [1,2,4,16,32,64,256,1024,4096,16384,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZuS := Zg ZiF.cuts
def ZuT := Zg (ZiF.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zcc : ZJ true Zae ZV ZtA ZiF 75 75 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) Zzw Zzx ZuS ZuT := ZA Zah Zzv (by decide +kernel)
set_option maxRecDepth 16384 in
def ZdY : List (List Nat) := [[42,17,22,12,18,23,30,11,60,20,3,63,37,13,39,29],[66,26,10,2,28,7,36,62,56,68,46,54,72,69,35,5],[1,75,76,44,34,77,78,79,59,73,81,80,82,6,31,83],[61,86,85,87,84,74,88,89,93,27,90,91,92,4,64,45],[53,97,94,98,100,102,101,95,96,38,99,47,70,49,106,105],[25,103,104,50,19,8,32,107,14,55,108,24,71,40,0,110],[111,109,113,112,16,114,120,122,121,130,126,127,129,128,125,131],[132,136,134,123,135,124,133,115,119,118,116,117,58,146,153,141],[137,139,165,174,147,144,160,166,175,140,138,151,148,167,145,164],[162,152,173,172,180,178,177,154,159,155,156,161,163,157,158,181],[171,142,149,179,176,170,169,143,150,168,33,65,51,57,182,185],[184,186,9,183,48,52,41,43,192,191,208,235,193,221,226,195],[206,197,223,198,15,233,21,216,218,217,209,187,231,229,194,196],[224,228,227,199,230,211,214,203,212,215,189,213,225,190,219,204],[210,67,201,205,234,207,202,188,200,232,220,222]]
set_option maxRecDepth 16384 in
def ZgQ : List (List Nat) := [[w21,w92,w15,w2,w5],[w92,w15,w2,w5,w42],[w21,w44,w121,w2,w0],[w21,w44,w1,w106,w0],[w21,w121,w15,w2,w4],[w21,w15,w1,w106,w4],[w179,w44,w1,w2,w0],[w180,w58,w4,w5,w0],[w181,w1,w4,w0,w42],[w182,w58,w4,w5,w0],[w44,w58,w93,w5,w0],[w44,w58,w73,w5,w0],[w212,w94,w2,w5,w0],[w54,w21,w180,w4,w5],[w156,w56,w1,w2,w5],[w21,w15,w1,w213,w4],[w214,w44,w58,w5,w0],[w215,w44,w2,w5,w0],[0x55aaff0055aaff00,w1,w2,w4,w0],[w56,w58,w2,w5,w0],[w56,w121,w2,w5,w0],[w56,w1,w2,w5,w128],[w56,w1,w106,w5,w0],[w56,w1,w73,w5,w0],[w216,w44,w58,w5,w0],[w92,w58,w2,w5,w0],[w92,w94,w2,w5,w0],[w1,w217,w93,w4,w0],[w56,w1,0xccdfccccccdfcccc,w5,w0],[w56,w1,0xecccffccecccffcc,w5,w0],[0x5f5f13005f5f1300,w1,w2,w5,w0],[0xa0a0ffeca0a0ffec,w1,w2,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuU : Zq true ZV 4 ZgQ := Zj (nl := 0) (nx := []) (Zb ZdY 4 [544]) Zcc (Zr true ZV 3) rfl rfl (by decide +kernel)
def ZuV := Zg ZgQ
set_option maxRecDepth 16384 in
lemma ZuW : 32 = ZgQ.length := rfl
set_option maxRecDepth 16384 in
def ZgR : List (List Nat) := [[w54,w21,w15,w2,w4,w5],[w21,w120,w1,w2,w0,w42],[w21,w88,w1,w4,w0,w42],[w21,w44,w1,w2,w0,w42],[w21,w15,w1,w2,w4,w42],[w86,w70,w1,w2,w5,w0],[w86,w58,w2,w4,w5,w0],[w86,w1,w2,w4,w97,w0],[w54,w21,w70,w1,w2,w5],[w54,w21,w53,w1,w2,w4],[w54,w21,w1,w2,w4,w46],[w54,w129,w15,w2,w5,w0],[w71,w21,w44,w1,w2,w0],[w71,w21,w15,w1,w2,w4],[w81,w21,w70,w1,w2,w0],[w81,w58,w2,w4,w5,w0],[w81,w94,w2,w4,w5,w0],[w218,w15,w2,w4,w5,w0],[w21,w70,w15,w1,w2,w5],[w21,w53,w44,w1,w2,w0],[w21,w53,w15,w1,w2,w4],[w21,w53,w1,w2,w13,w0],[w21,w44,w1,w2,w46,w0],[w21,w15,w1,w2,w4,w46],[w21,w94,w1,w2,w4,w0],[w21,w1,w2,w13,w46,w0],[w21,w1,w2,w4,w97,w0],[w21,w1,w73,w4,w0,w42],[w70,w15,w1,w2,w5,w42],[0x88aa000088aa0000,w1,w2,w4,w5,w0],[w44,w1,w2,w32,w0,w42],[w92,w15,w2,w5,w0],[w58,w15,w2,w4,w5,w0],[0xaa880000aa880000,w1,w2,w4,w5,w0],[w54,w21,w1,w93,w4,w5],[w54,w21,w1,w2,w183,w5],[w54,w21,w1,w73,w4,w5],[w54,w1,w2,w130,w4,w5],[w54,w1,w73,w4,w5,w0],[w71,w56,w1,w2,w5,w0],[w156,w44,w1,w2,w5,w0],[w86,w129,w1,w2,w5,w0],[w86,w184,w1,w2,w4,w0],[w86,w1,w93,w4,w5,w0],[w86,w1,w73,w4,w5,w0],[w81,w21,w58,w2,w4,w0],[w81,w21,w1,w93,w4,w0],[w81,w21,w1,w73,w4,w0],[w21,w129,w15,w1,w2,w5],[w21,w184,w15,w1,w2,w4],[w21,w56,w1,w2,w5,w0],[w21,w219,w1,w2,w4,w0],[w21,w44,w58,w2,w5,w0],[w21,w44,w1,w93,w5,w0],[w21,w44,w1,w73,w5,w0],[w21,w92,w1,w2,w5,w0],[w21,w6,w1,w93,w4,w0],[w21,w58,w15,w2,w4,w5],[w21,w121,w1,w2,w4,w0],[w21,w15,w1,w93,w4,w5],[w21,w15,w1,w2,w4,w97],[w21,w15,w1,w73,w4,w5],[w21,w220,w1,w2,w4,w0],[w21,w1,w93,w13,w5,w0],[w21,w1,w106,w4,w0],[w21,w1,w73,w13,w5,w0],[w179,w1,w2,w4,w0],[w129,w15,w1,w2,w5,w42],[w129,w1,w2,w5,w97,w0],[w70,w58,w1,w2,w5,w0],[w70,w94,w1,w2,w5,w0],[w70,w1,w2,w5,w107,w0],[w70,w1,w2,w5,w221,w0],[w70,w1,w2,w5,w97,w0],[w185,w15,w1,w2,w5,w42],[w185,w94,w1,w2,w5,w0],[w88,w92,w5,w0],[w53,w56,w1,w2,w5,w0],[w53,w1,w2,w4,w107,w0],[w122,w56,w1,w2,w5,w0],[w56,w1,w2,w32,w5,w0],[w56,w1,w2,w5,w46,w0],[w56,w1,w2,w5,w0,w24],[w56,w1,w2,w5,w0,w42],[w27,w94,w4,w5,w0],[w44,w58,w2,w5,w0],[w44,w121,w2,w5,w0],[w44,w1,w2,w130,w5,w0],[w44,w1,w2,w5,w128,w0],[w44,w1,w2,w5,w0,w138],[w44,w1,w106,w5,w0],[w44,w1,w73,w5,w0],[w92,w1,w2,w5,w0,w42],[w35,w1,w2,w4,w97,w0],[w58,w1,w93,w4,w5,w0],[w58,w1,w73,w4,w5,w0],[w121,w15,w2,w4,w5,w0],[w15,w1,w2,w130,w4,w5],[w15,w1,w2,w4,w5,w138],[w15,w1,w106,w4,w5,w0],[w15,w1,w73,w4,w5,w0],[w94,w1,w2,w4,w32,w0],[w1,w2,w130,w13,w5],[w1,w2,w130,w13,w5,w0],[w1,w2,w13,w5,w128,w0],[w1,w2,w13,w5,w138],[w1,w2,w4,w32,w97,w0],[w1,w2,w4,w107,w46,w0],[w1,w2,w183,w5,w107,w0],[w1,w2,0xf0f0ff00f0f0ff00,w5,w0],[w1,w106,w13,w5,w0],[w1,w73,w13,w5,w0],[w54,w222,w1,w4,w5,w0],[0x22aaaa0022aaaa,w1,w2,w4,w5,w0],[0x5f0000005f0000,w56,w1,w2,w5,w0],[0xa000aa00a000aa,w92,w1,w2,w5,w0],[w86,w1,0xcc44cccccc44cccc,w4,w5,w0],[w86,w1,w223,w4,w5,w0],[w21,w179,w1,w2,w4,w0],[w21,w180,w1,w4,w5,w0],[w21,w181,w1,w4,w5,w0],[w21,w182,w1,w4,w5,w0],[w21,w224,w1,w4,w5,w0],[w21,w1,w217,w2,w4,w0],[w225,w88,w1,w4,w0],[w225,w1,w2,w4,w0],[0xa0a0a000a0a0a00,w94,w1,w2,w5,w0],[0xf0a0f000f0a0f00,w1,w2,w5,w97,w0],[0x1313000013130000,w56,w1,w2,w5,w0],[w214,w58,w1,w4,w5,w0],[w215,w1,w2,w4,w5,w0],[w181,w1,w4,w5,w0],[w222,w1,w4,w5,w107,w0],[0x3300bbaa3300bbaa,w1,w2,w4,w5,w0],[0x5544ffcc5544ffcc,w1,w2,w4,w5,w0],[0x5577000055770000,w1,w2,w4,w5,w0],[w108,0x8800cccc8800cccc,w1,w4,w5,w0],[0x5f0000005f000000,w56,w1,w2,w5,w0],[w56,0xa000ff00a000ff00,w1,w2,w5,w0],[w56,w1,w2,0xdfdfccccdfdfcccc,w5,w0],[w56,w1,w2,w5,0xff5fff00ff5fff00,w0],[0x5f5f4c4c5f5f4c4c,w1,w2,w5,w0],[w226,w1,w2,w5,w0],[w226,w1,w2,w5,w0,w42],[w216,w58,w1,w4,w5,w0],[0x8888aa888888aa88,w1,w4,w5,w0],[0x8888ff888888ff88,w1,w4,w5,w0],[w182,w1,w4,w5,w0],[w224,w1,w4,w5,w0],[w212,w1,w2,w5,w0,w42],[w92,w1,w2,w5,0xffa0ffaaffa0ffaa,w0],[0xa0a0ffa0a0a0ffa0,w1,w2,w5,w0],[w15,w1,w2,0xdd00ff00dd00ff00,w4,w0],[w15,w1,w2,w4,0xff22ff00ff22ff00,w0],[w15,w1,w223,w4,w5,w0],[w15,w1,w213,w4,w5,w0],[0xaaaa0022aaaa0022,w1,w2,w4,w5,w0],[0xaaaa2200aaaa2200,w1,w2,w4,w5,w0],[w1,0xbbaa3300bbaa3300,w2,w4,w5,w0],[w1,0xcc00cc88cc00cc88,w4,w5,w107,w0],[w1,w2,w4,w5,0xffcc5544ffcc5544,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuX : Zq true ZV 5 ZgR := Zj (nl := 32) (nx := ZuV) (Zb ZdY 391 [0xe15d5d3405c34d5c,0x46c0e03320dbcfc1,0xd4b4b22ccac44b22,0x11e01e1fc37c05d5,0xf50b00bbd666c7c1,0x40cd43b5c31fbb60,0xc0ed21b5d9b07fdd,0x6da3bb80f70f1fd6,0xf146ded3b7d1b7d,0x3ccac3a0f6c00409,0xbc020020e020eded,0xc220fc02201e20d0,0xf5b5b0290f5b5b7,0xde028d555b5b042b,0xcdd0f1c0f41e01e1,0xe61e202f5338ce0f,0xf4e01f00ff0f70f0,0x7fac0097f0e0fbc0,0x17f17fd0f3b10faa,0x60f0e14f3b3b441f,0x80f0e9bbc051f51f,0xd1b0f7c05b5beded,0xe0b6d9d027d1d02d,0xf200b0d201e0bcc0,0xe4b0e0b4b01e12,0xb0440e7b4e11f4b0,0xb0e7b4ead2e201e5,0xbb61fbb10b2e03e9,0x1d1b0e02045d3009,0xf209d9b2b2b4d3bd,0x2e1b30e22f331ba0,0x232eb1f223b7f22f,0xf9d23c102f8d12e,0x34d0c7f9e1b10f30,0xbb71f63eded10034,0x1d05c5e53bbb5c1e,0x21e51f3e28800f0f,0xe9b09b009b9b001e,0x20f041e058d554b6,0x327f27f32f32f20f,0x200b00b00b00b07f,0x102f02f100b0bfd,3]) Zcc ZuU ZuW rfl (by decide +kernel)
def ZuY := Zg ZgR
set_option maxRecDepth 16384 in
lemma ZuZ : 161 = ZgR.length := rfl
set_option maxRecDepth 16384 in
def ZgS : List (List Nat) := [[w54,w15,w2,w4,w5,w0],[w21,w1,w2,w4,w5,w0,w42],[w21,w1,w2,w4,w0,w42],[w227,w1,w2,w4,w5,w0],[w86,w1,w2,w4,w5,w0],[w54,w21,w1,w2,w4,w5],[w54,w21,w1,w2,w4,w5,w0],[w54,w70,w1,w2,w5,w0],[w54,w53,w1,w2,w4,w5,w0],[w54,w1,w2,w4,w32,w5,w0],[w54,w1,w2,w4,w5,w46,w0],[w54,w1,w2,w4,w5,w42],[w71,w21,w1,w2,w4,w0],[w71,w27,w1,w4,w5,w0],[w71,w44,w1,w2,w5,w0],[w71,w15,w1,w2,w4,w5,w0],[w71,w1,w2,w13,w5,w0],[w81,w21,w1,w2,w4,w5,w0],[w81,w21,w1,w2,w4,w0],[w81,w70,w1,w2,w5,w0],[w81,w1,w2,w4,w32,w0],[w81,w1,w2,w4,w5,w0,w42],[w21,w120,w1,w2,w5,w0],[w21,w70,w1,w2,w5,w0],[w21,w88,w1,w4,w5,w0],[w21,w53,w1,w2,w4,w0],[w21,w27,w1,w4,w5,w0],[w21,w44,w1,w2,w5,w0],[w21,w6,w1,w2,w4,w0],[w21,w15,w1,w2,w4,w5],[w21,w15,w1,w2,w4,w5,w0],[w21,w1,w2,w13,w5,w0],[w21,w1,w2,w4,w5,w0],[w21,w1,w2,w4,w46,w0],[w120,w1,w2,w5,w0,w42],[w70,w88,w1,w5,w0],[w70,w15,w1,w2,w5,w0],[w70,w1,w2,w5,w0,w42],[w88,w1,w4,w5,w0,w42],[w53,w44,w1,w2,w5,w0],[w53,w15,w1,w2,w4,w5,w0],[w53,w1,w2,w13,w5,w0],[w122,w44,w1,w2,w5,w0],[w122,w15,w1,w2,w4,w5,w0],[w122,w1,w2,w13,w5,w0],[w27,w1,w4,w32,w5,w0],[w27,w1,w4,w5,w0,w42],[w44,w1,w2,w32,w5,w0],[w44,w1,w2,w5,w46,w0],[w44,w1,w2,w5,w0,w24],[w44,w1,w2,w5,w0,w42],[w15,w1,w2,w4,w32,w5,w0],[w15,w1,w2,w4,w5,w46,w0],[w15,w1,w2,w4,w5,w0,w24],[w15,w1,w2,w4,w5,w0,w42],[w15,w1,w2,w4,w5,w42],[w1,w2,w13,w32,w5,w0],[w1,w2,w13,w5,w46,w0],[w1,w2,w13,w5,w0,w24],[w1,w2,w13,w5,w0,w42],[w1,w2,w4,w32,w0,w42],[w1,w2,w4,w5,w0,w42],[w227,w81,w1,w2,w4,w5,w0],[w54,w1,w2,w4,0xff005500ff005500,w5,w0],[w54,w1,w2,w4,w5,w107,w0],[w54,w1,w2,w183,w5,w0],[w156,w1,w2,w4,w5,w0],[w86,w81,w1,w2,w4,w5,w0],[w86,w21,w1,w2,w4,w5,w0],[w86,w15,w1,w2,w4,w5,w0],[w218,w1,w2,w4,w5,w0],[w21,w58,w1,w2,w4,w5,w0],[w21,w1,w93,w4,w5,w0],[w21,w1,w73,w4,w5,w0],[w129,w15,w1,w2,w5,w0],[w185,w1,w2,w5,w0,w42],[0x2222000022220000,w15,w1,w2,w4,w5,w0],[w88,w1,w228,w4,w5,w0],[w88,w1,w4,w5,w0,w229],[w184,w15,w1,w2,w4,w5,w0],[w108,w1,w2,w4,w5,w0],[w56,w1,w2,w5,w0],[0x8888aaaa8888aaaa,w1,w2,w4,w5,w0],[w219,w1,w2,w4,w5,w0],[w92,w1,w2,w5,w0],[w35,w15,w1,w2,w4,w5,w0],[w58,w1,w2,w4,w5,w0],[w121,w1,w2,w4,w5,w0],[w15,w1,w2,0xeeeecccceeeecccc,w4,w5,w0],[w15,w1,w2,w4,w5,w97,w0],[w220,w1,w2,w4,w5,w0],[w89,w1,w2,w4,w5,w0],[w94,w1,w2,w4,w5,w0],[w94,w1,w2,w4,w5,w0,w42],[w1,w2,w130,w4,w5,w0],[w1,w2,w228,w4,w5,w0],[w1,w2,0xf0f0f000f0f0f000,w5,w0,w42],[w1,w2,w4,w5,w107,w0],[w1,w2,w4,w5,w221,w0],[w1,w2,w4,w5,w97,w0],[w1,w2,w4,w5,w128,w0],[w1,w2,w4,w5,w0,0xffff00aaffff00aa],[w1,w2,w4,w5,w0,w229],[w1,w2,w4,w5,w0,w138],[w1,w2,w4,w5,w0,w29],[w1,w106,w4,w5,w0],[w1,w73,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zva : Zq true ZV 6 ZgS := Zj (nl := 161) (nx := ZuY) (Zb ZdY 1780 [0x6c220e16d11e20ea,0xc22e02a0f1e06020,0x257e2f0f2cc7cbca,0x1e50e2720e50e43e,0xe7f0e3d7f47fc0e2,0x80d2e68851d1e644,0x2f0e8232642f76c8,0x6099d7d3e72262f5,0xe1224d66c272f22,0x1225e10224f2e212,0xb00432f7f34d20e,0x7227909d82f2334f,0xd08f332337f0b443,0xe5224e50e82e2527,0x54f044f18f02720,0x8d0200203e264f0,0xe6b8b0e228f3e2bd,0x332f32f30e92f331,0xc00231e20e6b220e,0xf0e01e6b1e8c38f8,0xe8c00ab0e040e074,0x4f58d0e06b6ba2f0,0xe5bbd08c5530fcb8,0x7f8c040e047f0e01,0x7721e03e5b220e05,0xe70e3dc3fd0e855,0xfb2f0e782281e3a2,0x17e0cd4e633d2fc2,0xe103e194f220d1,0x87004e920e81e3cd,0x5e6701100f55778,0x4e6071e07c0e4b2e,0xa4f110d3e07c0e0,0xe0e2f0e0220e4b2e,0x20e04dddcd004b60,0x5e61e358f348f300,0x3ac004e63371e3ac,0x3f2f0e30e2b30e23,0x39dc0f070f32b223,0x78f2b68f8b0d0f2b,0x2b2b1e3225e61e2b,0x703f6e623234b4e6,0x3f3bc4f3b13f4b4f,0xe733f61e0abbc442,0x88f8d0bc070f60f3,0x320e370e343f30e5,0xf53f0e731e704e63,0x383f666c5cc73f63,0xc0f80f3e73a3f93f,0xf06cbd4fc1f990e7,0x21e6bdccdd66c3b0,0x1e644f4f067f0e4f,0xb4bd0f90f7e60022,0xb2e31e7202000e64,0x4c4c7b7b1ed1f0e2,0xc7b4c98fd1f335e7,0x330e2b30e2b334c4,0x7d80f3b3f060f32b,0x5521e090f32b1e0,0x7c07c4e07e52e055,0x44113e405f18e400,0x130f7e11e01e19e0,0xd15f04000e21131f,0x25f0dd61f123e100,0x35f261f0257f2055,0xe53e32e2024e0122,0x33ac3ac2e02e5006,0x45f2e01e81f1e21f,0xf65f0e21f4455f3b,0x8f370f042e081f81,0xb4385f75f71f3a,0xf20e04e0b1e2cc0f,0xe03e2cb5fa5f0095,0xedb1ee1fd0f00e42,0xbdbc5fe1f0e44e01,0xb430e20edb42e0d,0xec441e04e0b1eec0,0x2e91f0e30e42e02e,0xe322370e3b8fae9,0x23e5d5f22eab1e2d,0x90e270e2392f23e5,0x41f076e05e9e5f4e,0xfbf5f5e40f0e3b00,0x43e02efb06f3b0e,0xe3bc3f3b16f60f1e,0xb3e50f26f50f50f1,0x4e0440e03e0cc8f3,0x8fd8f3e536f2e544,0xc041f0043b45eabe,0x346f0e700900bc7b,0x33f1f00b0b4710fa,0xb0b0b480fa56ff8f,0x61f526b0530f1bbb,0x51e866f522cc30f1,0xe94e09e9cc776f4e,0x3e07eeb022061e03,0x2286f90f1e03e0b4,0xe02e42e20e07e1c0,0x60e23e03e29e5221,0x204e296f041f01e2,0xb1e2d7eab0044f20,0x4c77f77f3ea1f7b7,0x6000f70e7b4c7b0e,0x2687f270e2790886,0x112e21272209f232,0xf21e1223e10287f0,0xe01e22e319f11242,0xf321e30e420e8c20,0xdc3fd2235e22e0c3,0x3ffc78b0f2b01885,0xf69cb29fc1f3e3fd,0x1e90e7be004f1df3,0xe09910f0e01e900,0x2002bb6fa6f7fc1,0xb1be3f53fb2f03f7,0xb00221e4b0e0b6f1,0xfd2f43f4b23f39f2,0x204bf4f1e2b62f73,0xe2ba6f9b9bd3f20,0x13f049f0e0a0f1e0,0xe4f0052f63fc2f00,0x1f130f0e100a0f00,0xfc6f0400416d0e13,0x83f66f16d3e10f3,0x6f276f020e52259f,0xf69f2e2024e0522d,0x332e1b00bcb31b79,0x3b3c3e39e3c31b1b,0x3be0f8e1b3e30e1b,0x1b3e33b3b2ee0f3b,0xe530fcb99f53389f,0xe31e7a3f04f005b0,0x10e04e67e044a9f2,0xfd9fbbc9fb9fbb3e,0xfbb01fe10aff9fe9,0x5fbb26fbb65fbbf5,0xb3333fa2f36fe5fc,0xdbdb0e33e28e01ed,0xedc0e80e20e322,0x33e8331e82271f8e,0x1af04e4f2f002cdc,0xe101105f09e102af,0xf025f05e41e131f2,0x7fc3e6f09710f7e2,0x53e62004af0443af,0xffd0e7b4f2e60e95,0x8e01efb33a4f66c1,0xeb330efb5af22f1f,0x30eeb56f1e006feb,0x43cbb3f00eb36af3,0x1de6fc6f530f100b,0x40e85593f30f5b5b,0x56b6b5e01e5b2e04,0xb7b54f1e05b24e85,0xb5e01e1c0e31e0c7,0xb330c0c331e0c0ec,0xe201c3cb1e07b7,0xe70e5007af1e520,0x2200f2e5d5f25500,0x288505f0f96f35f5,0x171f32bf0fd6f51e,0xe382f85f055f18af,0xf3e04e4b1e32b2b2,0xef6fbe9c1e0b5fa5,0x5bb3c3e33ebb1e30,0x70e260e21e03e29e,0x34349af434f37f7e,0xe91e224f2e63aaf,0xe894f1e988438e83,0xf5e53430e5d7e574,0xb0f46f1d715f50ba,0x1f016f391f6b6b55,0x86f6e01b1bcaf1f,0xc2231e24227e6b6e,0x3e820e8424225c25,0xb37e232237e3d255,0x220f7b7b5c25c7b7,0x327b7bdaf23e320f,0x17b7beaf275f045f,0xe0120e3b95f24e3b,0x3e27e50e7b3e4c25,0xaf00e23e322e03e5,0xd2284f5e074f2e0f,0x64f6e047fde0ada,0xbd4f5e0c4f2e00bf,0xe067fde09b9b72f9,5]) Zcc ZuX ZuZ rfl (by decide +kernel)
def Zvb := Zg ZgS
set_option maxRecDepth 16384 in
lemma Zvc : 107 = ZgS.length := rfl
set_option maxRecDepth 16384 in
def ZgT : List (List Nat) := [[w54,w1,w2,w4,w5,w0],[w71,w1,w2,w4,w5,w0],[w81,w1,w2,w4,w5,w0],[w21,w1,w2,w4,w5,w0],[w120,w1,w2,w5,w0],[w70,w1,w2,w5,w0],[w88,w1,w2,w4,w5,w0],[w88,w1,w4,w5,w0],[w53,w1,w2,w4,w5,w0],[w122,w1,w2,w4,w5,w0],[w27,w1,w4,w5,w0],[w44,w1,w2,w5,w0],[w6,w1,w2,w4,w5,w0],[w15,w1,w2,w4,w5,w0],[w1,w2,w13,w5,w0],[w1,w2,w4,w32,w5,w0],[w1,w2,w4,w5,w46,w0],[w1,w2,w4,w5,w0,w24],[w1,w2,w4,w5,w0,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvd : Zq true ZV 7 ZgT := Zj (nl := 107) (nx := Zvb) (Zb ZdY 624 [0xf0e142323242a6ca,0x285f64f323e144e4,0x6e16c02fe13f4fbc,0x9d1d6e11e24d27d2,0xe6b0e00dfc26d2,0x2e042e095f2e074f,0xe0bd063f2e012e04,0xe05b5b22fd5e0cd2,0xdcdc0e38d7e000fd,0x8cc66f8e1dcdc1e3,0x3aea75f8bc54f96f,0xe12e0dc3dc1e3ae1,0xd10f3d0fc0f370f2,0xb06f24f1e7ccc6fd,0xf2b0046f015f02b2,0xfac7c661e0664494,0x6f0f00b0f2b0e063,0xf761f0760f00a0f6,0xdfc771f41f0dd10,0x2b90f00f1f2e066,0x80f06031f62e02b,0x11e49e18d00ac7c0,0x2e460f062f05e4ce,0x10142f1e417e4d5f,0xf05e411d152f070f,0x8e37e11e8b80f082,0xfe12e8ba6f0e3b5f,0x38b8b338b8b6e308,0x6e00e8b1e342e12e,0x342f05fe165f334f,0xf30e2c0e3f0f372f,0xe4b6f0e3a5fee036,0x4d8c3f5e0a2f0e01,0x6e0f3f4e4be32c2c,0xe026f30edb0e390f,0xe004f0e3b2e8b03f,0x3e4ce3ecec22e3f5,0x6e42e18b8b5e0d3f,0xfbdd2fb2f404fe1,0xf483f4beaf5fde1b,0x33fc2f04f4a3f4a2,0x86f04fe0a33a0fcd,0x5e10e3deae5f0e3,0xba6ca61f3e01e1ae,0x1cbcb305f316fcbc,0x45f3b4f114476f4e,0x5fea3c5fcca4f84f,0xc3fcb03fcb3e16c0,0x52f6e1e3fcb23fcb,0x1f41ffde2f13ff2f,0xf4f3f453f408fe17,0x73f43f43e1d3f4b3,0xc2f2e0b2f031f00f,0xf0c0f3e035f014e0,0x43f10fe0999d9f2,0x1e41e093f00c1f6e,0x12e355f6e083f0e0,0xe4de0ebeb7dfb03f,0x4f3f1f9e053fbe01,0xf0e01e43344f0e3d,0xc4f30c2223f5e0a3,0x6e01e4ae01c1c2e3,0x244ae35e414e0b3f,0xf0033f5572f00d2f,0x2e2f13f0d0f50562,0x5bc25525fe6f56d2,0x2d2d0042e24e00e,0x6f5582f02273f53e,0x3f004d6f00550015,0xe0acc1f7cac7c009,0]) Zcc Zva Zvc rfl (by decide +kernel)
def Zve := Zg ZgT
set_option maxRecDepth 16384 in
lemma Zvf : 19 = ZgT.length := rfl
set_option maxRecDepth 16384 in
def ZgU : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvg : Zq true ZV 8 ZgU := Zj (nl := 19) (nx := Zve) (Zb ZdY 44 [0xc116d111dfca7d8b,0x116cabdaaca8d5cc,0xb10f8b4d8b00f1e4,0xd5c20f5c20f5c9d8,0xcddfd0d20f5c20fc,3015]) Zcc Zvd Zvf rfl (by decide +kernel)
def ZCk := Zg ZgU
set_option maxRecDepth 16384 in
lemma ZCl : 1 = ZgU.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtB : ZS true Zae ZV 9 := Zt Zah Zvg (by decide +kernel)

def stop_T : Nat := 508887990328557738
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,32,34),(2,48,52),(3,1,9),(4,0,16),(5,2,34)]
set_option maxHeartbeats 0 in
lemma stop_B : Zx stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma stop_s_0 : Zd true stop_R stop_T (18374966859414961920,9,[5,1,2,0,4],false) := Zo (w := 8) stop_B Zah ZtB (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List ZG := [(18374966859414961920,9,[5,1,2,0,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_Z_ok : ∀ p ∈ stop_Z, Zd true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact stop_s_0
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def stop_t : ZL := (stop_C.map (ZM true stop_Z),[],[[]],[1,3,5,7,16,17,18,19,20,21,22,23,24,26,28,30,33,34,35,37,38,39,41,42,43,45,46,47,48,49,50,51,56,57,58],[0,2,4,6,8,9,10,11,12,13,14,15,25,27,29,31,32,36,40,44,52,53,54,55,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_tp : ZH true stop_R stop_T stop_t := ZF (Zw stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,32,128,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,67108864,268435456,1073741824,8589934592,17179869184,34359738368,137438953472,274877906944,549755813888,2199023255552,4398046511104,8796093022208,35184372088832,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,72057594037927936,144115188075855872,288230376151711744]
def stop_QM : List Nat := [1,4,16,64,256,512,1024,2048,4096,8192,16384,32768,33554432,134217728,536870912,2147483648,4294967296,68719476736,1099511627776,17592186044416,4503599627370496,9007199254740992,18014398509481984,36028797018963968,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := Zg stop_t.cuts
def stop_K16 := Zg (stop_t.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_cfg : ZJ true stop_R stop_T stop_E stop_t 1 1 536870911 35 29 536870912 (ofL [288230376688582657,72057594172145664,18014398543036416,4503599635759104,1125899908939776,281474977234944,70368744308736,17592186077184,4398046519296,1099511629824,274877907456,68719476864,17179869216,4294967304,576460753377165314,144115188344291328,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,36028797018963967]) stop_PM stop_QM stop_C16 stop_K16 := ZA stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w1,w2,w4,w5,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_9 : Zq true stop_T 9 stop_d_9 := Zj (nl := 0) (nx := []) (Zb stop_P 2 [208864]) stop_cfg (Zr true stop_T 8) rfl rfl (by decide +kernel)
def stop_x_9 := Zg stop_d_9
set_option maxRecDepth 16384 in
lemma stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_L : ZS true stop_R stop_T 10 := Zt stop_B stop_l_9 (by decide +kernel)

def ZbP : Nat := 9150891124380827390
def Zde : List Nat := [0,1,2,3]
def ZtC : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
lemma ZiG : Zx ZbP Zde ZtC = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvh : Zd true Zde ZbP (65280,5,[0,1,2],false) := Zo (w := 8) ZiG Zdy ZjH (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlg : List ZG := [(65280,5,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsN : ∀ p ∈ Zlg, Zd true Zde ZbP p := by
  intro p hp
  simp only [Zlg, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zvh
set_option maxRecDepth 16384 in
def ZBc : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiH : ZL := (ZBc.map (ZM true Zlg),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14],[0,8,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzy : ZH true Zde ZbP ZiH := ZF (Zw ZsN (by decide +kernel)) (by decide +kernel)
def Zzz : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384]
def ZzA : List Nat := [1,256,32768]
def Zvi := Zg ZiH.cuts
def Zvj := Zg (ZiH.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvk : ZJ true Zde ZbP ZtC ZiH 1 1 7 13 3 8 78536544841 549755813887 Zzz ZzA Zvi Zvj := ZA ZiG Zzy (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBd : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgV : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvl : Zq true ZbP 5 ZgV := Zj (nl := 0) (nx := []) (Zb ZBd 2 [53216]) Zvk (Zr true ZbP 4) rfl rfl (by decide +kernel)
def ZCm := Zg ZgV
set_option maxRecDepth 16384 in
lemma ZCn : 1 = ZgV.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBe : ZS true Zde ZbP 6 := Zt ZiG Zvl (by decide +kernel)

def ZbQ : Nat := 12465028069888666876
def Zdf : List Nat := [0,1,2,3]
def ZtD : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma ZiI : Zx ZbQ Zdf ZtD = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvm : Zd true Zdf ZbQ (65280,3,[0,1,2],false) := Zo (w := 8) ZiI Zbh ZbN (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlh : List ZG := [(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsO : ∀ p ∈ Zlh, Zd true Zdf ZbQ p := by
  intro p hp
  simp only [Zlh, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zvm
set_option maxRecDepth 16384 in
def ZBf : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiJ : ZL := (ZBf.map (ZM true Zlh),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzB : ZH true Zdf ZbQ ZiJ := ZF (Zw ZsO (by decide +kernel)) (by decide +kernel)
def ZzC : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def ZzD : List Nat := [1,2,256,512,4096,16384]
def Zvn := Zg ZiJ.cuts
def Zvo := Zg (ZiJ.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvp : ZJ true Zdf ZbQ ZtD ZiJ 1 1 63 10 6 64 18300341342965825 1152921504606846975 ZzC ZzD Zvn Zvo := ZA ZiI ZzB (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBg : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgW : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvq : Zq true ZbQ 3 ZgW := Zj (nl := 0) (nx := []) (Zb ZBg 1 [0]) Zvp (Zr true ZbQ 2) rfl rfl (by decide +kernel)
def ZCo := Zg ZgW
set_option maxRecDepth 16384 in
lemma ZCp : 1 = ZgW.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBh : ZS true Zdf ZbQ 4 := Zt ZiI Zvq (by decide +kernel)

def Zct : Nat := 12172289627275438316
def ZdZ : List Nat := [0,1,2,3]
def ZtE : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zea : Zx Zct ZdZ ZtE = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZtF : List ZG := []
lemma ZsP : ∀ p ∈ ZtF, Zd true ZdZ Zct p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBi : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiK : ZL := (ZBi.map (ZM true ZtF),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzE : ZH true ZdZ Zct ZiK := ZF (Zw ZsP (by decide +kernel)) (by decide +kernel)
def ZzF : List Nat := [4,8,32,64,128,2048,8192,32768]
def ZzG : List Nat := [1,2,16,256,512,1024,4096,16384]
def Zvr := Zg ZiK.cuts
def Zvs := Zg (ZiK.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvt : ZJ true ZdZ Zct ZtE ZiK 0 0 255 8 8 256 72340172838076673 18446744073709551615 ZzF ZzG Zvr Zvs := ZA Zea ZzE (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBj : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgX : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvu : Zq true Zct 3 ZgX := Zj (nl := 0) (nx := []) (Zb ZBj 0 []) Zvt (Zr true Zct 2) rfl rfl (by decide +kernel)
def ZCq := Zg ZgX
set_option maxRecDepth 16384 in
lemma ZCr : 1 = ZgX.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zli : ZS true ZdZ Zct 4 := Zt Zea Zvu (by decide +kernel)

def Zbi : Nat := 3386195639074172670
def Zcu : List Nat := [0,1,2,3]
def ZtG : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma Zdg : Zx Zbi Zcu ZtG = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvv : Zd true Zcu Zbi (21845,3,[1,2,3],false) := Zo (w := 0) Zdg Zam Zas (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvw : Zd true Zcu Zbi (65280,3,[0,1,2],false) := Zo (w := 8) Zdg Zam Zas (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlj : List ZG := [(21845,3,[1,2,3],false),(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsQ : ∀ p ∈ Zlj, Zd true Zcu Zbi p := by
  intro p hp
  simp only [Zlj, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Zvv
  · exact Zvw
set_option maxRecDepth 16384 in
def ZBk : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def ZiL : ZL := (ZBk.map (ZM true Zlj),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzH : ZH true Zcu Zbi ZiL := ZF (Zw ZsQ (by decide +kernel)) (by decide +kernel)
def ZzI : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def ZzJ : List Nat := [1,256,4096,16384,32768]
def Zvx := Zg ZiL.cuts
def Zvy := Zg (ZiL.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zku : ZJ true Zcu Zbi ZtG ZiL 2 2 31 11 5 32 1162219258676257 36028797018963967 ZzI ZzJ Zvx Zvy := ZA Zdg ZzH (by decide +kernel)
set_option maxRecDepth 16384 in
def ZtH : List (List Nat) := [[3,0,2,1]]
set_option maxRecDepth 16384 in
def ZgY : List (List Nat) := [[w1,w2,w186,w4],[w2,w33,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvz : Zq true Zbi 3 ZgY := Zj (nl := 0) (nx := []) (Zb ZtH 0 []) Zku (Zr true Zbi 2) rfl rfl (by decide +kernel)
def ZvA := Zg ZgY
set_option maxRecDepth 16384 in
lemma ZvB : 2 = ZgY.length := rfl
set_option maxRecDepth 16384 in
def ZgZ : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvC : Zq true Zbi 4 ZgZ := Zj (nl := 2) (nx := ZvA) (Zb ZtH 4 [12816]) Zku Zvz ZvB rfl (by decide +kernel)
def ZCs := Zg ZgZ
set_option maxRecDepth 16384 in
lemma ZCt : 1 = ZgZ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtI : ZS true Zcu Zbi 5 := Zt Zdg ZvC (by decide +kernel)

def Zak : Nat := 3093128433894227948
def ZaO : List Nat := [0,1,2,3,4]
def ZtJ : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
lemma Zbj : Zx Zak ZaO ZtJ = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvD : Zd true ZaO Zak (4294901760,6,[0,1,2,3],false) := Zo (w := 16) Zbj ZjI Zyf (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvE : Zd true ZaO Zak (2863311530,6,[1,2,3,4],false) := Zo (w := 1) Zbj ZiG ZBe (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvF : Zd true ZaO Zak (252645135,4,[0,1,3,4],false) := Zo (w := 0) Zbj ZiI ZBh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvG : Zd true ZaO Zak (84215045,3,[1,3,4],false) := Zo (w := 0) Zbj Zam Zas (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvH : Zd true ZaO Zak (1347440720,3,[1,3,4],false) := Zo (w := 4) Zbj Zam Zas (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvI : Zd true ZaO Zak (858993459,4,[0,3,2,4],false) := Zo (w := 0) Zbj Zea Zli (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvJ : Zd true ZaO Zak (4042322160,5,[0,1,3,4],false) := Zo (w := 4) Zbj Zdg ZtI (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlk : List ZG := [(4294901760,6,[0,1,2,3],false),(2863311530,6,[1,2,3,4],false),(252645135,4,[0,1,3,4],false),(84215045,3,[1,3,4],false),(1347440720,3,[1,3,4],false),(858993459,4,[0,3,2,4],false),(4042322160,5,[0,1,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsR : ∀ p ∈ Zlk, Zd true ZaO Zak p := by
  intro p hp
  simp only [Zlk, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZvD
  · exact ZvE
  · exact ZvF
  · exact ZvG
  · exact ZvH
  · exact ZvI
  · exact ZvJ
set_option maxRecDepth 16384 in
def ZBl : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[]),(1,[]),(1,[(0,0,1)]),(2,[]),(0,[(0,1,2),(2,0,4)]),(3,[]),(4,[]),(5,[]),(0,[(3,1,2)]),(0,[(0,1,2)]),(6,[]),(1,[(0,2,3)]),(0,[(3,1,2),(1,3,4)]),(0,[(3,1,2),(2,3,4)]),(1,[(0,0,2)]),(0,[(3,1,3)]),(0,[(0,1,3)]),(1,[(1,0,2)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(1,[(0,2,3),(1,0,2)]),(1,[(1,0,2),(0,3,4)]),(0,[(2,1,3),(2,0,4)]),(0,[(2,1,3),(2,2,4)]),(1,[(2,0,2),(2,3,4)]),(1,[(2,0,2)]),(6,[(0,2,3)]),(0,[(3,1,3),(2,2,4)]),(1,[(3,0,2)]),(1,[(3,0,2),(0,2,3)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(1,2,3)]),(0,[(3,2,3)])]
set_option maxRecDepth 16384 in
def ZiM : ZL := (ZBl.map (ZM true Zlk),[],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,25,27,29],[0,1,4,16,17,20,24,26,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzK : ZH true ZaO Zak ZiM := ZF (Zw ZsR (by decide +kernel)) (by decide +kernel)
def ZzL : List Nat := [4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912]
def ZzM : List Nat := [1,2,16,65536,131072,1048576,16777216,67108864,268435456,1073741824,2147483648]
def ZvK := Zg ZiM.cuts
def ZvL := Zg (ZiM.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zcd : ZJ true ZaO Zak ZtJ ZiM 35 35 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) ZzL ZzM ZvK ZvL := ZA Zbj ZzK (by decide +kernel)
set_option maxRecDepth 16384 in
def Zeb : List (List Nat) := [[4,6,8,19,11,1,12,7,2,35,16,20,27,36,26,32],[37,38,18,0,9,39,17,29,15,40,41,42,43,3,10,31],[48,50,46,45,47,49,21,44,53,51,54,52,30,55,56,58],[57,59,25,60,22,33,5,23,28,14,34,24,13,64,69,61],[67,68,62,70,65,66,63,72,71]]
set_option maxRecDepth 16384 in
def Zha : List (List Nat) := [[w1,w123,w32,w46],[w137,w4,w32,w46],[0x33ccffcc33ccffcc,w1,w4,w32],[w1,w230,w32,w46]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvM : Zq true Zak 3 Zha := Zj (nl := 0) (nx := []) (Zb Zeb 0 []) Zcd (Zr true Zak 2) rfl rfl (by decide +kernel)
def ZvN := Zg Zha
set_option maxRecDepth 16384 in
lemma ZvO : 4 = Zha.length := rfl
set_option maxRecDepth 16384 in
def Zhb : List (List Nat) := [[w53,w1,w4,w32,w46],[w105,w1,w4,w32,w46],[w1,w77,w4,w32,w46],[w1,w123,w5,w46,w0],[w1,w157,w4,w32,w46],[w139,w1,w123,w5,w0],[w231,w53,w1,w4,w32],[w137,w2,w4,w32,w5],[w137,w4,w5,w46,w0],[w232,w1,w4,w32,w46],[w53,w1,w123,w2,w32],[w53,w1,w2,w233,w32],[w53,w1,w4,w32,w187],[0x33cc33cc33cc33cc,w1,w4,w5,w0],[w234,w1,w2,w4,w32],[w235,w2,w4,w32,w5],[w1,w123,w2,w32,w5],[w1,w236,w4,w32,w46],[w1,w2,w237,w32,w5],[w1,w2,w4,w32,w124],[0xccffcc00ccffcc,w1,w2,w4,w46],[0xaa222222aa222222,w2,w4,w32,w5],[w1,w230,w2,w32,w5],[w1,w2,0xf0303030f0303030,w32,w5],[w1,w2,w4,w5,0xff300000ff300000],[w1,w2,w4,w5,0xffc00000ffc00000]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvP : Zq true Zak 4 Zhb := Zj (nl := 4) (nx := ZvN) (Zb Zeb 12 [0xb9956b2b2b5b92b9,1717]) Zcd ZvM ZvO rfl (by decide +kernel)
def ZvQ := Zg Zhb
set_option maxRecDepth 16384 in
lemma ZvR : 26 = Zhb.length := rfl
set_option maxRecDepth 16384 in
def Zhc : List (List Nat) := [[w53,w1,w4,w5,w46,w0],[w139,w105,w1,w4,w5,w0],[w139,w53,w1,w4,w5,w0],[w139,w1,w2,w4,w32,w5],[w140,w1,w2,w4,w32,w5],[w105,w1,w2,w4,w32,w5],[w105,w1,w4,w5,w46,w0],[w53,w1,w2,w4,w32],[w53,w1,w2,w4,w32,w5],[w1,w77,w2,w4,w32,w5],[w1,w77,w4,w5,w46,w0],[w1,w157,w2,w4,w32,w5],[w1,w157,w4,w5,w46,w0],[w1,w2,w186,w4,w32,w5],[w1,w2,w4,w32,w5,w46],[w1,w2,w4,w32,w46],[w231,w1,w2,w4,w32,w5],[0xf0f0f000f0f0f0,w1,w2,w4,w32,w5],[w137,w2,w4,w5,w0],[w232,w1,w2,w4,w32,w5],[w53,w1,w123,w2,w5,w0],[w53,w1,w2,w233,w5,w0],[w234,w1,w2,w4,w5,w0],[w235,w2,w4,w5,w0],[w1,w123,w2,w5,w0],[w1,w236,w2,w4,w32,w5],[w1,w2,0xccfcccfcccfcccfc,w4,w5,w0],[w1,w2,0xcf00cf00cf00cf00,w4,w5,w0],[w1,w2,0xf0000000f0000000,w4,w32,w5],[w1,w2,w237,w5,w0],[w1,w2,w4,0xfcccfcccfcccfccc,w5,w0],[w1,w2,w4,w32,w5,w187],[w1,w2,w4,w5,0xff0f0000ff0f0000],[w1,w2,w4,w5,0xff30ff30ff30ff30,w0],[w1,w2,w4,w5,0xff330000ff330000],[w1,w2,w4,w5,w124,w0],[w1,w2,w4,w5,w128],[w1,w2,w4,w5,w128,w46]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvS : Zq true Zak 5 Zhc := Zj (nl := 26) (nx := ZvQ) (Zb Zeb 129 [0xdc1b6c6eb5c7956b,0x58c7c392b72bad33,0xc69ec1bfb9c1d1d5,0x5caba5b1c5bacfc0,0xd2b5b1ebc0b9abab,0x4d1b3d62d0b9acc0,0xd0c0721c02e7fb33,0xc08c6b7ccbb5d1bb,0xb6b11cd6c11ac077,0x11fded700daddece,0x875511339c00fdc,0x8b8b227d7d56d10f,0x338b8b9d9d58dfc]) Zcd ZvP ZvR rfl (by decide +kernel)
def ZvT := Zg Zhc
set_option maxRecDepth 16384 in
lemma ZvU : 38 = Zhc.length := rfl
set_option maxRecDepth 16384 in
def Zhd : List (List Nat) := [[w139,w1,w2,w4,w5,w0],[w140,w1,w2,w4,w5,w0],[w105,w1,w2,w4,w5,w0],[w53,w1,w2,w4,w5,w0],[w1,w77,w2,w4,w5,w0],[w1,w157,w2,w4,w5,w0],[w1,w2,w186,w4,w5,w0],[w1,w2,w4,w32,w5],[w1,w2,w4,w5,w46,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvV : Zq true Zak 6 Zhd := Zj (nl := 38) (nx := ZvT) (Zb Zeb 213 [0x20e41e24d722e3b,0xb30f0b22e0b3220f,0xb0b0b5b0e22b21e3,0xb70e02040f2e10b6,0xe040e150f4b02e4,0xe072e14bab4b4b4,0x441e11e9b70f060f,0xcb9beb9b9b402bfb,0x26d02d0e43d0391e,0xa1c5b292cbcb1ea2,0x221e1dc02e2caa0c,0xe41e3c5d080f00,0xe23edb3ccc0428c,0x7c229c21ebba2077,0xc71e040290f4e1bb,0xfe64c5c00441e4,0xceca0f8deb1b1bcc,0xb0f0c1c6b6cac7cf,0x8b1bab1b5c1b0d1b,0xa929c2fb8c5e7b0e,0x336c3ac227070339,0x2e3d0f3c0f]) Zcd ZvS ZvU rfl (by decide +kernel)
def ZvW := Zg Zhd
set_option maxRecDepth 16384 in
lemma ZvX : 9 = Zhd.length := rfl
set_option maxRecDepth 16384 in
def Zhe : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvY : Zq true Zak 7 Zhe := Zj (nl := 9) (nx := ZvW) (Zb Zeb 21 [0x91ceb5b44ab00fe8,0xc2e542b4fb1e56b,485]) Zcd ZvV ZvX rfl (by decide +kernel)
def ZCu := Zg Zhe
set_option maxRecDepth 16384 in
lemma ZCv : 1 = Zhe.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBm : ZS true ZaO Zak 8 := Zt Zbj ZvY (by decide +kernel)

def Zcv : Nat := 12163282290579646668
def Zec : List Nat := [0,1,2,3]
def ZtK : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zll : Zx Zcv Zec ZtK = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZtL : List ZG := []
lemma ZsS : ∀ p ∈ ZtL, Zd true Zec Zcv p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBn : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiN : ZL := (ZBn.map (ZM true ZtL),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzN : ZH true Zec Zcv ZiN := ZF (Zw ZsS (by decide +kernel)) (by decide +kernel)
def ZzO : List Nat := [4,8,64,128,2048,8192,32768]
def ZzP : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def ZvZ := Zg ZiN.cuts
def Zwa := Zg (ZiN.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwb : ZJ true Zec Zcv ZtK ZiN 0 0 511 7 9 512 18049651735527937 9223372036854775807 ZzO ZzP ZvZ Zwa := ZA Zll ZzN (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBo : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhf : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwc : Zq true Zcv 3 Zhf := Zj (nl := 0) (nx := []) (Zb ZBo 0 []) Zwb (Zr true Zcv 2) rfl rfl (by decide +kernel)
def ZCw := Zg Zhf
set_option maxRecDepth 16384 in
lemma ZCx : 1 = Zhf.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBp : ZS true Zec Zcv 4 := Zt Zll Zwc (by decide +kernel)

def ZbR : Nat := 9867537350239750384
def Zdh : List Nat := [0,1,2,3]
def ZtM : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
lemma ZiO : Zx ZbR Zdh ZtM = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwd : Zd true Zdh ZbR (52428,3,[0,2,3],false) := Zo (w := 2) ZiO Zbh ZbN (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlm : List ZG := [(52428,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsT : ∀ p ∈ Zlm, Zd true Zdh ZbR p := by
  intro p hp
  simp only [Zlm, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zwd
set_option maxRecDepth 16384 in
def ZBq : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiP : ZL := (ZBq.map (ZM true Zlm),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzQ : ZH true Zdh ZbR ZiP := ZF (Zw ZsT (by decide +kernel)) (by decide +kernel)
def ZzR : List Nat := [16,32,64,128,2048,32768]
def ZzS : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def Zwe := Zg ZiP.cuts
def Zwf := Zg (ZiP.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwg : ZJ true Zdh ZbR ZtM ZiP 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 ZzR ZzS Zwe Zwf := ZA ZiO ZzQ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBr : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhg : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwh : Zq true ZbR 3 Zhg := Zj (nl := 0) (nx := []) (Zb ZBr 1 [0]) Zwg (Zr true ZbR 2) rfl rfl (by decide +kernel)
def ZCy := Zg Zhg
set_option maxRecDepth 16384 in
lemma ZCz : 1 = Zhg.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBs : ZS true Zdh ZbR 4 := Zt ZiO Zwh (by decide +kernel)

def ZaP : Nat := 12144221311614906608
def Zbx : List Nat := [0,1,2,3,4]
def ZtN : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,21,29),(4,3,19)]
set_option maxHeartbeats 0 in
lemma Zcw : Zx ZaP Zbx ZtN = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwi : Zd true Zbx ZaP (2863311530,4,[2,1,4,3],false) := Zo (w := 1) Zcw Zka ZsC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwj : Zd true Zbx ZaP (4278255360,4,[0,2,1,4],false) := Zo (w := 8) Zcw Zll ZBp (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwk : Zd true Zbx ZaP (16711935,4,[0,1,2,4],false) := Zo (w := 0) Zcw ZiO ZBs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwl : Zd true Zbx ZaP (13369548,3,[0,2,4],false) := Zo (w := 2) Zcw Zbh ZbN (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zln : List ZG := [(2863311530,4,[2,1,4,3],false),(4278255360,4,[0,2,1,4],false),(16711935,4,[0,1,2,4],false),(13369548,3,[0,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsU : ∀ p ∈ Zln, Zd true Zbx ZaP p := by
  intro p hp
  simp only [Zln, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Zwi
  · exact Zwj
  · exact Zwk
  · exact Zwl
set_option maxRecDepth 16384 in
def ZBt : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
def ZiQ : ZL := (ZBt.map (ZM true Zln),[],[[]],[4,5,6,7,12,13,14,15,19,23,27,29,31],[0,1,2,3,8,9,10,11,16,17,18,20,21,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzT : ZH true Zbx ZaP ZiQ := ZF (Zw ZsU (by decide +kernel)) (by decide +kernel)
def ZzU : List Nat := [16,32,64,128,4096,8192,16384,32768,524288,8388608,134217728,536870912,2147483648]
def ZzV : List Nat := [1,2,4,8,256,512,1024,2048,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def Zwm := Zg ZiQ.cuts
def Zwn := Zg (ZiQ.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkv : ZJ true Zbx ZaP ZtN ZiQ 4 4 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) ZzU ZzV Zwm Zwn := ZA Zcw ZzT (by decide +kernel)
set_option maxRecDepth 16384 in
def ZtO : List (List Nat) := [[0,3,1,4,5,2]]
set_option maxRecDepth 16384 in
def Zhh : List (List Nat) := [[w15,w2,w4,w5,w0],[w1,w22,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwo : Zq true ZaP 4 Zhh := Zj (nl := 0) (nx := []) (Zb ZtO 0 []) Zkv (Zr true ZaP 3) rfl rfl (by decide +kernel)
def Zwp := Zg Zhh
set_option maxRecDepth 16384 in
lemma Zwq : 2 = Zhh.length := rfl
set_option maxRecDepth 16384 in
def Zhi : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwr : Zq true ZaP 5 Zhi := Zj (nl := 2) (nx := Zwp) (Zb ZtO 12 [0x25211411031e0]) Zkv Zwo Zwq rfl (by decide +kernel)
def ZCA := Zg Zhi
set_option maxRecDepth 16384 in
lemma ZCB : 1 = Zhi.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBu : ZS true Zbx ZaP 6 := Zt Zcw Zwr (by decide +kernel)

def ZbS : Nat := 4485090715960753726
def Zdi : List Nat := [0,1,2]
def ZtP : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zed : Zx ZbS Zdi ZtP = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zws : Zd true Zdi ZbS (85,3,[1,2],false) := Zo (w := 0) Zed Zcq ZdB (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlo : List ZG := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsV : ∀ p ∈ Zlo, Zd true Zdi ZbS p := by
  intro p hp
  simp only [Zlo, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zws
set_option maxRecDepth 16384 in
def ZBv : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiR : ZL := (ZBv.map (ZM true Zlo),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzW : ZH true Zdi ZbS ZiR := ZF (Zw ZsV (by decide +kernel)) (by decide +kernel)
def ZzX : List Nat := [2,4,8,16,32]
def ZzY : List Nat := [1,64,128]
def Zwt := Zg ZiR.cuts
def Zwu := Zg (ZiR.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwv : ZJ true Zdi ZbS ZtP ZiR 1 1 7 5 3 8 4681 32767 ZzX ZzY Zwt Zwu := ZA Zed ZzW (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBw : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhj : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zww : Zq true ZbS 3 Zhj := Zj (nl := 0) (nx := []) (Zb ZBw 2 [480]) Zwv (Zr true ZbS 2) rfl rfl (by decide +kernel)
def ZCC := Zg Zhj
set_option maxRecDepth 16384 in
lemma ZCD : 1 = Zhj.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtQ : ZS true Zdi ZbS 4 := Zt Zed Zww (by decide +kernel)

def ZaQ : Nat := 572528838726256626
def Zby : List Nat := [0,1,2,3]
def ZtR : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
lemma ZbT : Zx ZaQ Zby ZtR = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwx : Zd true Zby ZaQ (13107,4,[0,2,3],false) := Zo (w := 0) ZbT Zed ZtQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwy : Zd true Zby ZaQ (52428,4,[2,0,3],false) := Zo (w := 2) ZbT Zdd Zle (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwz : Zd true Zby ZaQ (3855,3,[3,0,1],false) := Zo (w := 0) ZbT Zam Zas (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwA : Zd true Zby ZaQ (4369,3,[2,3],false) := Zo (w := 0) ZbT Zcq ZdB (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlp : List ZG := [(13107,4,[0,2,3],false),(52428,4,[2,0,3],false),(3855,3,[3,0,1],false),(4369,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsW : ∀ p ∈ Zlp, Zd true Zby ZaQ p := by
  intro p hp
  simp only [Zlp, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Zwx
  · exact Zwy
  · exact Zwz
  · exact ZwA
set_option maxRecDepth 16384 in
def ZBx : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(1,[]),(2,[]),(3,[]),(1,[(1,0,1)])]
set_option maxRecDepth 16384 in
def ZiS : ZL := (ZBx.map (ZM true Zlp),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzZ : ZH true Zby ZaQ ZiS := ZF (Zw ZsW (by decide +kernel)) (by decide +kernel)
def ZAa : List Nat := [2,16,32,64,128,256,512,1024]
def ZAb : List Nat := [1,4,8,2048,4096,8192,16384,32768]
def ZwB := Zg ZiS.cuts
def ZwC := Zg (ZiS.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkw : ZJ true Zby ZaQ ZtR ZiS 6 6 255 8 8 256 72340172838076673 18446744073709551615 ZAa ZAb ZwB ZwC := ZA ZbT ZzZ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZtS : List (List Nat) := [[4,0,3,2,1,5,8,7,6]]
set_option maxRecDepth 16384 in
def Zhk : List (List Nat) := [[0xf000f000f000f00,w1,w2,w4,w5],[w1,w2,w4,w5,0xfff0fff0fff0fff0],[w2,w4,w155,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwD : Zq true ZaQ 4 Zhk := Zj (nl := 0) (nx := []) (Zb ZtS 6 [21538]) Zkw (Zr true ZaQ 3) rfl rfl (by decide +kernel)
def ZwE := Zg Zhk
set_option maxRecDepth 16384 in
lemma ZwF : 3 = Zhk.length := rfl
set_option maxRecDepth 16384 in
def Zhl : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwG : Zq true ZaQ 5 Zhl := Zj (nl := 3) (nx := ZwE) (Zb ZtS 13 [0x82723e1336e065e0]) Zkw ZwD ZwF rfl (by decide +kernel)
def ZCE := Zg Zhl
set_option maxRecDepth 16384 in
lemma ZCF : 1 = Zhl.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtT : ZS true Zby ZaQ 6 := Zt ZbT ZwG (by decide +kernel)

def ZbU : Nat := 550010496986777506
def Zdj : List Nat := [0,1,2,3]
def ZtU : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
lemma ZiT : Zx ZbU Zdj ZtU = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwH : Zd true Zdj ZbU (52428,5,[0,2,3],false) := Zo (w := 2) ZiT Zdz ZjP (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlq : List ZG := [(52428,5,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsX : ∀ p ∈ Zlq, Zd true Zdj ZbU p := by
  intro p hp
  simp only [Zlq, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZwH
set_option maxRecDepth 16384 in
def ZBy : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiU : ZL := (ZBy.map (ZM true Zlq),[],[[]],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAc : ZH true Zdj ZbU ZiU := ZF (Zw ZsX (by decide +kernel)) (by decide +kernel)
def ZAd : List Nat := [2,32,128,256,512,1024]
def ZAe : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
def ZwI := Zg ZiU.cuts
def ZwJ := Zg (ZiU.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwK : ZJ true Zdj ZbU ZtU ZiU 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 ZAd ZAe ZwI ZwJ := ZA ZiT ZAc (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBz : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhm : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwL : Zq true ZbU 5 Zhm := Zj (nl := 0) (nx := []) (Zb ZBz 2 [45024]) ZwK (Zr true ZbU 4) rfl rfl (by decide +kernel)
def ZCG := Zg Zhm
set_option maxRecDepth 16384 in
lemma ZCH : 1 = Zhm.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBA : ZS true Zdj ZbU 6 := Zt ZiT ZwL (by decide +kernel)

def ZbV : Nat := 1079191527864536826
def Zdk : List Nat := [0,1,2,3]
def ZtV : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZiV : Zx ZbV Zdk ZtV = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwM : Zd true Zdk ZbV (52428,4,[0,2,3],false) := Zo (w := 2) ZiV Zed ZtQ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlr : List ZG := [(52428,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsY : ∀ p ∈ Zlr, Zd true Zdk ZbV p := by
  intro p hp
  simp only [Zlr, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZwM
set_option maxRecDepth 16384 in
def ZBB : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiW : ZL := (ZBB.map (ZM true Zlr),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAf : ZH true Zdk ZbV ZiW := ZF (Zw ZsY (by decide +kernel)) (by decide +kernel)
def ZAg : List Nat := [2,8,16,32,64,128,512,1024,2048]
def ZAh : List Nat := [1,4,256,4096,8192,16384,32768]
def ZwN := Zg ZiW.cuts
def ZwO := Zg (ZiW.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwP : ZJ true Zdk ZbV ZtV ZiW 1 1 127 9 7 128 72624976668147841 9223372036854775807 ZAg ZAh ZwN ZwO := ZA ZiV ZAf (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBC : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhn : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwQ : Zq true ZbV 4 Zhn := Zj (nl := 0) (nx := []) (Zb ZBC 2 [1504]) ZwP (Zr true ZbV 3) rfl rfl (by decide +kernel)
def ZCI := Zg Zhn
set_option maxRecDepth 16384 in
lemma ZCJ : 1 = Zhn.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBD : ZS true Zdk ZbV 5 := Zt ZiV ZwQ (by decide +kernel)

def Zac : Nat := 17994658843979276
def Zat : List Nat := [0,1,2,3,4]
def ZtW : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
lemma ZaI : Zx Zac Zat ZtW = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwR : Zd true Zat Zac (4042322160,6,[0,3,1,4],false) := Zo (w := 4) ZaI ZjS ZyJ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwS : Zd true Zat Zac (1431655765,6,[1,2,3,4],false) := Zo (w := 0) ZaI ZiT ZBA (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwT : Zd true Zat Zac (2863311530,6,[1,2,3,4],false) := Zo (w := 1) ZaI ZbT ZtT (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwU : Zd true Zat Zac (252645135,5,[1,0,4,3],false) := Zo (w := 0) ZaI ZiV ZBD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwV : Zd true Zat Zac (50529027,4,[0,4,3],false) := Zo (w := 0) ZaI ZjW ZyW (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwW : Zd true Zat Zac (1145324612,3,[4,2,3],true) := Zo (w := 2) ZaI Zbh ZbN (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwX : Zd true Zat Zac (2290649224,3,[4,2,3],true) := Zo (w := 3) ZaI Zbh ZbN (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwY : Zd true Zat Zac (65535,4,[3,1,0,2],false) := Zo (w := 0) ZaI Zea Zli (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwZ : Zd true Zat Zac (5570645,3,[4,1,2],false) := Zo (w := 0) ZaI Zam Zas (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxa : Zd true Zat Zac (11141290,3,[4,1,2],false) := Zo (w := 1) ZaI Zam Zas (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zls : List ZG := [(4042322160,6,[0,3,1,4],false),(1431655765,6,[1,2,3,4],false),(2863311530,6,[1,2,3,4],false),(252645135,5,[1,0,4,3],false),(50529027,4,[0,4,3],false),(1145324612,3,[4,2,3],true),(2290649224,3,[4,2,3],true),(65535,4,[3,1,0,2],false),(5570645,3,[4,1,2],false),(11141290,3,[4,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsZ : ∀ p ∈ Zls, Zd true Zat Zac p := by
  intro p hp
  simp only [Zls, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZwR
  · exact ZwS
  · exact ZwT
  · exact ZwU
  · exact ZwV
  · exact ZwW
  · exact ZwX
  · exact ZwY
  · exact ZwZ
  · exact Zxa
set_option maxRecDepth 16384 in
def ZBE : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[]),(1,[]),(2,[]),(1,[(0,0,1)]),(2,[(0,0,1)]),(3,[]),(2,[(0,0,1),(1,2,4)]),(1,[(0,0,1),(1,2,4)]),(4,[]),(1,[(0,0,1),(1,0,3)]),(2,[(0,0,1),(1,0,3)]),(5,[]),(2,[(1,0,2)]),(6,[]),(0,[(1,1,2)]),(7,[]),(0,[(2,1,2)]),(0,[(1,2,3)]),(8,[]),(0,[(3,2,3)]),(1,[(2,1,2)]),(2,[(2,1,2)]),(1,[(2,1,2),(3,2,3)]),(9,[]),(0,[(0,1,3)]),(2,[(1,2,3)]),(1,[(1,2,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(2,[(3,2,3)]),(1,[(3,2,3)]),(0,[(3,1,3)])]
set_option maxRecDepth 16384 in
def ZiX : ZL := (ZBE.map (ZM true Zls),[],[[]],[2,3,9,10,11,13,14,15,16,17,18,19,20,21],[0,1,4,5,6,7,8,12,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAi : ZH true Zat Zac ZiX := ZF (Zw ZsZ (by decide +kernel)) (by decide +kernel)
def ZAj : List Nat := [4,8,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,1048576,2097152]
def ZAk : List Nat := [1,2,16,32,64,128,256,4096,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zxb := Zg ZiX.cuts
def Zxc := Zg (ZiX.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zce : ZJ true Zat Zac ZtW ZiX 33 33 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) ZAj ZAk Zxb Zxc := ZA ZaI ZAi (by decide +kernel)
set_option maxRecDepth 16384 in
def Zee : List (List Nat) := [[9,12,19,16,5,1,4,2,14,3,24,33,13,27,30,22],[26,21,34,0,28,36,35,37,38,29,31,32,25,39,40,8],[7,41,42,15,18,23,11,6,10,46,17,45,20,47,48,43],[44]]
set_option maxRecDepth 16384 in
def Zho : List (List Nat) := [[w71,w1,w124,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxd : Zq true Zac 3 Zho := Zj (nl := 0) (nx := []) (Zb Zee 0 []) Zce (Zr true Zac 2) rfl rfl (by decide +kernel)
def Zxe := Zg Zho
set_option maxRecDepth 16384 in
lemma Zxf : 1 = Zho.length := rfl
set_option maxRecDepth 16384 in
def Zhp : List (List Nat) := [[w71,w1,w77,w5,w24],[w1,w77,w32,w5,w24],[w71,w238,w1,w2,w4],[w71,w1,w2,w124,w0],[w1,w2,w124,w0,w42],[w1,w5,w124,w0,w24],[w1,0xc0c0ffc0c0c0ffc0,w2,w5,w0],[w1,w2,w5,0xffc0c0c0ffc0c0c0,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxg : Zq true Zac 4 Zhp := Zj (nl := 1) (nx := Zxe) (Zb Zee 2 [3595]) Zce Zxd Zxf rfl (by decide +kernel)
def Zxh := Zg Zhp
set_option maxRecDepth 16384 in
lemma Zxi : 8 = Zhp.length := rfl
set_option maxRecDepth 16384 in
def Zhq : List (List Nat) := [[w71,w122,w1,w2,w4,w5],[w71,w1,w77,w2,w5,w0],[w71,w1,w2,w4,w5,w24],[w140,w21,w1,w2,w5,w0],[w140,w1,w2,w5,w0,w42],[w21,w1,w77,w2,w5,w0],[w1,w77,w2,w32,w5,w0],[w1,w77,w2,w5,w0,w42],[w1,w77,w5,w0,w24],[w1,w2,w4,w32,w5,w24],[w156,w1,w2,w4,w5,w0],[w238,w1,w2,w4,w5,w0],[w1,w2,w4,w5,0xff33ff00ff33ff00,w0],[w1,w2,w4,w5,w0,w138],[w1,w2,w5,w124,w0],[w1,w4,w5,w187,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxj : Zq true Zac 5 Zhq := Zj (nl := 8) (nx := Zxh) (Zb Zee 85 [0x4bbb0b00bab02c46,0x3c6401144b2acac,0xbcbcdc00cb467b01,0x7b000b7b100db0e1,0x541bb105014410,0xc5c5c4c5c4c00411,0xeaabcb0e0db1e04,0x110e288]) Zce Zxg Zxi rfl (by decide +kernel)
def Zxk := Zg Zhq
set_option maxRecDepth 16384 in
lemma Zxl : 16 = Zhq.length := rfl
set_option maxRecDepth 16384 in
def Zhr : List (List Nat) := [[w71,w1,w2,w4,w5,w0],[w140,w1,w2,w5,w0],[w21,w1,w2,w4,w5,w0],[w53,w1,w2,w4,w5,w0],[w122,w1,w2,w4,w5,w0],[w1,w77,w2,w5,w0],[w1,w2,w4,w32,w5,w0],[w1,w2,w4,w5,w46,w0],[w1,w2,w4,w5,w0,w24],[w1,w2,w4,w5,w0,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxm : Zq true Zac 6 Zhr := Zj (nl := 16) (nx := Zxk) (Zb Zee 270 [0xeeb00112240e2622,0xa0e2a5b0e2cccc21,0xbe032e20bbbeb7b2,0x6b6b2e4b2e6b7e05,0xefb2e3bab2cb25e0,0xb335b30e0c001100,0xc0cdb33b3bfbfb3,0x2e140e16113233ab,0x80e131ec12e00e8b,0x611990e10fc03e18,0x210d10e00e8b1e1,0xb301d03e18811e,0x2d2e0662e42e69e,0xadb7b3c2c0e06cae,0x1c2c31ea62241e2,0x1e1c337c10203d21,0xe10e1b0e3233e202,0xe1001e13e1b60e80,0xd13008c8c4e08c01,0x1161141e1881e14,0x4e09c0e11e00e16c,0xb005d112bb7c9c9c,0xb5b4e2b5b5b2b2b5,0xe9bcb9b10109b3c5,0x220e32321]) Zce Zxj Zxl rfl (by decide +kernel)
def Zxn := Zg Zhr
set_option maxRecDepth 16384 in
lemma Zxo : 10 = Zhr.length := rfl
set_option maxRecDepth 16384 in
def Zhs : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxp : Zq true Zac 7 Zhs := Zj (nl := 10) (nx := Zxn) (Zb Zee 29 [0xe5db5772e98e71e9,0x1e5cb06c0ab03c01,0xbb0b7c2c2e57b]) Zce Zxm Zxo rfl (by decide +kernel)
def ZCK := Zg Zhs
set_option maxRecDepth 16384 in
lemma ZCL : 1 = Zhs.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBF : ZS true Zat Zac 8 := Zt ZaI Zxp (by decide +kernel)

def Zf : Nat := 508887990328557738
set_option maxHeartbeats 0 in
lemma Zkx : Zf < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zky : ZaN Zf stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zxq : Zd true stop_R stop_T (18014673391583296,3,[4,5],false) := Zo (w := 6) stop_B Zcq ZdB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxr : Zd true stop_R stop_T (1080880403243335680,5,[0,1,4],false) := Zo (w := 40) stop_B Zdy ZjH (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxs : Zd true stop_R stop_T (3458817291183992832,5,[0,5,4],false) := Zo (w := 12) stop_B Zdz ZjP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxt : Zd true stop_R stop_T (2459528347070365696,3,[2,3,5],true) := Zo (w := 17) stop_B Zbh ZbN (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxu : Zd true stop_R stop_T (18374966859414961920,9,[5,1,2,0,4],false) := Zo (w := 8) stop_B Zah ZtB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxv : Zd true stop_R stop_T (1085102592571150095,8,[5,4,1,0,3],false) := Zo (w := 0) stop_B Zbj ZBm (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxw : Zd true stop_R stop_T (50529027,3,[4,0,3],false) := Zo (w := 0) stop_B Zam Zas (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxx : Zd true stop_R stop_T (12297829382473034410,6,[4,2,3,1,5],true) := Zo (w := 1) stop_B Zcw ZBu (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxy : Zd true stop_R stop_T (868082074056920076,5,[5,4,0,3],false) := Zo (w := 2) stop_B Zdg ZtI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxz : Zd true stop_R stop_T (23925738092625920,3,[1,4,2],false) := Zo (w := 32) stop_B Zam Zas (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zta : Zd true stop_R stop_T (9259542123273814144,3,[4,3,5],true) := Zo (w := 7) stop_B Zbh ZbN (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztb : Zd true stop_R stop_T (202116108,3,[4,0,3],false) := Zo (w := 2) stop_B Zam Zas (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztc : Zd true stop_R stop_T (13889313184910721216,6,[0,3,5,4],false) := Zo (w := 6) stop_B ZbT ZtT (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztd : Zd true stop_R stop_T (13835269164735971328,4,[5,0,4],false) := Zo (w := 14) stop_B Zdd Zle (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zte : Zd true stop_R stop_T (16557098929935,4,[5,0,1,3],false) := Zo (w := 0) stop_B Zea Zli (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztf : Zd true stop_R stop_T (17361641481138401520,8,[1,0,3,5,4],false) := Zo (w := 4) stop_B ZaI ZBF (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztg : Zd true stop_R stop_T (14355442855575552,3,[0,4,2],false) := Zo (w := 32) stop_B Zam Zas (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zth : Zd true stop_R stop_T (18374686483949813760,4,[0,2,5,1],true) := Zo (w := 24) stop_B Zka ZsC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zti : Zd true stop_R stop_T (3233857728,3,[4,0,3],false) := Zo (w := 6) stop_B Zam Zas (by decide +kernel)
set_option maxRecDepth 16384 in
def Zlt : List ZG := [(18014673391583296,3,[4,5],false),(1080880403243335680,5,[0,1,4],false),(3458817291183992832,5,[0,5,4],false),(2459528347070365696,3,[2,3,5],true),(18374966859414961920,9,[5,1,2,0,4],false),(1085102592571150095,8,[5,4,1,0,3],false),(50529027,3,[4,0,3],false),(12297829382473034410,6,[4,2,3,1,5],true),(868082074056920076,5,[5,4,0,3],false),(23925738092625920,3,[1,4,2],false),(9259542123273814144,3,[4,3,5],true),(202116108,3,[4,0,3],false),(13889313184910721216,6,[0,3,5,4],false),(13835269164735971328,4,[5,0,4],false),(16557098929935,4,[5,0,1,3],false),(17361641481138401520,8,[1,0,3,5,4],false),(14355442855575552,3,[0,4,2],false),(18374686483949813760,4,[0,2,5,1],true),(3233857728,3,[4,0,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztj : ∀ p ∈ Zlt, Zd true stop_R stop_T p := by
  intro p hp
  simp only [Zlt, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zxq
  · exact Zxr
  · exact Zxs
  · exact Zxt
  · exact Zxu
  · exact Zxv
  · exact Zxw
  · exact Zxx
  · exact Zxy
  · exact Zxz
  · exact Zta
  · exact Ztb
  · exact Ztc
  · exact Ztd
  · exact Zte
  · exact Ztf
  · exact Ztg
  · exact Zth
  · exact Zti
set_option maxRecDepth 16384 in
def ZBG : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(1,3,4)]),(1,[(1,0,2)]),(5,[(0,2,3),(1,1,5)]),(6,[]),(7,[]),(8,[]),(1,[(0,0,1),(1,0,1)]),(9,[]),(5,[(0,2,3),(0,3,4)]),(10,[]),(5,[(0,2,3)]),(11,[]),(1,[(0,0,1)]),(8,[(0,2,3)]),(7,[(0,1,4)]),(7,[(0,0,4)]),(12,[]),(4,[(1,1,3)]),(13,[]),(14,[]),(4,[(1,1,3),(0,0,5)]),(12,[(1,2,3)]),(1,[(1,0,1)]),(4,[(0,0,2),(1,1,3),(0,0,6)]),(4,[(1,1,3),(0,2,4)]),(4,[(1,1,3),(0,0,2)]),(4,[(1,1,3),(0,0,4)]),(4,[(0,0,4),(1,1,3),(3,5,6)]),(5,[]),(15,[]),(4,[]),(15,[(0,1,2)]),(15,[(0,1,2),(1,3,5)]),(15,[(1,1,4),(0,1,2),(1,3,6)]),(15,[(0,1,2),(1,1,4)]),(15,[(0,1,2),(0,3,4),(1,1,4)]),(5,[(0,3,4),(0,2,5)]),(15,[(0,1,2),(0,3,4)]),(15,[(0,1,2),(0,3,4),(1,5,6)]),(16,[]),(5,[(0,3,4)]),(1,[(0,0,2),(1,0,2)]),(1,[(0,0,2)]),(5,[(0,3,4),(0,1,5),(1,1,3)]),(5,[(0,3,4),(1,1,3),(0,1,5),(2,6,7)]),(5,[(0,3,4),(0,1,5)]),(5,[(0,3,4),(1,1,5)]),(4,[(0,0,4),(1,3,5)]),(4,[(1,3,4),(0,0,1)]),(4,[(1,3,4),(0,2,4)]),(4,[(1,3,4),(0,2,5)]),(4,[(1,3,4),(0,0,2)]),(4,[(1,3,4),(0,0,4)]),(4,[(1,3,4),(0,0,5)]),(1,[(3,0,2)]),(4,[(3,3,4),(0,0,3)]),(5,[(0,3,4),(1,1,3)]),(1,[(2,0,2)]),(5,[(0,3,4),(0,1,3),(1,1,3)]),(5,[(0,3,4),(0,1,3)]),(4,[(3,3,4),(0,0,1)]),(4,[(3,3,4),(0,2,4)]),(4,[(3,3,4),(0,0,2)]),(4,[(3,3,4),(0,0,4)]),(4,[(3,3,4)]),(2,[(1,0,2)]),(5,[(0,3,4),(0,1,2),(1,1,3)]),(2,[(3,0,2)]),(1,[(3,0,2),(1,1,3)]),(15,[(2,3,4),(0,1,2),(1,1,4)]),(4,[(3,3,4),(2,0,3)]),(5,[(0,3,4),(0,1,2),(1,3,6)]),(5,[(0,3,4),(0,1,2)]),(4,[(0,0,4),(2,3,5)]),(4,[(2,0,3),(0,4,5)]),(15,[(2,3,4),(0,1,2)]),(4,[(0,0,4)]),(4,[(0,3,4)]),(5,[(0,1,3)]),(5,[(0,1,3),(1,1,3)]),(4,[(0,3,4),(1,3,4)]),(4,[(0,3,4),(0,0,1),(1,3,4)]),(4,[(0,3,4),(0,0,1)]),(4,[(0,3,4),(0,2,4)]),(4,[(0,3,4),(0,0,2)]),(5,[(1,1,3)]),(15,[(1,1,4)]),(5,[(0,1,2),(1,1,3)]),(5,[(0,1,2)]),(1,[(1,1,2)]),(4,[(0,0,1),(1,3,4),(0,0,6)]),(5,[(1,1,3),(0,4,5)]),(4,[(0,0,4),(3,2,5),(1,3,4)]),(4,[(0,0,4),(1,3,4),(3,2,4),(2,0,7)]),(17,[]),(15,[(0,3,4),(1,1,4)]),(15,[(2,3,4),(1,1,4)]),(4,[(0,0,3),(1,4,5)]),(18,[]),(4,[(0,0,3)]),(5,[(0,1,2),(1,3,5),(0,4,6)]),(5,[(0,1,2),(1,3,5)]),(1,[(0,1,2)]),(4,[(1,1,4)]),(4,[(0,2,4),(1,1,4)]),(4,[(0,0,2),(1,1,4)]),(4,[(0,0,4),(1,1,4)]),(4,[(1,1,4),(0,0,5)]),(4,[(0,0,1)]),(4,[(0,2,4)]),(4,[(0,0,4),(3,2,5)]),(4,[(0,0,2)]),(4,[(0,0,4),(3,2,4),(2,0,6)]),(15,[(0,3,4)]),(4,[(0,0,4),(0,3,5)]),(4,[(0,0,4),(2,0,4)]),(4,[(0,0,4),(3,3,5)]),(4,[(0,0,4),(3,1,5)]),(15,[(2,3,4)])]
set_option maxRecDepth 16384 in
def ZdD : List ZP := ZBG.map (ZM true Zlt)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zds : ∀ x ∈ ZdD, ZbW true stop_R stop_T x := Zw Ztj (by decide +kernel)
set_option maxRecDepth 16384 in
def Zqz : List Nat := []
set_option maxRecDepth 16384 in
def ZqA : List Nat := [2363440,3431728,13713985,2896034,2363426,15635009,16159297,15701584,15643329,15701569,7687457,15700545,3431713,7691553,7687472,16175937,6622512,7691568,15607856,2896018,15701714,7770689,14578369,15643201,16175681,6730305,2363425,14313729,7691617,14364393,13768745,13964880,14030889,14630633,14561857,14045761,14364386,14302969,2363408,15635011,13697025,15643362,16425537,13964888,14095952,14562018,15635041,7691536,7720240,7185058,2363554,6622497,14048560,6652481,7728432,14314800,8252720,3961250,6655280,6722113,14297104,14559280,2896001,6787649,3493168,3964208,13830177,13830178,13830145,7691633,14030882,14047522,15701586,2896016,15701594,14513882,14497498,16441921,7687521,15958593,16494321,16421441,15897153,14630649,13963841,14029377,13980225,14062145,14364409,13697601,13767233,14094913,15643331,15635024,16708161,2371746,15827521,6652450,13898328,15701592,14048528,2896449,6660770,6652578,16178480,6623809,7184961,7717441,14581040,8219952,6626608,3428642,3052097,7246401,8219920,14628570,14297121,8224097,14297089,16494305,14430352,15643369,15701609,14030864,13982992,14030849,15697496,15635032,15644248,15701585,15643370]
set_option maxRecDepth 16384 in
def Zh : List (List Nat) := [[0,1,7,5,2,3,1048705,5112,5109,11,4795,1083,2342,1074,4803,3431],[769,3188,15,9,8,1048706,43,5205,2028,4780,2874,5117,760,4873,5120,3154],[1048703,3218,1048707,742,4798,4781,3820,1720,2294,751,2555,4134,4777,2571,3117,1048708],[4369,2840,20,26,2010,2886,4683,3116,1048709,19,2066,5139,61,4797,2554,1204],[3496,2472,890,4,93,1702,23,3821,1980,4806,1048710,2856,3099,3182,1752,2239],[18,2681,334,2164,4654,4322,1076,4825,1048711,4385,2241,56,3507,2822,4719,1048702],[1334,5129,2036,2904,2240,1048712,46,4799,872,58,1048700,1048699,3643,325,792,3430],[2034,4717,1048701,2257,4467,4796,3329,3489,1962,1213,1048714,4449,3164,4333,60,1020],[5130,4807,4199,1048715,2405,762,4019,2407,44,1048713,5149,1048720,1599,3311,1048716,1048717],[4405,4802,4114,1832,4368,1343,2075,1048704,2140,3100,39,1048695,1772,2862,1048718,2439],[1048721,899,1048724,2158,3773,3385,4387,3800,2223,3478,3414,4001,1048719,41,1850,5113],[4785,1704,13,4340,2222,4891,5165,744,1793,4821,3674,4264,2123,4397,51,4835],[5158,5110,3561,22,3494,5111,1106,1734,1828,1593,1285,1048742,1048696,1048722,4800,3180],[2383,5155,5159,3448,4788,2445,1048726,17,3738,1806,2682,1048698,1048697,3459,1048693,1048728],[4830,2831,5135,3659,3867,3932,327,1048727,1048745,4801,3955,3951,5123,95,4366,4360],[4363,1048744,1809,1048738,2701,2107,4351,3962,2747,357,1029,331,2205,89,3934,2894],[1048729,1048683,57,5114,3903,774,3229,2411,32,1048670,3345]]
set_option maxHeartbeats 0 in
lemma ZxA : ZcX Zf Zqz = true := by decide +kernel
lemma capStep {D D' : List Zi} (hD : Zc Zf D) (hs : List Nat) (h : ZdV Zf ZdD D ZqA Zqz D' hs = true) : Zc Zf D' := ZjB Zkx Zky Zds hD ZxA D' hs h
lemma capStepP (CP : List Nat) (hH : ZcX Zf CP = true) {D D' : List Zi} (hD : Zc Zf D) (hs : List Nat) (h : ZdV Zf ZdD D ZqA CP D' hs = true) : Zc Zf D' := ZjB Zkx Zky Zds hD hH D' hs h
set_option maxRecDepth 16384 in
def Ze : List (List Nat) := [[w3,w0,w2,w1,w4,w6,w5,w7,w8,w9,w10,w11,w12,w13,w14,w16],[w17,w18,w20,w19,w15,w22,w23,w25,w26,w28,w29,w30,w24,w31,w34,w27],[w35,w33,w36,w37,w38,w40,w39,w41,w43,w45,w47,w48,w49,w50,w51,w52],[w55,w57,w61,w63,w60,w62,w59,w65,w64,w68,w67,w66,w69,w72,w76,w75],[w74,w79,w80,w78,w85,w83,w84,w82,w87,w91,w90,w96,w95,w89,w103,w100],[w101,w102,w99,w98,w104,w119,w117,w118,w115,w110,w114,w116,w111,w112,w113,w109],[w127,w126,w125,w133,w131,w134,w135,w136,w108,w132,w150,w154,w152,w153,w148,w151],[w143,w149,w145,w146,w144,w147,w141,w142,w175,w171,w174,w173,w168,w170,w172,w167],[w169,w165,w166,w164,w160,w162,w163,w161,w159,w158,w204,w203,w205,w206,w198,w202],[w199,w200,w201,w197,w190,w191,w195,w193,w189,w194,w196,w192,w188,w272,w270,w271],[w273,w274,w256,w258,w259,w257,w261,w262,w260,w264,w265,w266,w268,w250,w255,w251],[w252,w253,w263,w254,w267,w269,w249,w241,w242,w248,w243,w244,w247,w245,w239,w240],[w246,0xf0f0f5ff00000000,0xf0f0aa00ffffaa00,0x70f77ffffffffff,0x11330022ffffaaaa,0x55ffaaaaaaaaaaaa,0xaa0055ff55ff55ff,0x555555ff55ff,0xf0f0f5f500000000,0xf0f0f5fff5fff5ff,0xf0f0f5ffffffffff,0x77ff77ff77ff,0x77ffffffffff,0xaaaa00aaaaaa,0xaa00ff00aa00aa00,0xf0f0fafaaaaaaaaa],[0xddffcccc55ff0000,0xffffaa00,0x88008800ff00ff00,0xaa000000ff00ff00,0xffffaa00ffffffff,0xffffaa00ffffff00,0xff00aa00ff00ff00,0xaa00ff00ff00ff00,0x11110000ffff0000,0x111155553333ffff,0x11115555ffffffff,0x55550000ffffaaaa,0x55ff000000000000,0xffff880000000000,0xffff880088008800,0xffffaaaaaa00aa00],[0xcccc0000eeeeaaaa,0xff00ee00ff00aa00,0xcccccccccc008800,0x88888888ffffffff,0xffffaaaaffffffff,0xcccccccc88880000,0xaaaa8888aaaa0000,0xeeeeaaaa00000000,0xeeeeaaaacccc0000,0xeeeeeeeeeeee0000,0xffffffffff00aa00,0xffff888888888888,0xffffaaaacccc8888,0xffffaaaaffff8888,0xffffccccaaaa8888,0xffffffffaaaa0000],[0xaaaaaaaa88888888]]
def ZxB : List Zi := Zl Ze 256 4 (unB 35 0x4200c3de4 1)
def ZxC : List Nat := [2678,2635,326,1803,3006,1852,3692,2438]
set_option maxHeartbeats 0 in
lemma ZxD : Zc Zf ZxB := capStepP ZxC (by decide +kernel) (ZdT Zf) (Zk 123 0 0 (Zb Zh 0 (unW 0 0))) (by decide +kernel)
def ZxE : List Zi := Zl Ze 256 5 (unB 43 0x130205a20640224060d428043824193d00843d8187a010803067960406081ef202280900c31044f9201862019e45060c41048120c1882d140c18ad0412018312a022403062541648060c4a80849e81845 15)
def ZxF : List Nat := [3707,333,2893,454,2212,2551,3709,3259,2367536,1397,3067,3766]
set_option maxHeartbeats 0 in
lemma Zaw : Zc Zf ZxE := capStepP ZxF (by decide +kernel) ZxD (Zk 123 1 0 (Zb Zh 13 (unW 0x5cadfc5fef8dfcdadfc5f23f239dfc94dfe74dfc5fef8df5d0df594df 4))) (by decide +kernel)
def ZhC : List Zi := Zl Ze 256 6 (unB 49 0x10812030656416101820321208342410190904fa12080c84810205047c3e41080684820d20840e024106910160a120c3488020d09061a44011c04830d2083424101869047012080c34d1025003060a5f85828483052fc0834241829 15)
def ZqB : List Nat := [3707,3319,16712257,1024,1373,72,2811,3323,2152,3709,3673,2420]
set_option maxHeartbeats 0 in
lemma ZqC : Zc Zf ZhC := capStepP ZqB (by decide +kernel) Zaw (Zk 123 15 0 (Zb Zh 10 (unW 0x3dadfc09dfa29df001e29df585df3a4df5d0df 3))) (by decide +kernel)
def ZhD : List Zi := Zl Ze 256 6 (unB 46 0x4a40c183095b0503062b25481c49e8104510205038b1144084948184520b057a0611482c900c18451027e0306114420480c184511b1203061144081419ac4510205067c1148900c18304520d03062b1148480c18ac45 15)
def ZqD : List Nat := [3707,1373,6726209,2900112,3319,454,16687681,2468,3771,3709,1404,3661]
set_option maxHeartbeats 0 in
lemma ZqE : Zc Zf ZhD := capStepP ZqD (by decide +kernel) Zaw (Zk 123 15 0 (Zb Zh 14 (unW 0xa801efa801efa8cdf04adf019dfc5f58ddfc5fc5fc09df049dff5f00 4))) (by decide +kernel)
def ZhE : List Zi := Zl Ze 256 6 (unB 46 0x4228c0c1931b074503042b602ca40c18ad80d03060c2b60480c1830ad1020503067f4408142419fd80724030425481c900c1095b07240304254420a40c189510229030625442ca40c18951080e0306254420480c1895 15)
def ZqF : List Nat := [3707,333,2633,3254,16687681,3771,2728,2178,7724336,3176,3596,3709]
set_option maxHeartbeats 0 in
lemma ZqG : Zc Zf ZhE := capStepP ZqF (by decide +kernel) Zaw (Zk 123 15 0 (Zb Zh 18 (unW 0x3eedf10f049dfc5f63dedfac0dff5ff5f049df6581df6585df42fa84df0e6 4))) (by decide +kernel)
def ZhF : List Zi := Zl Ze 256 6 (unB 47 0x1024503060c42168a060c18840a940c18310813f01830621082909060c427e0a120c18a04c1424183108281d2030628240304060c764806080c1885140c1018310e18182030622240904060c42100a0cf8188420140e3031 15)
def ZqH : List Nat := [3319,3707,1373,6726209,2900097,16687681,3323,2728,1397,1540,3176,3006]
set_option maxHeartbeats 0 in
lemma ZqI : Zc Zf ZhF := capStepP ZqH (by decide +kernel) Zaw (Zk 123 15 0 (Zb Zh 15 (unW 0x3d0df5cc5f10f9082dfc09df0f5f0c09dfdd0e29df589df 3))) (by decide +kernel)
def ZhG : List Zi := Zl Ze 256 6 (unB 47 0x29f2403040c42208a060818a01c902410310840281c586210805a8060c42100aa40c188408169c183108402d3030621082403060c401048060c18a008900c1831a0112018306280b2403060c40028a060c188421140c1831 15)
def ZqJ : List Nat := [3707,3319,16687681,333,6726209,2900112,3323,2208,2438,1527,3176,3709]
set_option maxHeartbeats 0 in
lemma ZqK : Zc Zf ZhG := capStepP ZqJ (by decide +kernel) Zaw (Zk 123 15 0 (Zb Zh 32 (unW 0xabac0df0f5fc5f396df049df54fdf549dfb801efb801efac0dfb801efae8df73f3dedf049dfae8dfdd049df6a801ef3dedfef8df6f5f003f10ff0f10fa801ef 8))) (by decide +kernel)
def ZhH : List Zi := Zl Ze 256 6 (unB 46 0x8345c2418791080e0306804408140c1b1520d3009043248345c2418c920d0904063244080c1019e5102030406c44420080c1a35807a924030c441e791410318102403040c4840900c103122c2403040c4a80900c1031 15)
def ZqL : List Nat := [333,3709,16712257,2900112,3323,2900097,3673,2468,2811,3771,3254,2178]
set_option maxHeartbeats 0 in
lemma ZqM : Zc Zf ZhH := capStepP ZqL (by decide +kernel) Zaw (Zk 123 15 0 (Zb Zh 29 (unW 0xac8dfc05df50bdfeb5dfef9dfac8df50fdfac8df5c7c3d4df351dfeb4df351dfcc0df351dfae9df6396df049dfa801ef42f396dfff0dfaacdff5f049dfa2f0 8))) (by decide +kernel)
def ZhI : List Zi := Zl Ze 256 6 (unB 47 0x1027b03040f50160a124e1ea00834249c3d08407049087a1081203470f42044d580c86cc081424190d084070190a1a10812030646420e2406091c842c140c1a3908102818355a2070daa041e50160a120c3ca00834241879 15)
def ZqN : List Nat := [3707,3319,2633,2468,16712257,3323,194,2811,3709,1404,203,15705688]
set_option maxHeartbeats 0 in
lemma ZqO : Zc Zf ZhI := capStepP ZqN (by decide +kernel) Zaw (Zk 123 15 0 (Zb Zh 25 (unW 0x42faa4dfc84df73fc09dfe2fe2faeadfc09dfaeadf0eef9df36fc09dfaecdf396dfaecdf396dfa84dfaecdfa84dfe3adf5c6dfac8dfac8df 7))) (by decide +kernel)
def ZhJ : List Zi := Zl Ze 256 6 (unB 46 0x420480c19b51080e090644442c140c1a85102050306c6442c140c193d1020d03064f4408980c193d0010e03064f4420380c193d1020e03064f44081424193d80b05090640600834241901108026c030f440ab40c103d 15)
def ZqP : List Nat := [3709,15962689,16687681,3707,2186,3673,2468,194,3766,3067,2633,13968976]
set_option maxHeartbeats 0 in
lemma ZqQ : Zc Zf ZhJ := capStepP ZqP (by decide +kernel) Zaw (Zk 123 15 0 (Zb Zh 25 (unW 0x6589df5c6aa4dfa84df030df030df0eb5df030dfc5f0c801ef551df0549df6e2f54ddfe2f54ddf84faeadfa84df 6))) (by decide +kernel)
def ZhK : List Zi := Zl Ze 256 6 (unB 48 0x42008168819000421ec0c1a0421b8480c190408a0cc0c190420380ce8190420a00c58198c08a00c10198c0814e810190420a00c54190408140c131d042060147161042060b80d610420a00c188504206014715d042060140d5d 15)
def ZqR : List Nat := [3319,2728,463,194,2811,8228144,2633,14634729,14301217,3063,1032,2438]
set_option maxHeartbeats 0 in
lemma ZqS : Zc Zf ZhK := capStepP ZqR (by decide +kernel) Zaw (Zk 123 15 0 (Zb Zh 29 (unW 0x4d840df50fdfeb5df70fdfd801eff801ef5c0901ef84f1f801efefedfd801ef395df03d0dfe7adf03d0df3a4dfe801efd20df3dedfd20dfd20df70fdfe801efd801ef 9))) (by decide +kernel)
def ZhL : List Zi := Zl Ze 256 6 (unB 43 0x1022859030467e040ac20cc08385d8419 3)
def ZqT : List Nat := [1852,15705665,3771,2220,1158,3319,3067,2633,3709,13701121,14634729,3006]
set_option maxHeartbeats 0 in
lemma ZqU : Zc Zf ZhL := capStepP ZqT (by decide +kernel) Zaw (Zk 123 15 0 (Zb Zh 2 (unW 0x740df1901ef 1))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxG : List Zi := (((ZhC ++ ZhD) ++ (ZhE ++ (ZhF ++ ZhG))) ++ ((ZhH ++ ZhI) ++ (ZhJ ++ (ZhK ++ ZhL))))
set_option maxRecDepth 16384 in
lemma Zs : Zc Zf ZxG := (Za (Za (Za ZqC ZqE) (Za ZqG (Za ZqI ZqK))) (Za (Za ZqM ZqO) (Za ZqQ (Za ZqS ZqU))))
def ZhM : List Zi := Zl Ze 256 7 (unB 56 0x200834241018296c0834241018290834882410182908345c241018298c0814581018290420380c541829042060140d6029042008140d6029c42008140c84290420380c18842904200814715c29042008140d5c29c42008140cbc29042008140c8569042008140cbd69 15)
def ZqV : List Nat := [3319,3707,16712257,2900130,14301217,2811,333,3323,2940,3673,3709,194]
set_option maxHeartbeats 0 in
lemma ZqW : Zc Zf ZhM := capStepP ZqV (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 68 (unW 0x161fa6f1313e45df1f8fa6f1749dff8fa6ff8ff8fa6f408d9badff8f2111ef9fadff8f6f011ef5a9df7c95fd20df5d5cabd20dff011ef95f00d20df5a9dff011efd20df5a9df6095ff011ef6f011ef8f0001ff520dfe49dfd20dfe49df5a9dfe8f3bf051dfe15dfe49df5a9df520dfe8fe51dfd011ef0d1df 16))) (by decide +kernel)
def ZhN : List Zi := Zl Ze 256 7 (unB 56 0x7c2c140c1018297c08340c1018298c08340c1018298c09400c1018298c08380c1018290834a80c1018298c0814241018294c081424101829e4081424101829f40814241018297c2c1424101829202c14241018296c2c1424101829740834241018297c083424101829 15)
def ZqX : List Nat := [3319,16712257,3707,2900112,14301217,1373,2811,3323,2980,3709,3673,329]
set_option maxHeartbeats 0 in
lemma ZqY : Zc Zf ZhN := capStepP ZqX (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 47 (unW 0x9badfed4bf19badf51f4bf151f1200001ff4bf3111ef2111efff0001ffa6f123f423f23f012111ef12111ef23f23f312111efe8f12111ef9badf661fa6f13311baf19badfc5f 9))) (by decide +kernel)
def ZhO : List Zi := Zl Ze 256 7 (unB 55 0x20b051703060a40041a2e060c14840838cc0c182909f81028483052813020509060a4010160a120c14a0082c14241829a0105828483052008020d09060a44160a2e120c148008345c241829405828184830528020d0309060a42101c062c0c14840a040c101829 15)
def ZqZ : List Nat := [3124,1373,16712257,2900112,8228144,3771,2152,3707,2811,3319,2421,2980]
set_option maxHeartbeats 0 in
lemma Zra : Zc Zf ZhO := capStepP ZqZ (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 89 (unW 0x8ded8d51f96adf48d7c1df471fcbf8d28fdf43cf23f08d04bfef0df23f65c95f323f3395f942df33628fdf395f39011ef0e371f95f3396adf335c71f97fdf328fdf23f33cf3cf39011ef38d68db70df96adf48d71fcbf8d28fdf43cf23f0e8dedbaf51f97fdfe4fdf4bf5cdf0df4bfbaf010dfec1df0 15))) (by decide +kernel)
def ZhP : List Zi := Zl Ze 256 7 (unB 57 0x20b2c0509040a5f8103868482052200840342410290004201a12081482070d5b09040a410386a40482052081c359024102900041a76120814820b053009040a40010698048205208345cc0241029040e1a2e062a1482070d1709150a6891810281830528c2008140c1829 15)
def Zrb : List Nat := [3323,8228144,16712257,2900112,3771,2404,3707,3774,333,2811,2468,3677]
set_option maxHeartbeats 0 in
lemma Zrc : Zc Zf ZhP := capStepP Zrb (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 51 (unW 0x391f9fe9f42fe17df13e9f33f9f33109011ef23f0f9f8b8b109011ef23f08df9f8d8d109011ef23f0440e9f4e9f423fab4bf4bf23f9fadf95f 8))) (by decide +kernel)
def ZhQ : List Zi := Zl Ze 256 7 (unB 57 0x15102050306344084010281831a20408340c1018d10204a006080c6881020e030406344081028482031a2040814581018d1b8040e1a060814d102075003040a410386ad8182052040839640c10297e160e0a1208149302100509040a440588028482052082c4014241029 15)
def Zrd : List Nat := [3323,16712257,3709,2900112,8228144,194,2811,333,3771,3317,3707,2633]
set_option maxHeartbeats 0 in
lemma Zre : Zc Zf ZhQ := capStepP Zrd (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 40 (unW 0x23f023f9fadf961f23f023f023f5bf009fadfa011ef5a9df4bf1f9f23f3cf4bf1d70df246f123f4bf23f401df6e9f133e9f33 7))) (by decide +kernel)
def ZhR : List Zi := Zl Ze 256 7 (unB 56 0xc42008140c186904202c140c1869042008340c1869042008e00c1869042008380c186904200814241869204c08142418690409bc0c101869c408140c1018690408340c1018690408e00c1018690408380c101869040814241018694c081424101869042008140c1b21 15)
def Zrf : List Nat := [3707,3319,16712257,14052656,2178,14634729,2208,96,1024,3709,2152,3067]
set_option maxHeartbeats 0 in
lemma Zrg : Zc Zf ZhR := capStepP Zrf (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 50 (unW 0x23ff011efe8fe4fdf695f23f695f42f95ff011ef71f95f065c23f71f95fab671f395f51f5111efa6f56adf3111ef23fe8f623f5c23f3111ef23f0623f71f7c2111ef71f323f4cf3bf4111ef 10))) (by decide +kernel)
def ZhS : List Zi := Zl Ze 256 7 (unB 55 0x1020503042f3e420420de06083480081f240c1069081080681820d2102103803041a4204201c060834a02c1c14241069081080284820d3302100509041a50040e1a12083480081c34241069401039c04820d2002073809041a421004de060c348422b8140c1869 15)
def Zrh : List Nat := [3323,16712257,3709,2468,1154,3771,8228144,2811,194,3707,333,3673]
set_option maxHeartbeats 0 in
lemma Zri : Zc Zf ZhS := capStepP Zrh (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 64 (unW 0xa20dfe8fe15df0d1df51ff9f46f2f8f51f223f00669bddf46f9bddf042f165c7c3e9fab1f9f33bbddff2f3007c9bddfe9fab1f9f339bddf3bbddf7c33146f51f356adf0ed346f61f61fdbf0 10))) (by decide +kernel)
def ZhT : List Zi := Zl Ze 256 7 (unB 56 0x408380c10190904081424101909f40814241019090408140c11c0f9042008140c18f904202c140c18f9040b280c1018f90408340c1018f9040abc0c1018f90408380c1018f90408480c1018f9040814241018f90408140c109cf90408140c1084f90408140c111cf9 15)
def Zrj : List Nat := [3707,3319,1024,16180033,2980,2186,2811,2633,2152,3709,15705688,2933]
set_option maxHeartbeats 0 in
lemma Zrk : Zc Zf ZhT := capStepP Zrj (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 33 (unW 0x3111efe49df0000edf623fe49df71f000edf66111ef00edf71f300edfe5ddfd00001ff31161fa6f1e023fe5ddfe8fe5ddfe2fe5ddfdf0001ff 8))) (by decide +kernel)
def ZhU : List Zi := Zl Ze 256 7 (unB 56 0x408140c1933390408140c11c159045008140c195904202c140c19590408480c1019590420140c1831590408140c101b350408140c101b310408140c101a3d045008140c1909040b2c0c101909c408140c1019090408340c1019090409880c1019090409f40c101909 15)
def Zrl : List Nat := [3707,3319,2367504,16712257,7695664,3323,2728,2178,2152,3709,2811,2633]
set_option maxHeartbeats 0 in
lemma Zrm : Zc Zf ZhU := capStepP Zrl (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 34 (unW 0x525dfe8fdbf0e15df3941dfbaf71f00adff9fbb061fc5f61f525dfb40001ffdbf979df00adff5f6b0001ff1e06a6f0060084f1 7))) (by decide +kernel)
def ZhV : List Zi := Zl Ze 256 7 (unB 52 0x81c900c1030454081548183045408a40c18304540a080c183045420140c18304546c140c183045408340c183045408380c183045408480c183045408142418304581c340c10ac4581c480c10ac45408140c18ac4582c140c18ac45408140c199445 15)
def Zrn : List Nat := [3323,8228144,2900112,3709,2468,1373,6726209,462,3707,3006,2182,2412]
set_option maxHeartbeats 0 in
lemma Zro : Zc Zf ZhV := capStepP Zrn (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 55 (unW 0xcfdfc40001ff0c7df160df7b04b0001ffc40001ff10ff5f0f5f0f5f5b0001ff03750001ff039bddf52ddf03aa0001ff9bddf750001ff52ddf03470001ff034b0001ff0c7df60e4fdf7b0c7df5c0e4fdf7b670001ff084f95f17f095f9bddf00d1df61f 13))) (by decide +kernel)
def Zef : List Zi := Zl Ze 256 7 (unB 51 0x11b0b05030611402041a060c22c082c340c1845008107018308b020b0e0306114020424060c22c082c480c1845008102848308b020b050906116040a06820c22c08140dc41845810901820308b020503700611402040e0ad622c081c1411ac45 15)
def Zlu : List Nat := [1373,16687681,3707,6726209,3319,2900112,3323,2178,2468,3709,64,2487]
set_option maxHeartbeats 0 in
lemma Zlv : Zc Zf Zef := capStepP Zlu (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 57 (unW 0xc5f10f9071f10f0e010f52ddfe8f10f10f0071f0e010f52ddf10f10f5c71f10f5c73ff0fe8f910fe8f071fe8f0e010fe8fdbfa6f42f7ca6fe8f5cd07df71fe8f0e2ed660df7bed390001ffa6f 10))) (by decide +kernel)
def Zeg : List Zi := Zl Ze 256 7 (unB 54 0x408140c18309510b0503060c256c1c140c10ac95102070503b01144081c4948104520b07057a0411482c1c900c1045102077e03041144201c480c10451020b0552061144082ca40c18451020b82030611445008140c1845139020503061144202c140c1845 15)
def Zlw : List Nat := [3707,1373,6726209,3254,2900112,16687681,3771,2208,2438,3709,3323,462]
set_option maxHeartbeats 0 in
lemma Zlx : Zc Zf Zeg := capStepP Zlw (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 42 (unW 0x10f71f3111efdbfdd310ff2f4d350ddfe9f6dbfa72df905dfe9fe8f02ebfab42f7ce8f6066f2f66ab10f10f46f10f010f010f590001ff 7))) (by decide +kernel)
def Zeh : List Zi := Zl Ze 256 7 (unB 51 0x1080503060c656100e5206084ac081ca40c1095858394818212b08070e0304256100e2406084a80420140c1895008102818312b080205030625402160a060c4ac202c140c1895810582818312b072903040c254020a060c184ac20140c183095 15)
def Zly : List Nat := [3707,1373,6726209,3319,16687681,3771,2438,2988,3104,2900112,2486,3709]
set_option maxHeartbeats 0 in
lemma Zlz : Zc Zf Zeh := capStepP Zly (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 69 (unW 0x972dff5f0d1df7c42fa79df7c42f00edfbbbdf7c6600adf5c00adf99ed995f9961f9910f9971f23f0e923f10f671f910f2e910f610f10f71f5011efc5f5011efe9fe9f9950ddf95011ef03f7111ef94f942df942df99110f6011efc50001fff5f6c0001ff 13))) (by decide +kernel)
def Zei : List Zi := Zl Ze 256 7 (unB 54 0x61008140c19291084b0503064a602c1ca40c10ad20b290304062b601c340c1030ad8071203040c2b4420140c1830ad80b0503060c2b48340c101830ad2120304060c2b44081c1458120d102050304068344081c1410820d102070503047f44081c142411fd 15)
def ZlA : List Nat := [3707,1373,8228144,2900112,3319,2763,16687681,3771,2208,3323,194,3661]
set_option maxHeartbeats 0 in
lemma ZlB : Zc Zf Zei := capStepP ZlA (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 50 (unW 0x306c5f95f3cf6a6f93fdf650ddf160df93fdf5c50ddf160df260001ff9940df94ff5ff90001ff35f270001ff63b89df5cfcbf860001ff525df27f5cfcbf860001ff525df27fedbaf0e87dfbafbaf624cf09f2 11))) (by decide +kernel)
def Zej : List Zi := Zl Ze 256 7 (unB 51 0x102050306720c6100a060c4018c08141019f0318102818246063020503728c0c6100a060c5e1880420140c1931840102818326314020503064c610a60a060c98c0a8c0c10193184028182032631b050304064c402100a060c94c2008140c1929 15)
def ZlC : List Nat := [3319,16687681,3965346,3323,2728,2900112,2893,333,3673,3707,194,3006]
set_option maxHeartbeats 0 in
lemma ZlD : Zc Zf Zej := capStepP ZlC (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 69 (unW 0x525df3e8f00dbdfa6f525dfc90001ffe45df9a9df560001ffbb525dfc5fe8f0525df6e8f0ec1df0dbdff5f61f94f3942df339aadfa6f28fdf95f99c5f61f393c011ef391ca0001ffa6f0a6fc011ef3e46dfc011ef94f3942df39111ef9aadfa6f28fdf95fbb6df08111ef061fbb6df30 14))) (by decide +kernel)
def Zek : List Zi := Zl Ze 256 7 (unB 51 0x108120304060c6362406080c18c08a4241018318f8284820306308050904060c6360a12080c18c20140c6418318402818a8306308050335060c6100a06e00c18c20140c189c31840281831086308050306470c6040a080cd618c201c140dc831 15)
def ZlE : List Nat := [3124,3707,2468,7695664,16687681,1154,3323,3709,6726209,3624,2186,1935]
set_option maxHeartbeats 0 in
lemma ZlF : Zc Zf Zek := capStepP ZlE (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 31 (unW 0x9bddfe4fdf69bddf3e4fdf560001ff19f1609bddfa2f23f71fdbf03095f1b90001ff7111ef00adfe49df1e61fed660001ffda0001ff0cfdf 7))) (by decide +kernel)
def Zel : List Zi := Zl Ze 256 7 (unB 52 0x420a40c10183146ca40c101831408900c101831008900c10183182c900c10183147c140c1018314b4140c1018315d0140c1018314d8140c1018315cc140c101831420340c10183146c340c10183146d880c101831420380c10183146c380c101831 15)
def ZlG : List Nat := [3707,3319,16687681,6726209,2900112,1373,72,3323,3673,2208,3624,3766]
set_option maxHeartbeats 0 in
lemma ZlH : Zc Zf Zel := capStepP ZlG (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 57 (unW 0xab5c46fa71dfbb9df0ab6f5f935dfa79df01d60001ff94f6cbf01645f694f7c1df760001ff71fab0001ff5011ef00350001ff05c6bfcafeddbf3030303046fcbf03cbf03046f030 9))) (by decide +kernel)
def Zem : List Zi := Zl Ze 256 7 (unB 51 0x102053303060c6040acc060c18c2014dc0c18318402c2818306201080509060c610040a120c18c500814241831840582848306302051709060c6100a06120c18c20140d2418318402818b0306308050341060c6040aa4080c18c081698101831 15)
def ZlI : List Nat := [3766,1503,6726209,2900097,16687681,2208,3323,3707,1024,1852,3188,3176]
set_option maxHeartbeats 0 in
lemma ZlJ : Zc Zf Zem := capStepP ZlI (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 52 (unW 0x39306011efec1df61f6011efd1f19fbf2dfdbf94f5c4c3942df35c9aadf6011ef28fdf95f6011ef99661f371f93976df0395f905f160001ff05bdfed71f0dbdf71f0ebdf71f3111efab03111ef3c0001ff0 11))) (by decide +kernel)
def Zen : List Zi := Zl Ze 256 7 (unB 51 0x114020d03060c610161a060c1880420980c18318401130183063080b2603060c62804ce060c1880420380c1831840107018306314020e03060c610161c060c1880420480c1831840109018306314021203060c6101624060c18c08145c0c1831 15)
def ZlK : List Nat := [3707,1373,6726209,3255,16687681,2900097,3771,2208,3709,3673,1024,2438]
set_option maxHeartbeats 0 in
lemma ZlL : Zc Zf Zen := capStepP ZlK (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 60 (unW 0x30395f994f4c0e395f6011ef52ddfed10ff5f61f371f10f395f10f310f94fa111ef0e395f3111ef52ddf06f10ff5f071f10f30395f10f94f0e395ff3f52ddf05f10ff5f760001ff71f10f310f95f10fed7a0001ff 11))) (by decide +kernel)
def Zeo : List Zi := Zl Ze 256 7 (unB 51 0x1070503a4040c6100a07620818c08140c122c31810281826786201082903060c6100452060c18c5008a40c183184059481830631d080503060c69a100a060c18c204c140c18318a0d82818306308390503060c402101a060c18c2008340c1831 15)
def ZlM : List Nat := [3323,3709,2468,16687681,8228144,2900112,2633,333,3707,72,3774,2186]
set_option maxHeartbeats 0 in
lemma ZlN : Zc Zf Zeo := capStepP ZlM (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 73 (unW 0xd1fe87dfe9fdbf52ddfe87df660001ffdbf0cfdfda0001ff950001ffed094f5cddf5f6ddf5f590001ff940dfbb9dfddd50001ff979dfdda90001ff3260001fff5fd1f0af304d05f3f3f6cf3dbf3dbfebf335f95f995f3061f3e4fdf961f94f96adf0e3e4fdf95fdafdbf99f5f61fe5bdf33cf9 15))) (by decide +kernel)
def Zep : List Zi := Zl Ze 256 7 (unB 54 0x408b0380c1031108101203040c440840480c10311022c1203040c440814c00c1031102055903040c440816400c1031108072909040c40081c9024103113f070509040c604c1c14241031108100509040c440840142410311022c0509040c440814c0241031 15)
def ZlO : List Nat := [3323,16687681,3771,8228144,2900112,3709,2468,454,2633,3707,463,3774]
set_option maxHeartbeats 0 in
lemma ZlP : Zc Zf Zep := capStepP ZlO (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 30 (unW 0xe9f3e4fdf52ddf525df3cf525df3cf56f10ff60001ffbb9dfd07df1125cf1af94f5011ef03cf06e9f52ddf5b0001ff93dbf 7))) (by decide +kernel)
def Zer : List Zi := Zl Ze 256 7 (unB 51 0x10207d003040c636580a060818c2040340c10318108068182063022c0d03040c4020e8a060818c201d140c10318103a281820630b074503040c6040f4a060818c081df80c10318108130182063022c6703040c610201c060818c0840380c1031 15)
def ZlQ : List Nat := [3707,1373,3319,6726209,16687681,2367504,3771,1821,3323,2178,1397,2468]
set_option maxHeartbeats 0 in
lemma ZlR : Zc Zf Zer := capStepP ZlQ (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 40 (unW 0x969df23ff9f93fdf3e4fdfdbf93fdf23f3cf93fdf23f3cfd07df10f29f35f10f860001ff10f5011efa79df52ddf52ddf45f652ddf71f1e9f617f270001ff68b0001ff23f23f352ddf23f 10))) (by decide +kernel)
def Zes : List Zi := Zl Ze 256 7 (unB 55 0x1020304068d4204d806080d1a8408b0480c12c90840382d402062108070552040c42040e0b4e0818842040a40c1031081081481820621022c2903040c42100e4806081880201c900c103140103920182063402072403040c50160e48060818881ea4900c1031 15)
def ZlS : List Nat := [1373,3707,2468,6726209,3254,1154,16712257,3771,7695664,3323,198,2421]
set_option maxHeartbeats 0 in
lemma ZlT : Zc Zf Zes := capStepP ZlS (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 97 (unW 0x46f4094f46f84f023f946f00cdf71fec1df000dbdf5a9df96adf00dbdf5a9df96adf820dfec1df96adfb111ef525df4cf46f00cdf14fdf4cf97ddf46f6e08dfdbf6e88dfdbf670001ff97ddfddf2ff5fe9fbb9df634d3193fdff0fe9f470001ff97ddfe4fdfbb9dfd07df45f146f160dff8f36f160df360001ffba0001ffe9fbb9df850001ff5011efe4fdfe9f045f71f46fe9fc90001ff850001ff160df45f46f60e9fb90001ff950001ff10af20d0001ff94f10 23))) (by decide +kernel)
def Zet : List Zi := Zl Ze 256 7 (unB 57 0x1080205090668408107018203342040838241019a102040a06080d68dc02070d030432400103868482192081c345c2410c902040a60120864810205170906324081068182031920408380c1018c9041a5406080c648102050904063240008101820359a040a040c101acd 15)
def ZlU : List Nat := [2811,3644,15705688,1024,1373,324,3323,3319,2633,13834274,3707,1852]
set_option maxHeartbeats 0 in
lemma ZlV : Zc Zf Zet := capStepP ZlU (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 91 (unW 0x23f61f28fdf740df28fdf28fdf61f071f71f4bf2f9fe17dfe111ef0c7df71ff9f0e2e17dfe17df42f20cfdf0d111efc111ef549df00cfdf65c20ecbdf0cfdf6ebf94f6ebf94fc111efc5febfcbf94f4bfebf94fc5f51fcbfc111ef04d0001ffebf94f5a9df5a9dfbb6df405a9df94f57c1df7c1df05a9df010df71f0e6df0e6df05a9dfc111efa011ef5a9df4071f9b6df05a9df5baf71fec1df0 20))) (by decide +kernel)
def Zeu : List Zi := Zl Ze 256 7 (unB 52 0x42008340c187942008380c18794200814241879408145c24187982c1424101879008342410187981c34241079d540838c024124d42008140c1a01408380c101a0142008140c1a49408380c101a4942008140c1a45408380c101a4542008140c19a1 15)
def ZlW : List Nat := [3707,3774,16712257,13834274,1332,3323,1024,3709,64,2811,2633,15705688]
set_option maxHeartbeats 0 in
lemma ZlX : Zc Zf Zeu := capStepP ZlW (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 64 (unW 0xebf46f5c71f71f94f46f46f71f94f6671f94f42febf71f94f16976df549dff9f19aadf60211ef73f71f171f549df0f111ef71f071fe4fdf549dfe55df4de17dfa6f0cfdfa6fc5f71f06095df0a6fa6f4bf4bf71f7d0001ff4bfebfa6f061f740dfa6f 13))) (by decide +kernel)
def Zev : List Zi := Zl Ze 256 7 (unB 56 0x408980c183d0d04201c480c1119045008140c191904202c140c19190408480c101919042c1c140c123904081c140c12ad04081c16a810797c081c340c1079202c1c142410797c081c3424107920081c34241079b4081c34241079081c345c24107904202c140c1879 15)
def ZlY : List Nat := [3707,3319,15962689,16712257,333,3323,2367504,2633,2811,2208,1852,194]
set_option maxHeartbeats 0 in
lemma ZlZ : Zc Zf Zev := capStepP ZlY (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 65 (unW 0x61f28fdf61f28fdf61f2211ef93fdf6e4fdfab0cfdf525df61fa76df73fab95f42f525df6cbf3cf10f66525df6a76df0cfdf26e1f9badf94f46f19badfdbf0c7df6e2f0cfdf09badfdbf549df016e2fe4fdf0cfdf13cf0cfdf042fe8bdfbb0cfdfebf46fbd0001ff94f95f 14))) (by decide +kernel)
def Zew : List Zi := Zl Ze 256 7 (unB 51 0x1080b0503470f6042406088e1ec202c140cbc3d840106819787a0102050306b5610040a060d6ac200816b0190d898102818321b080b05030643610041a060c8680408980c190d840107018321b080205090643610040a064e86c2008140c850d 15)
def Zma : List Nat := [3709,2468,2811,2178,14634729,15705665,1852,3766,2551,3707,14034985,2633]
set_option maxHeartbeats 0 in
lemma Zmb : Zc Zf Zew := capStepP Zma (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 55 (unW 0xc5f525df0afbaff5fbafd1f1ee2f61f071f252df23f942df7c1df7c1df023fe2fc111ef6e2fe2f5c0ebf0bafe2f3d011efe2f3d011ef1ee2f61fe2fe2f77f94f4111ef7c1df7c1dfab5cd011efc50001ffe2f5a0001ffe2f051df1e0001ff051df 13))) (by decide +kernel)
def Zex : List Zi := Zl Ze 256 7 (unB 52 0x42008340c9c3d42008980c9c3d42008380c9c3d4200814249c3d82c1424109c3d0083424109c3d45008140c843d4202c140c843d42008340c843d42008980c843d00420380c843d42008380c843d420081424843d408382410843d45008140d1c3d 15)
def Zmc : List Nat := [3707,3319,15705665,2980,1397,64,14634729,2633,3709,14052656,2178,2664]
set_option maxHeartbeats 0 in
lemma Zmd : Zc Zf Zex := capStepP Zmc (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 54 (unW 0xebf00cdf5ce2f00cdfe2f0e2f65c00cdfe2ff8f16e15dff8f1f8fdbf696adf935dfbb00cdf100cdf00e15df4211ef00f8ff20dff20df094ff20df4d7c1df03cf0620df00f2fb6f00d1dfc5f5e0001fff8f 11))) (by decide +kernel)
def Zey : List Zi := Zl Ze 256 7 (unB 56 0x420081618183d04fc081424183d0450081424183d204c081424183d04202c1424183d0420083424183d0420089824183d0420083824183d0408385c24183d0420380c58183d0408174410183d4c08142410183df408142410183d045008140c9c3d04202c140c9c3d 15)
def Zme : List Nat := [3709,2811,2468,2633,3707,3766,194,1397,2551,15705688,2186,14634729]
set_option maxHeartbeats 0 in
lemma Zmf : Zc Zf Zey := capStepP Zme (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 27 (unW 0xe2f61f5740df09f03f63e2f63e2fe2fecfe2ff8ff8f40a0001ff0740df0740dff8febf7e0001ffe2f 6))) (by decide +kernel)
def Zez : List Zi := Zl Ze 256 7 (unB 52 0x82c1424101901008342410190100409b00c103d0040a040c103d4214c140c183d45008340c183d4202c340c183d4202c980c183d45008380c183d4202c380c183d45008480c183d4202c480c183d408385c0c183d40838cc0c183d420081554183d 15)
def Zmg : List Nat := [3709,2811,2980,2633,194,3774,15705688,2178,1032,3707,1397,15647427]
set_option maxHeartbeats 0 in
lemma Zmh : Zc Zf Zez := capStepP Zmg (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 70 (unW 0x16e45dfe5ddf100edff9f17c96adfbbe55df71f8211ef71f7211ef71fd111ef10000edf06211ef3cf0dbdf042f405a9df94f696adf023f005211efdd040094f55023f005211ef61fe2f61fe2f61f61fe2f61f0e2f0060001ffe2fff0df23f461fe2f 13))) (by decide +kernel)
def ZeA : List Zi := Zl Ze 256 7 (unB 51 0x1080b05030644610041a060c88c2008980c1911008407018322308020e030644610040a120c88c083824101911008102818327b08020503064f628040a060c80c202c140c19018401068183203080226030640610041c060c80c200814241901 15)
def Zmi : List Nat := [3707,3774,15962689,15704641,2980,3965346,1397,3709,194,3323,2633,2811]
set_option maxHeartbeats 0 in
lemma Zmj : Zc Zf ZeA := capStepP Zmi (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 61 (unW 0xf20df661ff20df6003f94ff20dff0f23f07011ef0d1df3cf6605bf3bfa211ef19fe4f06f7ce45df71fc011ef61f6ab61fab60f2fbfadf61f061f252df0d1df61f0942df09211efab7ca011efe2febf6e2febf5c0ee2f6be0001ffe2f 12))) (by decide +kernel)
def ZeB : List Zi := Zl Ze 256 7 (unB 51 0x1080e090621a045006080c4280420480c191e840c03828e2eb08180705035d63a040e500840c081ca088108181140182031031802051c0457630040a0608aec08a00c1018bd8a0102818336b080b0503066d6042406080cdac5008140c1911 15)
def Zmk : List Nat := [3709,3965346,73,2144,16712257,3707,2468,3323,8228144,1154,2633,3067]
set_option maxHeartbeats 0 in
lemma Zml : Zc Zf ZeB := capStepP Zmk (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 61 (unW 0xa011ef5bff60001fff2f9f9dfb9fb2fe45dfa6f1a011ef5bfd60001ff42f9f9df61f61f6e08df61f61f5ce08dfe87df2bafbafa6fbaf623f0e42df4dbaf0e42dfbaf010dfa6fec1df161fe45df3cf73fab97cdf95f42f525df9bddf7f0001ffe45df3cf10f525df61fe45df3cfc011ef 14))) (by decide +kernel)
def ZeC : List Zi := Zl Ze 256 7 (unB 51 0x1020e6109040663a040a74080cc081488e810198107019d02032020d2a160406a0450062c080c8202c1424641a040106848c834020d17091906a045006082a0c80420480cd41a040582848313c08020d090627a30040a3808b0c6008b80c1161 15)
def Zmm : List Nat := [3766,2728,15704641,1503,1674,8228144,3707,3709,3323,2811,194,2900130]
set_option maxHeartbeats 0 in
lemma Zmn : Zc Zf ZeC := capStepP Zmm (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 65 (unW 0x4cfe8febfc011efa2fe8f73f9fadf94f0f9f00c111ef694f0b211ef5bf6211eff8ff9ff9f4cf71f71f705df42f6bf71f71f66211ef972dfc011ef66211ef61f71fb211ef5bfb50001ff6211ef4cfe90001ff71f5bf1af6211efebf4cf03ff0f972dfc011ef03ff60001ff71f61fb2f94f6b2f94fbf0001ff 15))) (by decide +kernel)
def ZeD : List Zi := Zl Ze 256 7 (unB 51 0x102ad03040680204f606080d42060b80c10198d8c1701820331d0228030406610045006080cc6c08a00c1019b701090182033022822030406604506e06080c84c083424101a1e8106848203413023809040687a04fa12080d00834a824101a 15)
def Zmo : List Nat := [3319,3707,1540,1117,3673,320,8228144,16179777,2811,14634729,3644,2208]
set_option maxHeartbeats 0 in
lemma Zmp : Zc Zf ZeD := capStepP Zmo (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 72 (unW 0x4bfb211ef960001ffb9fbafcbfec1df4bfb211ef6cf360001ff705dfddbafcbfec1df0161ff9f01394fa7cdfab785df705df7c1df71f71f4bf4bf00af71f4bf4bf03e45df46f525df4cfebfc011efff0df46fcbfbaf7c1dfec1df19fb211efa011efcbfe4fb211efa011efe4adf19fb211efa011efcbf730001ffb211efa011efcbfb211efa011ef4d0001ffcbf 18))) (by decide +kernel)
def ZeE : List Zi := Zl Ze 256 7 (unB 51 0x1080e870306a10300a38060c804fc2c14241a0409858284834013f020d090681026041a120d0204c08e0241a01068b9504835080205610906610040a06740c8042038dc581a00840901a08351f0205610406610300a38080cc6c6014701019 15)
def Zmq : List Nat := [3319,2811,2208,15705688,2633,463,194,2900130,14634729,3707,3709,2421]
set_option maxHeartbeats 0 in
lemma Zmr : Zc Zf ZeE := capStepP Zmq (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 56 (unW 0x60001ff5bfbf2df94f94f5d23f7f0001ff71fb40001fffa0001ff5bf250001ff5b0001ff0af5bf6030001ff28fd40001ff5bfe8f740df28cdff0fe8fbb6df0aff011ef9fadf94fc111ef0c211ef5bfe8f5bf5bfa011ef20ddf301dfe8f9badfc72df0f8fb72df61fa6fb36df0f8fb76df394fa7cdf 15))) (by decide +kernel)
def ZeF : List Zi := Zl Ze 256 7 (unB 51 0x1020517610640210300a380cc20600814701900840136018340108182e030661030045c060c806d808140c19845b010281833146e02050306610dc160a060c8054409400c1a0084011401832010212660306810160ac6060d02008358c0c1a 15)
def Zms : List Nat := [3262,3707,16712257,2152,3259,1397,2468,2811,333,3965346,2633,454]
set_option maxHeartbeats 0 in
lemma Zmt : Zc Zf ZeF := capStepP Zms (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 130 (unW 0xf8f9906df5ce8f35ff8fa6f28cdf4111ef28fdfc011efc011ef00f8f0f8f28fdf028fdf0b72df00e395f5d61fa6f361f7c61f28fdf6bfb36df30c011ef760001ff5bf560001fff3f5a9df97fdfec1df095f0e3a6f361f06f61f28fdf395f046f46f346f3bf046f346f361f3bb6df361fa6fe211ef0061f061f97fdf028fdf00e46f361f97fdfc011ef61f0ef8f97fdf46f1ff0df46f61f97fdf100001ffb211efa011ef5bf2211eff8f97fdf1e3d1f33af0001ffb211efa011ef5bf2211efcbf6011efa011ef5bf2211efc011efa011ef5bf2211ef61fe4adf 28))) (by decide +kernel)
def ZeG : List Zi := Zl Ze 256 7 (unB 51 0x20d2a300904846040e0a7408c201c380ce8118e8103940b0230207282216046100e50062c08c206014717c11840c0281af82201020d037604402041c06ec08808345cc024668103940182273081807051c5e610300e5c06bcc201ca00c1055 15)
def Zmu : List Nat := [333,3124,7189154,2900112,3771,3319,8228144,3323,2208,324,2811,3624]
set_option maxHeartbeats 0 in
lemma Zmv : Zc Zf ZeG := capStepP Zmu (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 101 (unW 0xa011ef750001ff6211ef5bf28fcbf9badfd07df2906df214fdf08fdf4cf08fdf4cf4cf9badf4cf0024c4cfafadf73f4cf94f94f0e46df0602a011efbafbafa2fe9f0f9f61f60f9f61ff2f9f9f244009aadfd07dfbbfdf8211ef3cfdf00f9f96adf002400d07df266df266df3cfdf00228df00a011ef28f6211ef5bff211efcbf4cfbaf08fdf94f61fd20df9fadf694f61f94fd20df9fadf73fef0001ffe87df 20))) (by decide +kernel)
def ZeH : List Zi := Zl Ze 256 7 (unB 51 0x1081854051c046300e0b6e3808c206040b80c118c010817018230818542e0304446040e500608cd8081ca00c1100810814018230802102803046040e50660608c081ca1200c110081141d8182201021290030482604201a120904c0840e02412 15)
def Zmw : List Nat := [3707,1373,3254,7189154,1024,7695664,1951,2468,15704641,2404,2811,3323]
set_option maxHeartbeats 0 in
lemma Zmx : Zc Zf ZeH := capStepP Zmw (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 67 (unW 0x361f6f9f52ddfbfadfbb0f9f361f30301361f03f71f1e20cfdf06f271f71f147df71f33171f0e9f3f0fa6faf0001ff71f71f7b8b1b211ef6211ef5bfcbf4cf23f97ddf6b211ef0311ef4cf93fdf4cf23f961dfa2fb211ef0311ef93fdf4cf23f97ddf 13))) (by decide +kernel)
def ZeI : List Zi := Zl Ze 256 7 (unB 51 0x1941807051c0461030200a3808c600840147011 3)
def Zmy : List Nat := [3644,1821,2988,2367504,1115,7695664,15647427,2404,3323,2551,3070,2208]
set_option maxHeartbeats 0 in
lemma Zmz : Zc Zf ZeI := capStepP Zmy (by decide +kernel) Zs (Zk 123 138 0 (Zb Zh 7 (unW 0x9011ef09011ef309011ef 2))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxH : List Zi := (((((ZhM ++ ZhN) ++ (ZhO ++ ZhP)) ++ ((ZhQ ++ ZhR) ++ (ZhS ++ (ZhT ++ ZhU)))) ++ (((ZhV ++ Zef) ++ (Zeg ++ (Zeh ++ Zei))) ++ ((Zej ++ Zek) ++ (Zel ++ (Zem ++ Zen))))) ++ ((((Zeo ++ Zep) ++ (Zer ++ (Zes ++ Zet))) ++ ((Zeu ++ Zev) ++ (Zew ++ (Zex ++ Zey)))) ++ (((Zez ++ ZeA) ++ (ZeB ++ (ZeC ++ ZeD))) ++ ((ZeE ++ ZeF) ++ (ZeG ++ (ZeH ++ ZeI))))))
set_option maxRecDepth 16384 in
lemma Zp : Zc Zf ZxH := (Za (Za (Za (Za (Za ZqW ZqY) (Za Zra Zrc)) (Za (Za Zre Zrg) (Za Zri (Za Zrk Zrm)))) (Za (Za (Za Zro Zlv) (Za Zlx (Za Zlz ZlB))) (Za (Za ZlD ZlF) (Za ZlH (Za ZlJ ZlL))))) (Za (Za (Za (Za ZlN ZlP) (Za ZlR (Za ZlT ZlV))) (Za (Za ZlX ZlZ) (Za Zmb (Za Zmd Zmf)))) (Za (Za (Za Zmh Zmj) (Za Zml (Za Zmn Zmp))) (Za (Za Zmr Zmt) (Za Zmv (Za Zmx Zmz))))))
def ZhW : List Zi := Zl Ze 256 8 (unB 59 0x102051c04570a402040a0608ae148c408140c10bc29840102818317853020e0304062f0a40204200a06092a8042008140c1a558d81028182036920108020503067740210040a060d708042008140c19698401028182032d31b02050304065a402040a060842b480408140c10bd69 15)
def Zrp : List Nat := [3644,2811,2980,16712257,2404,3965346,3323,14052656,194,333,2633,3707]
set_option maxHeartbeats 0 in
lemma Zrq : Zc Zf ZhW := capStepP Zrp (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 296 (unW 0xe0fcc9010dfe0f9e0f0e6fdf82f9c21eff70dfd2fdf0e0cc252dfcc0e0e0fcc9010dfe0f9e0f0e6fdf82f9c21efe70dfd2fdf1e0cc152dfcc1e07bfcc9010df90e6fdf82fc5fd2fdf00420df0e011fdf11fdfcc0e0965f460001ff183df3620df3b0e0fc6fdfc2fdf010df118df183df1cc990dfcc052df0e0f38e21ef33bce0f3e0fe6fdf9c21ef0e83f1d2fdf83f359dfe0f3b3b303383f065f365f336d36d365f365f9be6fdf355f65f3b3b0e30e0f1e0f3d7f118df3bdb3db336d36d3db3db0e6fdf055f7e21ef3b3b1e0dbdb1e3db3dbe6fdf0e0c211ef055f003b3b0e01e21ef5d350edf0e32af3e6fdf10bdf36e21ef6c211ef355f5cdb003eafeaf364f64f339f39f331e21ef11e21efc2fdf10bdf28fdb1eaf64f39fc2f6e21ef1311fdfd2edf28fdbeaf64f39f5dcc50cdf9ccb2fcc38bdf937fe6fdf5e21ef6d2fdf5d028f055f0db00cceafcc066f66f0c2f7bfeaf911fdfcc50cdf9010df2af90e6fdf82f1e21efc5fd2fdf02af00420df00db007bf7bfcc039f39f04e21ef66f39f9 49))) (by decide +kernel)
def ZhX : List Zi := Zl Ze 256 8 (unB 59 0x102050304d40a402040a0608b014c6008140c1160291881028182108530802050306210a6041c06080c4214c20081c147174298401038281ae8522302070504200a63a040e1a084014c74081c381080298103871102100530802050306200a6041c06080c401480408140c134c29 15)
def Zrr : List Nat := [3644,8228144,3323,2900112,16712257,2468,2404,2551,333,3707,3319,64]
set_option maxHeartbeats 0 in
lemma Zrs : Zc Zf ZhX := capStepP Zrr (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 174 (unW 0xaa2a2283f70f9e21ef92f55f83f03b3b0e03b0e03b3b03b0aa9ab2f95c70f0055f3b3b0e03b0e03b3b03b0aab2f380df3b5cc52df5b95bb2f9670f28f055f005d0e05d5d9aa5c61c6df355f3b03ba080dfb2fd7f55f155f952df03b0ea3f6d12f0f1ff70df752df93f0ea6d12f0f1fe70df159df693f06ddf92f82f282f2283f83f2e03b0e02282fa4fa2aa4f83f6ae21ef149dfa4f60aa12fa4fcd3ba12fa4f118df12f352dfaa2a24082f83f70f70f09e21ef92f0083f021e0 24))) (by decide +kernel)
def ZhY : List Zi := Zl Ze 256 8 (unB 60 0x46c0814241018290082c1424101829000083424101829408148824101829408145c2410182982c140c24101829008340c24101829474081458101829408148858101829408380c5810182942008140c64182942008140c541829408380c1054182942008140ee4182942008140c189c29 15)
def Zrt : List Nat := [3319,16712257,8228144,3323,2900112,2152,3707,333,2208,2811,194,3709]
set_option maxHeartbeats 0 in
lemma Zru : Zc Zf ZhY := capStepP Zrt (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 145 (unW 0x7c4d0af13d7f13bd0f1e1f2f070001ff14f676fd60001ffab44fbc29ff2ff0f3b13b1a3f113d0e16cf414f11b9fc60001ff9e5f11caf42f4690e1bb45d0e1a3f4e16bc10e60001ffbcbc408d1f2f03afc90001ff3d1470001ff411f2fa1a76fe5f160001ff41a0001ff451fa1bb4bba5d11a00580dfacacdf6ae21ef3d762df0a3af5a0df42f662dfaacdbc13baac5fbc3b3ba480dfbc062df3baacd33b3aa3cd3b0 21))) (by decide +kernel)
def ZhZ : List Zi := Zl Ze 256 8 (unB 59 0x11d020d0304060a610041a06080c14c6c08340c1018298d81310182030531d020e0304060a610041c06080c14c6c08380c101829810691018203053020e220304060a6040a5406080c14c0815200c10182981071b8182030531d02050904060a63e040a12080c14c20081424101829 15)
def Zrv : List Nat := [3124,16712257,3323,8228144,2900112,2404,3707,3709,2468,2811,333,3766]
set_option maxHeartbeats 0 in
lemma Zrw : Zc Zf ZhZ := capStepP Zrv (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 99 (unW 0xa84f1ab70f70f1aa163acd13b31aa1470001ff1c37bfd7f13b0ea3d7f13b490dfa70f472df0ea480df13b630ea3d7f13b272dfa35f780df51f70fa4f10aa4f072df10390df141c1c0acd43ba70f183dff62df1d1f1af1a4f4d4d660001ff149f390001ff3b4d4d36f1cd13b3 14))) (by decide +kernel)
def Zia : List Zi := Zl Ze 256 8 (unB 64 0x47c08140c101829048c08140c101829008c08140c101829c42008140c10182904b408140c101829044c08140c101829075408140c101829c46c08140c10182905d008140c10182904e408140c10182904f408140c10182904d808140c10182905cc08140c10182904202c140c101829046c2c140c101829 15)
def Zrx : List Nat := [3707,3774,16712257,2404,2811,3965346,333,3323,2208,7695664,1032,3709]
set_option maxHeartbeats 0 in
lemma Zry : Zc Zf Zia := capStepP Zrx (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 87 (unW 0x661149f9b3b4d173f11c9b6d0fab45fc50001ff06caf1c70f0e03b001c001cd3d11011ef0180f1c1c3b016331c311c13d2edf11011ef180f3b016301ab3180f3b180f3b163cd13b3156f3d7f13b 10))) (by decide +kernel)
def Zib : List Zi := Zl Ze 256 8 (unB 59 0x102051703060a402040a66060c14c200814dc0c18298401028e01830520108020509060a402040a2e120c14c2008140c24182984010281a4830530802050316060a610040a38080c14c6c0814701018298401170182030531b022e0304060a610300a06080c14c6c60140c101829 15)
def Zrz : List Nat := [3766,2811,8228144,16712257,3323,2900097,333,2208,1804,2404,3707,3709]
set_option maxHeartbeats 0 in
lemma ZrA : Zc Zf Zib := capStepP Zrz (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 145 (unW 0x668d48d9bbc1e48d43b408d0aabba7a0001ff80fbc414fbb3b49bbb0aacdbccd66f183df3b3aacdcde70df682df663ab03f0e3cd3f0fcd14f3cd33b3b1e361af8d48da2fbc448d43b40e8d66cd9bcd3baacd3baaa90dfcacdf3b4d0ea3f1cd1600ea3f13d7f17c0ea1cd1600ea13d7f15ca0acccd3d1f2fdd3b3a0acc3d2edf1f2f972dfd7f 17))) (by decide +kernel)
def Zic : List Zi := Zl Ze 256 8 (unB 59 0x1d602050304960a40210040a380c148042008b80c182900840c0281830523108020503060a63a10040a060c148045008140c18298409810281830530818020503060a40210160a060c14c20082c140c18298a01058281830520108020d03060a40210044c060c148042008380c1829 15)
def ZrB : List Nat := [3707,3319,16712257,3965346,14301217,3323,333,2811,2980,462,2421,3709]
set_option maxHeartbeats 0 in
lemma ZrC : Zc Zf Zic := capStepP ZrB (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 182 (unW 0x9e21ef1e0f83f0c6df192f65f65f1e365f365f3f70df36ab330be21efbe21ef1e3be21ef3be21ef336192df3304c21ef2e34c21ef34c21ef3380df3b373f333b17f682df33b3b365f65f1e365f365f4d3550001ff035d5d1e30dd365fcacdf3b5c21ef5c21efcc80fcc0e35c21ef35c21ef33cc3bcc2e31c31a0001ff33b65f3365f280df3b73f492df1e3f0f303f333b3b4e363b3b33cc36cc3b0e3e5f334d360e33b3b1e365f1c65f365f3365f365f70f331c33b3b1e365f65f365f365f365fa90001ff33080df5d7df33b3b3b82df1e3 27))) (by decide +kernel)
def Zid : List Zi := Zl Ze 256 8 (unB 60 0x4081c38885810294201c380c5810294200814717c102942008140d7c102900408140dd810294081c380c113829420601c140d7829420081c140d7829450081c140c54294081c145c0c54294081c145c2454294201c380c10542982c1c14241054290081c342410542981c340c24105429 15)
def ZrD : List Nat := [3323,8228144,3774,2900112,16712257,2208,2144,3707,333,1951,3709,1545]
set_option maxHeartbeats 0 in
lemma ZrE : Zc Zf Zid := capStepP ZrD (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 130 (unW 0xae21efa4fa4f1a2df7b93faa90dfc6f73f3a2df93f0ea3f112f0dacdf0f70df1f92df93f0ea112f0dacdf0e70df14d93f3daa2ad0f24014f9e21ef92f03d0023d93d9e0a12fa92dfacdad20df380df5c992df93f0ead20df750001ff3b3bcd0093f1ca3b643b09f43ba480dfc6f792df03bb2f3b92f21fb2fb2f21f14fde21efce21ef02ddf9e5f19f19b2f1d1f45d21f0a3f1c05d5d2121fa4ff60001ff8b41c0001ffa5d 21))) (by decide +kernel)
def Zie : List Zi := Zl Ze 256 8 (unB 62 0x81c348824102920b07051709040a40081c345c24102910207055b09040a44081c152024102910207056409040a40040814ec24102900102053009040a4408145cc024102980b07050309040a60081c340c24102902302070516040a4474081c3458102911d02070e16040a44081c3488581029 15)
def ZrF : List Nat := [3323,3774,16712257,2900112,8228144,3771,454,333,3707,3071,2208,3189]
set_option maxHeartbeats 0 in
lemma ZrG : Zc Zf Zie := capStepP ZrF (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 150 (unW 0x8b48bab16bf48b8b1ae21efae21ef8bd40001ff8bae21ef5d0218b1ae21ef08d35f05fbc960001ff218d4dd7c164ab8d1448d45fcaf4450001ff8d0e45d4218d18d28d6bc6bc3b6bc3b7b6947bee21ef14f13b40e066948d914f13b40e005fbc44012fed6f1ff1f1bb112f8b43d51fa3df1fb9f83f83f11011ef49f06ddf92f2d0f2200dacdf580df03b49f02ab220249fa7b2a2a2df7b3d2ae21ef7b 20))) (by decide +kernel)
def Zif : List Zi := Zl Ze 256 8 (unB 63 0x13f02070509040a7e46040e0a120814808c081c14241029409810382848205201302070509040a403e160e0a12081480202c1c14241029f8105838284820528020b070509040a6804160e0a1208148004084014241029084010802848205201d02070d09040a403e040e1a1208148020081c34241029 15)
def ZrH : List Nat := [3323,3644,16712257,6656577,7695664,3707,333,1154,3319,2811,3771,2468]
set_option maxHeartbeats 0 in
lemma ZrI : Zc Zf Zif := capStepP ZrH (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 220 (unW 0x2dd956f13d29f13b2290f49f1c3b18e21ef121d0f22001c1c950001ff44f03b02003b9f3329f33b18e21ef131d0f321c1c750001ff44f3b33a3f392fd0f2e2ca0001ff1c1c650001ff44f213b90f2290f92f42fd0f334af590001ff3650001ff5c9df1313b33a3f31290f21c3bb9f1336cf13b3b9f13960001ff14d8e21ef0af33d0f31c1c144f3b030064ddaf0e33b148b18b121f8b4aa8b8b91c1c650001ffe5fa215d0a01421f90f190f121f90f449f4fe21ef490fba0001ff921f1c1c750001ffe5f4215d5d2490f90f15c5c33d31313d33b9f43dce21efb9f336f331315d5d33a3f3 29))) (by decide +kernel)
def ZeJ : List Zi := Zl Ze 256 8 (unB 60 0x40840380c10294200840380c102982c1c145c0c10290081c345c0c10290081c34a80c10294081c156c0c10294081c34cc0c10294081c38cc0c10294081c35200c10294081c39200c10294081c15900c10290040834ec0c10290040838ec0c10290040814c00c10290040815640c1029 15)
def ZmA : List Nat := [3707,1373,2900112,16712257,8228144,3771,3319,324,3323,2811,2468,3644]
set_option maxHeartbeats 0 in
lemma ZmB : Zc Zf ZeJ := capStepP ZmA (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 190 (unW 0xa8e21ef5ba3a3315d9df3b060e30aa5baf1f333bca2df8deda1f2f2fb5b3d8d451fa9e21efaa51f51fa448da141dd860001ff451f51f0e45d0afb0a8d205b3d22ba0001ffa9e21efa4a0e2a121750001ff24a23b0a2065b11a94359dfbb1ab9f5a0dfba2df1c6f1a5b1b0df3ba5baa2df3ba5b3b9a3d8b9e21efa5b28f8b55fafa0df949ae5f13b008b0aa8ba9e21ef5b55f7b8b75adf13b9a2df8b7b08b0aa9ad0f8d05b55f403b1e0aa9ad0f0c0001ff0f21ef5b55f403b1e0 24))) (by decide +kernel)
def ZeK : List Zi := Zl Ze 256 8 (unB 59 0x1020b100503040a40204580a060814c082cb0140c1029840c2a0281820530802540503040a43e040e1a06081488c081c340c10299b01038681820520102100d03040a61004201a06081488c081d400c1029008108130182053360207ba03040a446040e1c060814cd8081c380c1029 15)
def ZmC : List Nat := [3707,1373,6656577,3319,16712257,2900112,3771,3323,2811,64,3644,2988]
set_option maxHeartbeats 0 in
lemma ZmD : Zc Zf ZeK := capStepP ZmC (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 259 (unW 0x3a363be0fa0a5b1f21efa3ad0f3ae0f3e0f9c21efa044f3b1e03a33b0001ff3b9b21efa0a39b21efcd380df1f2f4b2dfe0fa3da05ba13e0f6cf3b13b3d009e21ef5b5ba5b5b21f90fa90fa21f90f4a14149f4fe21ef490f51fa21f6e5f4aa5d5d248c21ef90f90f4a9e21efa5b4a2a21f22a1210e251fa360001ffe5f2a3b00201aa5b5b143b3a3a5b3d33a5c3bb3a1e5f3b00303aa5b306f333b90fa9e21efa5b21f22a1210e26bfa622a3b0020e0fa8e21efa5be0fa3a3d3ae0f3e0f39c21efa15d9df3b0330e0faa5b5bae0f3be0fa9e21efa5be0fa2aae0f2e0f0e29c21efa490df5d9df2a3b060e20e0faa5b5bae0f3bea2df 31))) (by decide +kernel)
def ZeL : List Zi := Zl Ze 256 8 (unB 65 0x1020705331c040a4000810817018205204200840b80c102902b8040e0a060814d12302070503040a4f9181038281820528c20081c140c10290328040e0a060814801f0b070503040a4f81058382818205200040b5c140c1029021030200a060814811302100503040a408c010802818205204202c40140c1029 15)
def ZmE : List Nat := [3707,1373,3319,6656577,16712257,8228144,1024,3323,3771,2811,2468,2404]
set_option maxHeartbeats 0 in
lemma ZmF : Zc Zf ZeL := capStepP ZmE (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 141 (unW 0xa3f0bcbb1a2f21ef5ba3a387f3bc0bc5c0e0aa5ba0e32b2df025b5b6113d1c3b0276f262025b5b290f249f3baa05ba22dacdf05f90f3baa05ba113b92f5bd0f2287f37f1e2bced890dfbc2a3b90f2290f5b5ba290f123ba9e21ef5ba3ad0f387f3bc0bc3b1e0a03dacd33f2f6b2dfa39b0df1ca0a33bf2f5b2df3adb0001ff333b 17))) (by decide +kernel)
def ZeM : List Zi := Zl Ze 256 8 (unB 59 0x108020705030434402040e1a060868804081d400c10d10081038701821a20102070509043463e040e0a120868804081c145810d10081028182031a323020503040634402040e0a084068e50081c147010299b0103828e02052010210051c040a61004200a380814c081c16dc701029 15)
def ZmG : List Nat := [3323,16712257,3709,6656577,8228144,1024,3707,333,2404,2811,3254,2633]
set_option maxHeartbeats 0 in
lemma ZmH : Zc Zf ZeM := capStepP ZmG (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 201 (unW 0xa022dacdf693d93f3f21efa21f22a1e2a670f2a20f00293f093f3f21efa21f22a1e2a6270f2a20f00293f093f2518df1e265d9df70f220f09c9c2293f093f2d0f2200693f020f02093f093f249f20f93f49f92f2d0f2200dacdff2f359df020f49f82f220f20f282f82f93fabd0f6603f01cab1c70f0020f3e0ab03f1c5c0df02d0f21e0dafdf0fafdf20f82f082f82f02a3fa3f0a3f10e82f1ab0ea3f10e82f2a3f8e21efa3f3a3fd0f3382f82f3d82f82f014f082f5c0e00ea3f30e82f382f37c93fa3fa3fc6f0bc0e82fbb82f3b2df193f 27))) (by decide +kernel)
def ZeN : List Zi := Zl Ze 256 8 (unB 62 0x4081ce00c106910802073803041a4004081c380c106910802070e03041a4004081c1424106910802070509041a604c081c1424106901302070509041a44081c140c10546900108020503061a44204c08140c186900102050304061a444c08140c101869151020705030434447c081c140c10d1 15)
def ZmI : List Nat := [3707,1373,16712257,3254,14052656,8228144,324,3323,1544,2468,3771,3709]
set_option maxHeartbeats 0 in
lemma ZmJ : Zc Zf ZeN := capStepP ZmI (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 194 (unW 0x3fb24ddffb5b33fb45f3237f33fb6cf323b3213fbfbd1f12fd1f83fa2f13b12ffb24ddf5b5bccfb3fb337f312f6cf5d9df3b12f0e020fbfb36f5bfbf1f06f13b028e21ef5b56f0e3facdf6cf3b02026ab84f312f270001ff13bab7c2f3f12f06f33b28e21ef5b05f2322facdf470001ff3be50df23fb5b6d3b3fbfb6fbfbabfb1c9b1c12f612f03f70feacdf5c12f5b6d333b3b5c7c033ffbabfb1c7c12f7c33bfbfbabfb6f2f37f39b1c70f5c12f5b3b7c6d030fb7cab33f9b3021f05bb3f22ac0001ff20b3fb3f5b5bb3f212f249f20f 27))) (by decide +kernel)
def ZeO : List Zi := Zl Ze 256 8 (unB 64 0x4f408140c101909000408140c1018f904e408140c1018f904082c140c1018f90004081dbc0c10690420081dbc0c10690422b81c140c106904b4081c140c1069f04c081c140c106904202c1c140c106900040840140c1069044c0840140c10690004081c340c10690420081c340c10690004081c980c1069 15)
def ZmK : List Nat := [3707,3774,16712257,3323,1024,2178,2468,2811,3771,324,333,7695664]
set_option maxHeartbeats 0 in
lemma ZmL : Zc Zf ZeO := capStepP ZmK (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 165 (unW 0x7c19f33f45f35de3cdfabd0fabb3f1afb3fbc6d6db3fa2fd2fdf1c70fb3f6ab28fa20df55f06f0b3feaf64f64f73f39fc2fc2f3ddb3fabb3f33f38f28f64fc2f31f03fb3f33fe4f38f7c28f064fc2f24ddf76f223bc2bc6cfd2fdf0e035f51f3f1f683f30ed33d3dcd19f1c9df21f0f1f33b31f3231f31ff3ff1f370001ff1c9df13b8e21efabd0fabbc0afbc9bd2fdf3b07c04dab324ddf3d33bc36f32bc36cfc2fdf3d2fdf23b0203f0f3a2ff1f7d0001ffc2fdf13b24ddf33d3bc33bc1e1c9b5d9df5d9dfd2fdf1c3b021c0 26))) (by decide +kernel)
def ZeP : List Zi := Zl Ze 256 8 (unB 60 0x4081c380c1030454081c480c1030454081c142410304500408140c1830454082c140c183045408140c101830454081c140c10ac4582c1c140c10ac454081c140c1194454082c140c101959408140c10183159004081c140c123d4d8081c140c123d00408140c10190946c08140c101909 15)
def ZmM : List Nat := [3707,3774,8228144,2900112,3323,2468,333,324,6726209,3771,3709,3071]
set_option maxHeartbeats 0 in
lemma ZmN : Zc Zf ZeP := capStepP ZmM (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 170 (unW 0x901dfc6f023bb1df7bfb7c501dfc6f02fb3ab1df7b701df21f023660dfec1df96d0fabf2fd1f670001ff21f990035f10f0f60001ffd1f06d02f02f5c42f1c70f70fd1f1ddf50001ff94af02f38fa4f06f21f0a10001ffed27f5f0001ffab950001ff21f10f009f3bf40df7b13bab60e3bdf3b660df7bfbdd266f07b3d9c20f7b20f5c5c7cfb0fb20f9c9c20ff2f3d00600001ff02f27fa71df22bc24dfc21ef0e20f09c9c21e20f0212f20f20f9cfbfb7cfb603f6d7cf1c70f5c20f3b20f0d21ef0d21ef7c20ffc21ef20f20f00320f00efb9f0001ff12f7cfd7f13b0d21ef07bf 29))) (by decide +kernel)
def ZeQ : List Zi := Zl Ze 256 8 (unB 59 0x1020b070e030411402040e24060822c082c1c480c104500810382848208b020b07050904116040e0a06820822c081c140dc4104500008102818308a01020b05030611604160a06080c22c081c154810304581039481820608b02078203040c116100e0a06081822c081c340c103045 15)
def ZmO : List Nat := [3323,3709,2468,2900112,6726209,16687681,333,3771,2178,3707,3254,3006]
set_option maxHeartbeats 0 in
lemma ZmP : Zc Zf ZeQ := capStepP ZmO (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 127 (unW 0x10f03afc6f92f0e10f235fb0ff0f10fe60001ff10f23b5c10f73f56f26dbdb910fdb0db0061e0db3bdb1e010f2063bdd0db0f2fed06f9d40dfdb0ab004d0003fce01c8e01c04f21efe3cdfabd0f606ab10f6006f42f601c42f5c42f56f1c470001ff42f390001ff0e0ff01dfdb07bfc1df660dfab10f616f2060df7b6db0660df360df660dfc01dfdb0ed360dffc1df4d601df0234c1df7b 19))) (by decide +kernel)
def ZeR : List Zi := Zl Ze 256 8 (unB 59 0x1080b0705030425604160e0a06084a8041c140c10309584038281820612b02070503040c256160e0a0608184a804081c140dc44581058382a90208b020b0729030411604160f04060822c50081c140c104584058382818208a0102070d030411604160e1a060822804081c380c1045 15)
def ZmQ : List Nat := [3323,3644,2468,6726209,16687681,3965346,3771,1154,333,3707,3319,1821]
set_option maxHeartbeats 0 in
lemma ZmR : Zc Zf ZeR := capStepP ZmQ (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 136 (unW 0x910fdd610f10ff1fab995c998bedf98b21ef67edf0e21fabc6f21fc6f5f21ef21f192fd0fd0f99cc1910f370001ff9b21efc31df360df0d1df10ff1f370001ffe0f21f36f3127f7b10f6270001ff6bf3cb6dff6cdf92f2d0f22ccdb2e0f21f95f21ef0020860001ff22ed1c660df7b64d073f4d10f10f0610f060010ff2ff0f0ab21f92f21f10f10f9cc0e060010f03b1e010f06c6f92fdb10f518df10fcc1e0c11df0010f03b1e0 21))) (by decide +kernel)
def ZeS : List Zi := Zl Ze 256 8 (unB 62 0x4092c140c1019290020b072903042b44201c140c1030ad80b070503040c2b40081c340c1030ad002071203040c2b4408140c101830ad20b050304060c2b4004081c140c120d108070503040c654408140c101831950010807050304254004081c140c109510802070503042540042c1c140c1095 15)
def ZmS : List Nat := [3707,1373,8228144,3319,2900112,6656577,2763,2468,3323,3771,194,3104]
set_option maxHeartbeats 0 in
lemma ZmT : Zc Zf ZeS := capStepP ZmS (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 272 (unW 0x15cab9c9c092f5b4f8df3b3b15d3b187fbc66bc31f3f21ef19c9c12fbb3f6dfbab5c9460df13360dfedab5cf260001ffab3e3bdf92f5b1187f87f14deb0001ffe5f8bedf7f21ef8b21ef5d115d25d5df30001ff31f3f21ef11fb470df12b3f6dfb92f5b87f87f114deb0001ff18bedf7f21ef8b21ef5d1125d5d140001ff31f3f21ef11fb470df12b3f6dfb42f2c0001ff3bf40df401df127f6d1e0001ff42ff2f3b6c0001ff140001ff31f1e3bdf92f5b7bd0f7b87f7b6f10df7bbced6e74dfbca4f6f21ef7c20f3b0e20f09c9c7b0e20f7b20f20f0c5fd2bdff2cdf66f360df349dfbb0001ff1c9c20fb40001ff27f1c66ffb9fb67edf9921fed87f921fbc6995c9dfbc3d3b12f0e3d912ffacdffacdf93d3d0967edf5b921f10f87f921fbc973f995d9dfbc20f3b3d20f920f20f09c9c90e20f920f20f0fb95b10f4d63d9c20ffb67edfe3cdf921f10f87fb3f9b3f21fbcfb9431df995c9dfbc20ffb3d20f992fd0fd0f9920f 45))) (by decide +kernel)
def ZeT : List Zi := Zl Ze 256 8 (unB 59 0x1020705046b0c402040e0a06e418c081c140c11c8318e81038282100630207052204200c6100e0a06084018c08140c101880318102818203178620102050304064c604a60a06080c98804201c140c11298401038281822538402070503044a610960e0a06089480408140c101929 15)
def ZmU : List Nat := [3644,16687681,8228144,3323,2900112,2468,2633,454,333,3707,3319,1691]
set_option maxHeartbeats 0 in
lemma ZmV : Zc Zf ZeT := capStepP ZmU (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 162 (unW 0x292f2d0f26dedbc0001ff21c3b2bb26530001ff2292f2d0f227b06ddf82f6ddd03f7b1c2202293f093f67c7b34af7b0082fa4f83f1c0149dfa4f660001ff0c5f149df21f0960001ffa4fb90001ff0660001ffd7f183df2afb90001ff27f0031f15de3cdf1d0f1fb16dfb64d61c1cfb42f55f3b5d10d0001ffc2fc2ff20001ffeaf31f5d15cdd5dc2f1fb92f03d0f3cc21ef93f6005c9dff1f3b37f0bc21ef3d0f1f0fb013f1f60fb001603f1f73f011d0f1cc21ef6d6d41df01c1c055f3bbc21ef2e0 25))) (by decide +kernel)
def ZeU : List Zi := Zl Ze 256 8 (unB 59 0x10205370304060c6040b0a06080c188040814241018318105828482030630205030904060c6040a062c080c18c08140d04101831810281b882030630205030419060c6040a06082a0c18c08140c10d418318102818238030630205030406270c6040a06080c4218c08140c10191c31 15)
def ZmW : List Nat := [3124,8228144,16687681,2900112,3323,2980,3709,3707,2633,194,1373,3766]
set_option maxHeartbeats 0 in
lemma ZmX : Zc Zf ZeU := capStepP ZmW (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 83 (unW 0x61c1c183dfbb0bbaa0001ff7c170001ff011d0f1360001ff6d6d90001ff660001ff44fb90001ff73f5b3b10d0001ff56f0600001ff031f15cbe0001ff3b320001ff3af670001ff1c35f03af35f03af1f0001ff930001ff98c0001ffed130001fffb170001ff05f03b65b060a2f96c0001ff1390001ff020001fffbe60001ff10bdf390001ff003b6d7f3f21ef00e51df00 19))) (by decide +kernel)
def ZeV : List Zi := Zl Ze 256 8 (unB 59 0x11d02050304060c69a040a06080c18c2008140c1018318a01028182030631b02050304060c672040a06080c18c202c140c1018318d858281820306201020d0304060c604161a06080c1880408380c1018318105870182030620102120304060c604162406080c18c0814880c101831 15)
def ZmY : List Nat := [3707,3774,6726209,16687681,1373,2900112,332,3323,2980,3709,2186,3673]
set_option maxHeartbeats 0 in
lemma ZmZ : Zc Zf ZeV := capStepP ZmY (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 124 (unW 0x170f65b0170f1b0001ff86f01e4f1c0001ff5b90ed1ed0730001ff1150001ff02f02fd7f9002f138f9f0001ff0730001ffa2fed2c0001ff3b9730001ffe40001ff02fcf0001ff3b9600001ff1e16d6daf6e5f70faa0001ff5b13b09f127f76f0a01df015caf0001ff3bc00001ff1dc21ef0e16d64a0001ff6170ffc0001ff5b3be0f127f390001ff0901df015c4f0001ff3be00001ff0e16d68bf6170f09f5b13bdaf127ff0f35f84fdf0df5c2f0001ff3b850001ffe0fbceda4f141df0 24))) (by decide +kernel)
def ZeW : List Zi := Zl Ze 256 8 (unB 59 0x107050304bb0c6100e0a06082a18c081c142410543184038281821a8620102050304d80c40002100a060c188042008140c1831008a0102818306201080b0503060c61004160a060c18c50082c140c1831008114818203063020b290304060c402100a06080c188046c140c101831 15)
def Zna : List Nat := [3707,3774,6726209,1373,16687681,2900097,2468,3323,1154,2438,3709,2404]
set_option maxHeartbeats 0 in
lemma Znb : Zc Zf ZeW := capStepP Zna (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 240 (unW 0x2bc283f9192f5bd0fccf1f183fd28df3b8b21ef21f221f21f2165bdb21f0f1f5bdb0640001ffdb21f022d0f22cc83f83fed92f5b83f1db3be0f22002037c34d3ed56f33dd6ede90001fff5f33a50001fff5f30b0001ff05fc24df3b9b21ef17f21fd1f6d00001ffd90001fff5f38c0001ffc50001ff5e0001ffcdcf0df302f4d7cf5f645f3560001ff1a0001ffe90001ff02f5b5bdafdb3be0f6d1fd00001ff3f3f0302fed02fdd7cd0f45f760001ffcc9f0001ff5bc28df3b9c21ef0200001ffd40df30a1dfff0df7cf0ff5f7ce4f3460001ff1a0001ff260001ffcb0001ff5cf3b3b56f6f0fe00001fff91dfef0dfabad0001ff5b3b720001ff02f590001ff3bd40df15c17f27f0e1640001ffcc66bf627fae0001ff5b16ff40df8c21ef100910001ff0650001ff115c7d0001ff5a0001ff530001ff1e4fd0fedabcc3f3fed3ed160001ffd24df3b9b21ef21f99de0001ffed00e10001ff3d16d0fa2fd60001ffcc02f02feddb3b8f21ef3d99de0001ff00b01df0 47))) (by decide +kernel)
def ZeX : List Zi := Zl Ze 256 8 (unB 59 0x11f02070509040c610040e0a120818c50081c142410318405838284820630207051709040c6100e0a06120818c201c140d24103100838281bc020630207052216040c6100e0a062c0818c201c140d04103100810281d88206302070503b0040c6100e0a06083218c081c140c113831 15)
def Znc : List Nat := [3644,3323,8228144,16687681,2900112,2468,3771,3319,333,2633,324,3707]
set_option maxHeartbeats 0 in
lemma Znd : Zc Zf ZeX := capStepP Znc (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 92 (unW 0x10e209f13f1fb50001ff92309f1603f1ff1f550001ff3b9dd7a0001ff2c0001ff2f30001ffed6f1ff1f21fcb0001fff1fc6f2206ddf82f192fd0f7bbb7bed3b3d221c6fa4fa4f540001ff6f1fc6f750001fff1fc6f22d0f227b82f92f6711ef06ddfdc0001ff7b530001ff1e20018f0001ff2ed6d1740001fffb461df21f03bf1f20 17))) (by decide +kernel)
def ZeY : List Zi := Zl Ze 256 8 (unB 59 0x10802070e03040c628040e1c060818c202c1c380c10310084038901820630802071203040c628040e24060818c202c1c480c10318103828b81820630207053303040c6040e0acc0608188040814ec0c1031840382c281820620102072909040c4023e0e0a120818804201c14241031 15)
def Zne : List Nat := [3323,16687681,3771,8228144,2900112,3709,2468,3707,2633,333,3254,1951]
set_option maxHeartbeats 0 in
lemma Znf : Zc Zf ZeY := capStepP Zne (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 146 (unW 0xfb09ff1fb50001ff10ffb309f1603a50001ff3b10f1fbfb92f7a0001ff3fb33fb3a0001ff33a0001ff3f1f1011ef3b17fc6f29f10f3060df621dffbfcf7a0001fff1fa50001ff5d10ffb31f37a0001fffb65d10f950001ff3b10fed6bfbc1ac0001ff2f00001ff36bfbc950001ff936bfbc160001ff097bd0f7b249df7bed0e1c11c3b97b0060a0001ffdaff20001ff21f192f5c120e126c0001ff0e1cc30001ff1100192f2d0f0e25c0001ff0e1cc30001ff23b221f2221f1692f42f3d0f36bfe90001ff3830001ff3b21f993dea1df0 27))) (by decide +kernel)
def ZeZ : List Zi := Zl Ze 256 8 (unB 59 0x10802100503040c61016200a060818c082c40140c103100811602818206314022c0503040c60416580a060818804201c340c10318401038681820631402070d03040c610160e1a060818804201c980c1031840103930182063080b072603040c628040ece060818804201c380c1031 15)
def Zng : List Nat := [3707,1373,3319,6726209,16687681,2900112,3771,2468,2178,3323,3644,1821]
set_option maxHeartbeats 0 in
lemma Znh : Zc Zf ZeZ := capStepP Zng (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 134 (unW 0x5bab7cf1f02fdb9602f3b9070001ff1c3b37c5be3cdf84fd0f45fd50001ff1ced0e1c144f1cdb3be0f30390001ff1c0edf0f38fd28df0070001ff1c1c3b192fdaf1e3aa0001ff37a0001ff31011ef3b700001ff21f993d060df0daf5b13f1f850001ff5d93daf165d0363b9192fed50edf0e3c50001ff3edd24df3b9b21efc6fed10f3d060df05a0001ff5b3f1f6db10f3b50001ff3b10f309fb50001ffd28df10f192f09fdc21ef0e35a0001ff33b0001ffdb3be0fc6f931df10f0060df0 24))) (by decide +kernel)
def Zfa : List Zi := Zl Ze 256 8 (unB 59 0x1080b072903040c402040e48060818800081c900c1031010583920182062011f070503040c63a100e0a060818d34201c140c10310096838281820630813070503040c4026c0e0a060818c7c081c140c10319681038281820633602070503040c40210200a0608188040840140c1031 15)
def Zni : List Nat := [3707,1373,6656577,3319,6726209,16687681,1024,3323,3771,2468,2438,324]
set_option maxHeartbeats 0 in
lemma Znj : Zc Zf Zfa := capStepP Zni (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 247 (unW 0xf3fd90001ff35d0001ff05fd00001ff0e121192f5b1187f87f11360001ff1237fbc123d0001ffe20001ff6dbc5d3b21013b092f15bb0f0e1470df1237f7b210e262d0001ffb0f1130001ff470df6d5c1df27b28b21ef110470df25d1e20011df92f5b120e1237f225c2d0001ff2dc0001ff6d1470df3b430001ff1e0f92f5b50edf2d0f287f39ddf237f0e2bce0fed650001ffbc2db3be0f221f2221f37f25b37f337fab6df6fa4df21f37f3aa0001fffa4df21f192f5b3d0f387f337fbc3840001ffbcdb3be0f21f3b23d2031ffb317fba0001ff3b93b192f5b2d0f287f237fbc3f20001ffbcfa4df3b9f21ef2facdf205b5b1212db5b5b13db3b5b5b12db34afd0fed87fd50001ff37fbc02f02fed5c9dfbcd24df3b9b21ef21f993d35f0302f5b84fd0f45f87fd50001ff37fbced1bcdb3be0f30cc1df0 40))) (by decide +kernel)
def Zfb : List Zi := Zl Ze 256 8 (unB 59 0x10207050304da6b8040e0a060864804081c340c10c900810387018219202070d2a030432402040e0a120864c081c145c2410c900810281820319302052a030406326040e0a060865b2c082cb0140c12c900810382a9020620108072903040c610040e52060818c50081ca40c1031 15)
def Znk : List Nat := [3707,1373,16712257,3254,2900112,7695664,3771,324,3323,2941,3709,2468]
set_option maxHeartbeats 0 in
lemma Znl : Zc Zf Zfb := capStepP Znk (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 247 (unW 0xfb4f9df5bfb2fb286fcc21ef086f3b0bc0025b5b6212f23b8da9e21efa5b22a4d22bf21efbf21ef251fa62bf21efa3b0bcbf21ef012fa4f9df92f5ba2aa2bf21efbf21ef212f0af5d9dfbf21efa3b12f0bc2bcbf21ef05b226a9e21efa2a0e2af0f220af251fa23b02024f9df5bd1f0e221fbf21efbf21ef00afbf21ef4d21ef3b0bcbf21ef066bc620aa6aaba5cbf21ef0cf21ef9b1c70fbf21ef05bbf21efa3bbcbf21ef6d0af21ef06bcdd9b0a5ba12f3babc083f31fb3ffbc1fccc1f0fbccabb3ffbcc09fbb3f92f5bfb7bfbd0f7b27ba4f4d0001ff0ea4fe20001ffef3df7b7b907b20f7ba4f01fbb3f92f4d5c84f360df605f360dffb35ff1fdaf060dfdb0001fff1ff1f460dfe6bdf84f131dfd2bdff1f0fbfb4d5b84fc90001ff3f1f6e0001ffb31dffb060df4d45fa90001ff30a1df0 39))) (by decide +kernel)
def Zfc : List Zi := Zl Ze 256 8 (unB 59 0x102070d03041e756040e1c06083ceac081c14241079d500810298048249b02051730090493604160a760609108040834ec0c12210081071d818244201020503040680402040a06080d2480408140c101a4500810281820334201020509040668402040e0a060968804081c140c136d 15)
def Znm : List Nat := [3189,3707,13701121,15647425,1544,1852,14634729,3774,2633,2811,2468,3771]
set_option maxHeartbeats 0 in
lemma Znn : Zc Zf Zfc := capStepP Znm (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 306 (unW 0xfb7bf3dc5f33f3b6d1fb7bf083ffb7bf5bfb33f3b6dfb7bf083f27bf5b270001ff33f3b6d4d21ef7bf17f83f9d0fab1e044f00eaf64f0c2fbc040c2f031f8bfb4031effb05d3d8bfb4031effb08bfb2031ef0fbe5f0fb0fbeaf0c2f8b4031ef03031ef86f2031ef0075adf00eaf0c2f3dbbd0f5c86f0031ef1031ef6dcd7c3d44f70fb4f5b397df397df05bfbffbf55f5b66f5b86f3b86fbc21ef9c20fc2fc2f05b7bfeaf397dfbbd0f5c86f0031ef6d7c44f70f397df0798df798df55f01eaf64fc2fc2f04aabbad0f5cabbef21efff21ef6d6dd28df4d44f70fef21ef05b5bfbffbf55f5b5bef21efa3b0d21efef21ef20f0e05b0bbd0f42f2af4ef21efff21ef6d7c44f70fef21ef0055f055fef21ef0ef21ef0eaf64fef21efc2fc2f04bbd0f42fef21efff21ef6d7c44f4ef21efbbbb55f455fef21ef4ef21ef0eaf64f0ef21efc2fc2f44c6fb4f5b5bdb7bf5b5bcc2d0f2fbf5bfb237f66f5bed5bfd1df44fd28df3bdf21ef25bb4f0b4fbc9cbc20f0fb5b5bdb5b5bccfb2fbd0f2fbffb25b7e21ef9b44f4d21ef3b5b0bc0d21efbc20f0 51))) (by decide +kernel)
def Zfd : List Zi := Zl Ze 256 8 (unB 59 0x11f02070509041e610040e0a12083ccb4081c142410790105838284820f20002070d09041e6040e0a2e12083c8081c340c24107901038684820c8f20108020503061e604160a06080c3c80408340c1018790081070182030f20102050904061e4040e1a06083d78804081c140c1371 15)
def Zno : List Nat := [3709,3323,16712257,2900112,2468,14301217,2811,333,3707,3254,2698,1332]
set_option maxHeartbeats 0 in
lemma Znp : Zc Zf Zfd := capStepP Zno (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 256 (unW 0x25c149f83f21f2ab0f0f1c28dff1f03fe2f3b93f2273f133f83f0e1c3b93f92f4f9dfd0f1e12083f83ff3fc28df7031ef7e21ef83f06f44f2e21ef3b23b4d21ef0e103d2e1062101183fe4f083f01af05031ef102e21efa2f05d019f010010210dd7e21ef0bc2e21ef670001ff2e21efbb93f3d11020e014dfb083f83f05031ef70f70f0034ddf2e21ef05d2e03d1183f1c83f1c1c05031ef1c2e21ef1cab0e010203b01001c6644f9b3d6ab70f3d03d6031ef9b3b3b0031f103ff0f9b3b13d103f1001c63d21ef70f0103b001107e21ef1c7c170f0518df4d21ef3b0e0673f10d0f17e21ef1c644fee1df04d21ef3b003d1183f83f05031ef70f5d0031f921f1fb0e0e2f3de2f3de2fe2f3d7e21ef83f83f083f05d9df359df3b3b0e083f0 36))) (by decide +kernel)
def Zfe : List Zi := Zl Ze 256 8 (unB 59 0x102050304060fdd628040e0a06088cc202c1c140c11190081038681822320102070e030446402040e2406088c804081c142411198105828182032331f02070503041e610160e0a06083cc20081c340c10799681038681820f32d02079703041e610040e1c06083ccb4081c380c1079 15)
def Znq : List Nat := [3707,1373,15962689,3319,16712257,2698,1024,2468,3323,6726209,3644,454]
set_option maxHeartbeats 0 in
lemma Znr : Zc Zf Zfe := capStepP Znq (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 177 (unW 0x31fb3f33f12fb3f12f55fc2f55f09bc1f0024dd28df03f93fabab3bf2f93f21ffb92f5b21f0e237f00e5f5d3b0e020f20f93f08031efc6fdb92f5bdb2237f0e05d9dfd28df3bdf21ef0020f93f08031efc6ffb92f5b2237f27cc5fa031ef5d3b22b2f20f93f10f8031ef21fdb92f5bdb2d0f221fdb002cd28df3bdf21ef0020f20f93f08031ef5c5cf0f3bd40dfdb0db25b5b6112fdb149f21f6d31f12fdd73fe2f3b93f13d05b112f4d73fe2f3b93f13d5b5b112f4d3b93fdbdb5b5b12fdb3b93fdbdb05bdb0f1dfe2f3b93fdbdb5b5bdb3b93f 27))) (by decide +kernel)
def Zff : List Zi := Zl Ze 256 8 (unB 59 0x102050904210f604160a06088e1e8042008140cbc3d81058281821787a01020d03042f0f402041c06085e1ec2008140c183e61810701820307cc201080205030643610040a060c1e86c2008140c183da5858281820307b4b020d0304060f696041c06080c1ed2c08142410183da5 15)
def Zns : List Nat := [3709,2980,2633,2811,194,14634729,15705665,3766,1852,14052656,3707,2186]
set_option maxHeartbeats 0 in
lemma Znt : Zc Zf Zff := capStepP Zns (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 167 (unW 0xcc9cc5ccc21f6d4d44fbb5d2e0fbf081ddfc2f8d21ef31fcc5c5c7c01d6df6d65c44f0e501c082f2af00620df0e081ddf56d21effbf39f039f31fcc820dfab6df065cc027f01d6df5dcc820df4082f6d250001ffe5f01c2af006820df0e039f01d6df7d21ef8d21ef39fcc820df40cc06d5cc501c2af0cc0cc1b0001ff820df00cc518df39f01d6df7d21ef8d21ef39f00a40df6d0cc0c2fc6f6d9b0e6069be2f660740df619f77f5364f39f39fe4fd50001ff00b30df0e0e2f31f0ab6df02f0e2f10730df0e2f0530df0e2f322df430df 27))) (by decide +kernel)
def Zfg : List Zi := Zl Ze 256 8 (unB 59 0x1020b050904060f402041a12080c1e80408382410183d81028b84820307b020e030904060f6041c062c080c1e8042008140c9c3d81058281821387a01020d0304270f402041c06084e1e804081424109c3d00840102819087b020b050304210f402041a0608421e80408380c10843d 15)
def Znu : List Nat := [3709,3707,2980,15705665,3766,1024,1852,14634729,14301217,2178,2811,3673]
set_option maxHeartbeats 0 in
lemma Znv : Zc Zf Zfg := capStepP Znu (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 229 (unW 0x31fb3f11c42f56f270001ff010c2fb3f3d11c1c017fe5fbb370001ff1091411019c2fc2f1b3f111c6176f1820001ff14119b0001ffc2fc2f1bc00c2f0c2fc68dfa4f35f4039f0c2fab6df86f3afa4f05f00c2f1c6644f6cd65cf70fcdcd0cd1e0b30df860001ff0cdfbf66f031f103f5cd1f001d6df13d103f1001cabe5f70f011e066f1d6df7d21ef00110d28df1cab170f010e0518df66f1d6df7d21ef00642f10d0f1d28df1c4d44fbb2e0fbf01d6df7d21ef001ccd6644f6cd66056f70feacdfcd1e081ddfa60001ff6d21efcd0fbf66f31f130dfb3f5cab0081ddf3d3d130df937f1ccddd3de5f70f0130df1e066f81ddfc2f8d21efc6f130df73f37f01c6312df0130df70f0320df1e066f81ddfc2f8d21ef 35))) (by decide +kernel)
def Zfh : List Zi := Zl Ze 256 8 (unB 59 0x11b0b050304060f610041a06080c1ec6c08340c10183d81058681820307b1b02620304060f610041c06080c1ec6c08380c10183d81058701820307b020b120304060f402040aaa080c1e80408162410183d008102c3020307b1f02050904060f610040a12080c1ec6c08142410183d 15)
def Znw : List Nat := [3707,3766,2633,2980,15705665,2811,332,1852,3709,1292,14634729,15705680]
set_option maxHeartbeats 0 in
lemma Znx : Zc Zf Zfh := capStepP Znw (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 111 (unW 0xcc02ffb0fb0fb1fbcdfb3dfb240dffb1730dffb0fb31f15c4dfb0fb0fb630df0fb00140dffb530df031f15c7cfbcc0fb031f5c4a0001fffbd10001fffb3c0001ff1186f06d61c41914164f40e1d6f06d9b1c42e064f39f0112af06d61c42e064f39f0149f130001ff021f49d0001ff61cd3d040df122df1430df0 16))) (by decide +kernel)
def Zfi : List Zi := Zl Ze 256 8 (unB 59 0x108020e03060f402040a2e060c1e8040814cc0c183d00840102848307a0102051709060f610040a06120c1ec2008140d24183d840102818b0307b1f02050304060f626040a06080c1ece408140c10183d9e810281820307b0299050304060f604a60a06080c1ec202c140c10183d 15)
def Zny : List Nat := [3709,2811,2633,2980,15705680,194,14634729,1397,3766,3707,14052656,2186]
set_option maxHeartbeats 0 in
lemma Znz : Zc Zf Zfi := capStepP Zny (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 170 (unW 0x6d45f34fab1ca2f34fa2f617f034f53140df450001ff140df020f34f39fccbb66ddb9b44fbc97f4401c41c0e040e020f64f039f39f0ccbbdd6d044fbc41c2e020f64f039f6d0e644f60af56fe4f17f540df53040df400001ff040df20f64fad0001ffccbb1af6ddb610001ff44fbc40bbbb0e408d20f64f42f0001ff40c68df1c9b50040df39f01ca4f86f0740df39fabcacdf86f0740df53edf01149f9b1c021f420f39fcc1633f9b00cc19bcccc1960001ff33f9b0cc0cc19b9bcc0eaf31f5dcc1832df9bcc0eafcc340df 26))) (by decide +kernel)
def Zfj : List Zi := Zl Ze 256 8 (unB 64 0x408142410191100042008140c190104082c140c101901000408340c101901000408380c1019010004081424101901f0042008140c183dc4042008140c183d00045008140c183d04204c08140c183d0004202c140c183d0420082c140c183d0450082c140c183d00042008340c183d00042008980c183d 15)
def ZnA : List Nat := [3707,3766,15647425,14052656,2980,2178,14634729,2152,3709,2811,1397,2633]
set_option maxHeartbeats 0 in
lemma ZnB : Zc Zf Zfj := capStepP ZnA (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 253 (unW 0xcc9cc5ccc21f1c1cdbdd44fbbd031ef5bd7fc031ef05bfbf5bad21ef5b5d3b5d09c20fc2fc2f07bfeafb031ef1c6644f662b0001ff70f05b5bfbf5b06e40001ff03b0d21ef20f031fcc103f5cd1f5b5bcc3b11cc103f1001cabe5f70f05b5bbd21ef5b03b0d21ef20f10e0cc11cc01cabcc170f00e5bcc518df5b0cc3bcc020f10e0cccc642f1011c1cdb17f44fbb05b5bfbf5b03b0d21ef10e01c1cfcf34f5d670001ff0eafe2f1c1c84f34f670001ff00e2f1ccc0cc7c44f9be4f84f70fa2fe60001ff77f53c2fc2fe40dfeaf64f33f02f1c34f8bf0250001ff01ce3cdf644f4da2ff3f70f05fabf5ff0f3340df702df340dfad0001ff64ffcfc90001ff34f560001ff0340dfeaf031f02fcc8bfcc200001ffc2fcc8d0001ff1c5d36fe5f34f34ff3f70fa2ff3f34ff0f3240df150001ff240dfeaf34f1c36f34f530dff3f70f34fa2f05f77f53dd9b002dfeaf64f 42))) (by decide +kernel)
def Zfk : List Zi := Zl Ze 256 8 (unB 59 0x1180207051c045d630040e0a0608ba800081c34a8108200810394018210201080b0503062080210041a060c410c4042008140cbe009c8102818217c01080b0503062f80210041a060c5f4082c140c1019b5008401028183223020b0503040644402041a06080c8880408380c101911 15)
def ZnC : List Nat := [3709,73,2988,2633,15647427,1674,64,2811,15705688,3707,3965346,3254]
set_option maxHeartbeats 0 in
lemma ZnD : Zc Zf Zfk := capStepP ZnC (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 222 (unW 0xee7dfee9df0db82ff28df6d020001ff6d2f28df05e0001fff2ffafdfdbce9df0dbd6f6ddd6d7b0f2ffafdf127bfcc3d225db4f83bdf16f83f83f022066f0dafdf2fafdf2af016fb4fb4f4f8df7bfccb4f16f216fabcc66f82f26d6dd27df83f83f5c6da4f6f21ef620001fffa7df1fa7df2ea2df266f166f221a51dfc1f66f2afcdeafdf66fc1fa4f66f2afcdeafdf66f42fa10001ff2131efa4f38bdfcd520dfd00001fff031ef183dfa4f2afa20df651df69c183df2afcdf5fc02df9ca4f183df2afcd6c0001ff31f5c5c4dd7ff031efd40dfb4f6dcdcddb6644f6cd660ab70feacdfcd2131ef1c6df1131ef0cdfbf66f5d619f009c0131ef31f130df5cabd7ff031ef3d3d5d3d130df9cc6dcddd3de5f70fd031efd7fc031ef0bd21ef66f5d09c0b031efc6fc6fdbdb130df73fcc06d6742df0130df70fd031efd7fc031ef0e031ef66f5d09c0b031ef 42))) (by decide +kernel)
def Zfl : List Zi := Zl Ze 256 8 (unB 56 0xc4042008140c8604e408140c1086046c08340c1086045008140c188604202c140c1886042008340c1886042008980c1886000420380c1886042008380c1886042008142418860408382410188604e408140c111e045008140c191e04202c140c191e0408480c10191e 15)
def ZnE : List Nat := [2208,3766,2633,3707,15647427,333,72,3709,3673,1227,15705688,7189154]
set_option maxHeartbeats 0 in
lemma ZnF : Zc Zf Zfl := capStepP ZnE (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 83 (unW 0x3fc10001ff2131ef5bd20df5e0dff031ef5bccc2edfc031efc40001ffc42dfcdccf51dfc40001ff5b0001fff20dfc2edffcf3cdc40001ff5b0001fff20dfc40001ff942df0080dfc40001ff0e60001ff06dfbdbf20df86f7c0001ff70f0d20dfdbf20df12f0620df12f12f0c40001ff5b0001ff65f9cc40001ffc60001ff9c0001ffe0f9cc40001ff6cfa52df4e0dff031ef31f5bccc2edf140001fff42df31fcdcce51df140001ff670001ffac0001ffc2edf140001ff3af31f852df 24))) (by decide +kernel)
def Zfm : List Zi := Zl Ze 256 8 (unB 52 0x4202c140c541a42008340c541a00420380c541a45008140cd41a4202c140cd41a408480c10d41a4e408140c109e45008140c189e4202c140c189e42008340c189e42008980c189e42008380c189e420081424189e82c142410189e008342410189e 15)
def ZnG : List Nat := [2728,3319,3707,15705681,1373,2633,72,2811,203,3709,16179777,2186]
set_option maxHeartbeats 0 in
lemma ZnH : Zc Zf Zfm := capStepP ZnG (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 136 (unW 0xa361dfc1fe30dffcf5cdbcc2edfac1fcde30df5dbca480dfc1f06ddbe30df570f0d28df05c2bdf0b4f0aef1dfc1f31fcdccbcb4fa261dfe10001ffc1f3e0001ffbcc2edfb4fad10001ffc1f31ff52dfbcb4fa6e0df3131ef10bdf11fdf33fccaecf242df33fc28df10bdfcca061dfecf360001ff33f0c0001ff10bdfcdaecf360001ff33f0c0001ff10bdfcdaecf3a0001ff33fdb10bdfcdaecf3a0001ff33fdb10bdf065fecff50001ff33f63c0001ff10bdfcde0fecfecfcc15c0001ffc28df11fdffcf5ecf0ecf03d1cc14fd52dfcce5f16fbbcc1bb5dcc1bb 28))) (by decide +kernel)
def Zfn : List Zi := Zl Ze 256 8 (unB 52 0x408140ce8101948c081458101a474083458101a408348858101a40814a858101a40838dc58101a534081504101a408480d04101a4202c140c641a42008340c641a42008380c641a420081424641a408145c24641a82c142410641a008342410641a 15)
def ZnI : List Nat := [3319,2728,1503,194,15705681,3707,1024,2633,2941,3323,16179777,8228144]
set_option maxHeartbeats 0 in
lemma ZnJ : Zc Zf Zfn := capStepP ZnI (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 155 (unW 0xaabba42f4ab6dfa60001ff37f14fbcbcfc21effc21efbb6dcaf44fbc762df1c6d6d0bb5b55fbb5b0bb0640001fffb0dfc1f31f49f5cacdf5bac1f49fab6dfcacdf5b28f5bae21efc1fc5f28f5bbf21efc1f860001ffdb33f45bfd21efc1f31fdbab6df6183df4131efc1f31fab6dfcacdfac1f31fab6dfbc270001ffa82df28fa461dff00001ffc1f33ffb12f2f0001ffcdbcaf00001ffc1f33ffb12f2f0001ffcdbc5b28f6c1f33fdbfbfbdb12f0bc5bc00001ffc1f33f64f0001ff12fcdbc5bd00001ffc1f4f0001ff33fbc0a00001ffc1f17f0001ffc28dffcf5a00001ff0c1f0121f14f16f6116f06f5d116fa62df5b28f155f0 31))) (by decide +kernel)
def Zfo : List Zi := Zl Ze 256 8 (unB 51 0x13d020509040687a040a12080d47c2c1424101a84058284820351b0b05090406a3a041a12080d47c083424101a84010684820351b020d090406a041a4412080d408345c24101a8102950482035020e37090406a041cd412080d4081584241019 15)
def ZnK : List Nat := [3766,2811,2633,454,15705681,3707,463,1024,3709,2980,14634729,16180033]
set_option maxHeartbeats 0 in
lemma ZnL : Zc Zf Zfo := capStepP ZnK (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 119 (unW 0xe10001ff1f0dfd62df133f510bdfb4fe0f0f0df630001ffdbdbb62dfd0f505db51c5b4fdb7bf5bb4fe80df761df31f49f582dfd7fd80df661df362dfcdc80dfebf3d7fd7f630ddf1ab6df1c5ba80df5d149f382df7bf980df35f1262dfcd880dfd62df137bfd7f780dfa62dfbc680dfe4fbc162df4e0f6d1dfa62dfbc33f4b4fb4fe0ffd21efdbbc1ce0f0e1dfdbbc4db4dbdb9d0fe60001ffdb0db53edff2f82f6ddb960001ff1cc2f0c2f692df40db0db2e0 23))) (by decide +kernel)
def Zfp : List Zi := Zl Ze 256 8 (unB 59 0x20d2a030406802041c5406080d0040835200c101a008102de818203401020e6a030406804160ac606080d00008358c0c101a00810731818203401020e9a030406802041d0e06080d4600814700c10190091810284820340113020509040680026040a12080d004e4081424101a 15)
def ZnM : List Nat := [3766,3707,1024,2633,332,1373,15705681,2811,3709,3323,16179777,1852]
set_option maxHeartbeats 0 in
lemma ZnN : Zc Zf Zfp := capStepP ZnM (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 166 (unW 0xa7d1dfc1f03dc9f5d003f0fba62df51fc9f51ffb70f05bc9ffb0e0f1afc1fc9fbc133f4ac1f31f5dbc82fcd45ba42fc1fbc82fcd4e0f1e1dfc1fbc144e0fac1fc9ffcf06c28dfabbc1f03dc9f5d0bb0fbbb882dfe5fbbfb70f05bc9ffb0e0f42fc1fc9fbc133f4a42fc1fbc82f4197dfa8e1dfc1f86fbc82f645b5bfb86fafc21ef43b86fe0ffc21effc21efab6df97f6d5b0001ff6da4f0152df250001fffa0001ffc1f15940001ff8c0dfc1fe62df182f33f5e0f7c0dfc1f630001ffc62dfd0f5083bdf83bdfc3cdf551c583bdf5b83bdf920001ffce0001ffc1f5182f511fdf82f 29))) (by decide +kernel)
def Zfq : List Zi := Zl Ze 256 8 (unB 52 0x4e40abc0c101a4f409f40c101a00408a00c101948c08380c101a44c08380c101a4e408380c101a4f408380c101a4202c380c101a46c2c380c101a45008480c101a4e408480c101a4202c480c101a46c2c480c101a82c14a80c101a40834a80c101a 15)
def ZnO : List Nat := [3707,1024,3319,2811,64,15647427,1373,2633,2212,14634729,7189154,2438]
set_option maxHeartbeats 0 in
lemma ZnP : Zc Zf Zfq := capStepP ZnO (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 119 (unW 0x6f5af328f3f0df5af06f33f310bdfb4f28f16f3e116f116f105f950001ff11bc16d6dd27df114af390001ff070001ff16d6dbc170fd90001ff160001ff0e15cf5ba60001ff11f90001ff052df350001ff19f5af115b4f060001ff5af1533f5b4fb4f06f5af1528f600001ff5af1533f510bdfb4f60bc5131efb61df35afbc28f8e0df5af328fa61dff52dfbc28f5131ef961df328f5afe0fc9ffcf0dbedc28dfb4f390df5af9d1dfbca62df133f4b4f28fb4f 23))) (by decide +kernel)
def Zfr : List Zi := Zl Ze 256 8 (unB 51 0x11f020d030406a46041a06080d4b408340c101a898106818203574020d030406a72041a06080d4f408340c101a9b0106818203573020d030406a10161a06080d46c2c340c101a9181280182035130238030406a7a04c406080d46c2d880c101a 15)
def ZnQ : List Nat := [3707,3319,320,2811,15705681,329,2633,2728,1540,3323,3701,14634729]
set_option maxHeartbeats 0 in
lemma ZnR : Zc Zf Zfr := capStepP ZnQ (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 99 (unW 0x69c5d0149f51f350001ff19f9c0151fa9c5dfbfb15d33f3abc0df9c1e62df33f3a9c5dfbfb15d33f3a670001ff9cfb13fba5f0df9c1d62df33f3a9c2af13a9c2af13a69cfbcdbcae61df9c3d7fd7f350001ff2c0df9c1c82dfaac0df9cc62df33f3a700001ff9cfb1533f5ad61df9c3d7fd7f 15))) (by decide +kernel)
def Zfs : List Zi := Zl Ze 256 8 (unB 59 0x1028103040680230045c06080c8c44c08140c101a189e81028182034019b0205030406803be040a06080d0077808140c101a008429828182034011b53050304068023e160a06080d004b42c140c101a00ba0582818203401360b05030406802e6160a06080d5b8082c140c1019 15)
def ZnS : List Nat := [3766,2208,1154,3323,462,15705681,2633,2811,333,16179777,7189154,3707]
set_option maxHeartbeats 0 in
lemma ZnT : Zc Zf Zfs := capStepP ZnS (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 144 (unW 0x990df6b10001ff140001ff0dbdb660001ff086f40cc0bc6ddb5c2fdf5d2fdf01c010dfdb7bf518df518df55f398df398df016f116f0e13b3b116f116f6131efcc14f6d6dd27df6d6d06b90001ffb90001ff6d1c10660001ff0572df1e21ef650001ffc1ffb533f10bdf28f6e21ef73fc1ffb533f10bdf10cdf5cc1f155cc1f2af15b20001ffc1f156c1ffbcdc2fdff41dfc1f3d7fd7f108df890df6c1f31fcc49fed1c6c1f31ffbfcf33f36c1f31ffbfcf33f36c1f31f1c31ccf2df071dfc1f31f3fb31f460001ffc2f5ce82dffb028f 26))) (by decide +kernel)
def Zft : List Zi := Zl Ze 256 8 (unB 51 0x1020e170906a040a2e54120d4200814dc241a840102b504835080b05030906a10041a06120d4202c140d241a84010681a4835080205371606a10160a062c0d42008340c581a008407018b035080b05034106a30040a38080c80409b00c101a 15)
def ZnU : List Nat := [3766,2633,1503,64,15647427,2811,2208,3709,1674,73,2421,15705680]
set_option maxHeartbeats 0 in
lemma ZnV : Zc Zf Zft := capStepP ZnU (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 197 (unW 0xe0f8d9c9ce7fbc0001ffdbdb8d6ddb55bc3311ef48d3311effafdbfaffaf3311ef4e0fad1df9ce7f082df33fbc0efaf65f9ce7fdba4fbc3311effaf65f2e1df9ce7fdb5bc3311efdb5c90dff71df9ce7f30ddfedfafb90df9ce7f30ddfa4f51ffafae71dfe7fa4f2afae7fa4f2af7131ef9ce7fd72dfdba4fcacdf86f183dfad71df9ce7f640dfa4fcacdf39ddf0c2edfa9ce7f640dfa4fcacdf3aa90df9c9ce7f720001ff6dfbdb640df86f5a4f570f640df86f5620dffafdbd72df0ac71df9ce7f760001ffcacdfc2edffafa3fee7df1ee7dfa3fee7dfa3f1a3f6131ef1d0f1e0fbbbb14f6d6df28dfee7df6d6d06a90001ffe90001ff44f6db4fb4f1ee7df0360001ff07a0001ffff0001ffa96810001ff340001ff05d2af0460001fffb4014f6dfb392dfe5f70f70f09fb7bf820df183df00 39))) (by decide +kernel)
def Zfu : List Zi := Zl Ze 256 8 (unB 51 0x108020587030680210040aaa0d004200816181a009f810284834011402050906a1026040a120d0204c0814241a008405828483508020b050906a2804160a120d004200834241a00840113048340108020e0906a04160a2e120d00408345c241a 15)
def ZnW : List Nat := [3766,3707,333,2633,2811,15705681,72,3771,2980,2421,16179777,3709]
set_option maxHeartbeats 0 in
lemma ZnX : Zc Zf Zfu := capStepP ZnW (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 193 (unW 0xa9e1dfe7f9d0001ff86fbc65f3e7f66d5db3db344f5586f55db65f3e7fd22df6d5db3db344f552af55db65f4a0dfe7f720001ff6d5dbabdb8d0001ff44f0e577fdb55c21ef3e7fb22df6d5c28dfcc5ccc28df344f0e5c28df450001fffc0dfe7f33fab3282df365fec0dfe7f620001ffdb7c44f5db182df0e5db2a0df37c181dfe7f520001ff6d5c50edf344f337a0001ffe52df1a0df381dfe7ffcf330a0df281dfe7f31f3cc3f90df3e7f620001ff6d5c5d3e5f3309f6b0001ff365f3e7f66d5db3db3553db65f3e7fc40001ff6d5db3db3553dba52df5d7dfe90df081dfe7f31fcc8d582df5cc4d90df8de7fbb5dcc8d6d73f382dfcce5fbc48dbb8d4 32))) (by decide +kernel)
def Zfv : List Zi := Zl Ze 256 8 (unB 51 0x108020b120306a28041624060d4082c145c0c1a0081068b8183401020e170306a04160a66060d0040834cc0c1a0081071981835020b05660306a10160a6e060d4200834dc0c1a8401071b818350802056a0306a10040ac6060d4200816680c1a 15)
def ZnY : List Nat := [3707,3319,2633,72,15647427,1503,2811,1024,333,15705680,2980,14368489]
set_option maxHeartbeats 0 in
lemma ZnZ : Zc Zf Zfv := capStepP ZnY (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 174 (unW 0xa6fcffafc211efab81df31f3fafc211ef7a0df981df31f8ded04faf6a0df8dbb5d3d8d6d51f51fe5fbc2af448dbc70f4faf028f8d55f4e0f8d032dfdbdb8d6ddb55bc97f448dbc70f4fafdb55f4a881df31fb40df30fafabbbb5d3db40df6dfb3e5fbcfb4bc70ffaffb28fb40df55fa5a0dff22dfdbdbb40df6ddb55bc86f4b40dfbc70ffafdb55fa781df31fa82df35fafa681df670fcdbccd183dfa670fcdbccd66f55f183dfadb70ff3fbcd72df66f183df65f42fdb5cdbccd5dbcd55f565f5e1df33f6882df5cdbcdbcd510bdffafa7e1dfdbcdbc347df 28))) (by decide +kernel)
def Zfw : List Zi := Zl Ze 256 8 (unB 51 0x10813020d030680210161a060d420082c340c1a8a0105868183401080b260306a1004164c060d450082d9c0c1a8409811c018340114020e0306a1026041c060d004202c380c1a840105870183514020b0e0306802280424060d004202c480c1a 15)
def Zoa : List Nat := [2208,463,3766,2633,15647427,3707,2811,72,3771,3709,2186,14368489]
set_option maxHeartbeats 0 in
lemma Zob : Zc Zf Zfw := capStepP Zoa (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 154 (unW 0xa2d0dfc2f33f33282dfa37c691df632df6de5f3cd3370fcd14fcd35bac2f6fcf33a5afab31f3cc3a3ab391df532df6d50edf3cd3370fcd3cd5bac2fabfcf33a5af291df31f3cc3a1d0dfc2f33f3dc0001ffa3c2fc2f432df6dc28dfcc5ccc28df30e570fcc3cc518df5ba0d0dfc2f33f335a37ce81df332df6d2e370f5305d7df5bac2f6fcf3a5aff81df31f33a3c2fc2f232df6d5dcc3cc370fcc3cc35ba37ca81df530001ff6d370f4a0001ff3852df35b 23))) (by decide +kernel)
def Zfx : List Zi := Zl Ze 256 8 (unB 51 0x1083902050306a287a040a060d004212c140c1a840125828183584024b05030680210a60a060d420094c140c1a8a012982818351d080b050306a9a10160a060d4204c2c140c1a8a0d85828183508390b050306a3a10041a060d0045008340c1a 15)
def Zoc : List Nat := [3196,2186,2980,3259,15647427,3707,2152,333,2811,2633,14368489,7189154]
set_option maxHeartbeats 0 in
lemma Zod : Zc Zf Zfx := capStepP Zoc (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 129 (unW 0x670001ffc2f33c2edfc211efa20001ff5afcc3537c42f01c86f386f344f3cd3370fcde6fdfcd55fc2f686f86f335af06f31f086fcc337c251df832df1c5d3e3cdf344f3cd3370fcde6fdfcd55fc2f65d5d335af530001ff31f35dcc3670f3cacdfc6fdfd91df70f3cacdfc6fdf3d0dfc91df33f1c3482df5131efb91df3ccd7f108dfde0dfa91df3c2edfc211efc2f70f3cacdfc6fdfc211ef3c2fc2f732df1c5dcc3cce5f3cd3370fcce6fdfccc211ef355f 23))) (by decide +kernel)
def Zfy : List Zi := Zl Ze 256 8 (unB 59 0x10802100d0315802040e1a2e062b00420081c342456008103868b848ad180207051c0415630040e5c06082a804081ca00c1055810382819d020aa0114022c050335802100e2406086b005448c08140c1a5f00840102818320123080205030680211c0040a060d0c4204c08140c1a 15)
def Zoe : List Nat := [3319,3707,1373,64,15705681,2633,2208,2550,8228144,14634729,1024,3644]
set_option maxHeartbeats 0 in
lemma Zof : Zc Zf Zfy := capStepP Zoe (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 166 (unW 0xa8131eff1f1d01ef5b69c5d5b4de21ef8131eff1f1d01ef5baa0df9c5d5b483bdf0a3ffc21ef6df1f5ba3cdf0b2f3b6df1f5bc6fa4f8df92f5bac6f20fc6fb2f37fb2f6df1fde21ef7b0001ff02ddf1e0001ff6d70f1215bb2f5b218b2aab6dfc6f0fc21eff1fa4f6d5b7b20fa031efa031efb4fa9c020001fff1ff52df12f460001ff5c0df9cf2f5faf60f82df6d6ddbfb20f020fdbfb3fb64f0dbfb3fb44f312f312f39f086fdb3db70fcd14f00db0db12f0c211ef055f0460001ff42f9c53312f5cacdffafa270001ff9cfb3312f10bdf12fc211ef1e21ef9d0001ff9c33ffbfb12f510bdf12fc211ef 30))) (by decide +kernel)
def Zfz : List Zi := Zl Ze 256 8 (unB 59 0x10205037604402040a0674ec08800081c345c24660081028b98048cc1f02070d030419810160e0a12083307c081c342410660401038684820cc2d02070d0904198040e1a2e12083300420081c340d3a008103828e024e20102072e03049c630040e0a3808bcc60081cb80c1179 15)
def Zog : List Nat := [1373,3644,1154,2988,8228144,15705681,1951,3319,3707,2144,3323,2551]
set_option maxHeartbeats 0 in
lemma Zoh : Zc Zf Zfz := capStepP Zog (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 239 (unW 0x9fb20fb6fb0060040e0cc0082f067adf0092f05b06711efee03daa2ad0f247bcc82f423d03d04002467adf92f5b6711ef7b3d7b20bba7fa7f9c9c2e21ef2e21ef92f5b220e1cc5f214ddf025db3fb3f24b3f93fb3fb3f14ddfc1f9c2e21efb92df33f1c048f9c65bfb12f149f1e1c5dfb21fb3fa131efa3f410001ff12fde0001ffdb48f9c65b012f49f0e1c5db3f21fb3f48fa3f310001ff0112ff1fee0001ffb3f48fa3f65b112f0e1cfcf48f9c210001ff0840001ff14ddfb3fa48f8131ef1cf1ff1fb3f2aff1f5b21fa3f9131ef92f5ba3f2a3fd0f2c6f82f82f0ce21ef0fc21ef121ffc21ef21ffc21ef0e06131effc21effc21ef0fc21ef021fa9e21ef92f5bac6f3bc6f2cc82fce21ef00d21ef121f0d21ef21f0d21ef0e00d21ef06131ef0d21ef0d21ef083bdf0a3fb2f82f2db0001ff1440001ffa3cdf0b2f3b2db0001ff1b52df 41))) (by decide +kernel)
def ZfA : List Zi := Zl Ze 256 8 (unB 59 0x102052a3009048023a040e0a7408804081c1488e811008103828e1d02308020705033a04402040e1a067408804081c380ce811008c03828e3c023180207051c7804402040e0a07c208800081c34a8581200810394018b0220108071203410480230040a38be088046008140d7c11 15)
def Zoi : List Nat := [1373,3124,7189154,16712257,2404,2900112,1691,2468,3319,1527,3323,3624]
set_option maxHeartbeats 0 in
lemma Zoj : Zc Zf ZfA := capStepP Zoi (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 296 (unW 0xe0f20fbd1dfc1f9ccc63d21f33f1c3d93f1c1c3311ef1ccb0001ff27b49f06ddf5b2c8df5b7b82f7b82feb7df7b87f23311ef49f007b7bdacdf605b7bd0f7b87fe0f2e0f7b06ddf7b82f3311ef007b27b93f3d0ea4f440001ffef3df07b05b2d0f287fe0f4e0f206ddf282f10023dbb20bb5b25a0001ffe0f7bdacdf03b0f1f160001ff0bb5b3d287f87f1e47b06ddf82f3b6022bb3dbb7b05b287fe0f4e0f7b06ddf23b1af00e2db0001ff330001ff5d9df7b03d23d2287fd24df3b8b21ef3b06ddf282f192f5bd0fbb3bec0001ff05b27f21ef3b5b5bbbd0fa60df87fdbbbdb006ddf82f3b3b2e03d0e00ea7f20f20f29c9c5b5bcc3d24f8df4f8df25d5d3db3f83bdf3311ef020e3311ef223d0e1c340001ff293f93fb3f3311ef1c1c05b16f216fab06ddf2121221cb0001ff340001ff670001fffa0001ff2a131ef20f9c9cccccd2ddfb3fab6dfb3fd50001ff12f0e1d0f1db1e0f1e282f02092f5b6711ef0dc0001ff2430001ff0e1d0f1db1db27b82f02092f5b6711ef10dc0001ff7b152df 49))) (by decide +kernel)
def ZfB : List Zi := Zl Ze 256 8 (unB 54 0x204c081ce024120130207380904804c081c38241200102100e090480081c34a824122070d172a090484081c356c2412102070d48090484081c35902412001020d3b090480040838ec24121020b0530090480040834c02412001020e3009048408345cc02412 15)
def Zok : List Nat := [201,326,3709,2811,2633,15705681,3707,1024,3771,3254,2468,3323]
set_option maxHeartbeats 0 in
lemma Zol : Zc Zf ZfB := capStepP Zok (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 169 (unW 0x8d0df48fa3f5a0001ff83ff1f182df7d0df2a7fa7f9c9c5d33d33231c62df3e0f2a7fa7f9c9c0edb3518df53db55d9dfe0f3a7fa7f9c9c0edb3518df3db15d9dfa7fa7fdd1df29c9c3d225d0416f202a62df20048fcd1df9c5a0001ff16f082df22648f9c5dbc648f9c31f5dbc648f9c31f5dbc692031ef2031ef9c9c5d3d8b08b0e5f1e0f7b2031ef2031ef9c9cdbdb8bdb518df8bdb55adf1ea0df7a1dfc1f9c31f8dda0df9c1f99c9c5d3d8d08d0e5f1e0f8dc1fae1df9c9cdbdb8ddb518df8ddb51ca0dfc1f9cf3fbcb92df44 26))) (by decide +kernel)
def ZfC : List Zi := Zl Ze 256 8 (unB 54 0x204c2c1c14241200102e2050904844c0840142412013021005090484202c401424121020b10050904800408b01424121020b2c05090484fc081c34241281302070d0904804c081c34241200102100d090484200840342412013020726090480040840982412 15)
def Zom : List Nat := [201,3644,2811,2633,2468,3707,15705681,66,3319,1024,3771,3323]
set_option maxHeartbeats 0 in
lemma Zon : Zc Zf ZfC := capStepP Zom (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 169 (unW 0xdd0dfba1dfa131efa3ff1ff1f482dfe0f9a7fa7f9c9c0edb9d0f5fbfdb044fd50001ffcd0df48f9c7a2df3e0fbd0dfa7fa7f9c9c0edb6a2dfd0f5fbf0db544f8b0dfaa1dfa131ef9cf1ff1f37b0df9a1df48f9c31f3e0f3c1f09c9c0edb3d0f5fbfdb044f6b0df8a1dfc1f9c31f35b0df48f9c2913d83ff1f382df83fad0df48fa3f5a0001ff383ff1f282df9d0df2a7fa7f9c9c5d0433d3320e62df35c3a7fa7f9c9c5d03d3301e5f4b0df48f9c7a2df383ff1f3e0f2a7fa7f9c9c0edb33d5fbf53db55d9dfe0f3a7fa7f9c9c0edb33d5fbf3db15d9df 27))) (by decide +kernel)
def ZfD : List Zi := Zl Ze 256 8 (unB 59 0x5c02070d2a0304802040e1ab60609004081c49980c120081058298018240001020d30030480002041c600609004082c15640c1200008106ac818240001020e59030480204160b200609420601c14700c110009810382aa824000102100555048000204200bc609004fc2c1c142412 15)
def Zoo : List Nat := [1373,3707,3254,1024,2633,324,15705681,2811,3771,3709,2468,3323]
set_option maxHeartbeats 0 in
lemma Zop : Zc Zf ZfD := capStepP Zoo (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 188 (unW 0x48fed1df9c5b5b0fcf16f23d5dcb0df48f9c5d5bbc1a48f9cfbe90001ffbcfba82dfa6c1f9c31f8da9c1f09c9c5d3d8dfb5b8dfb4fbe5f0a8dc1f09c9cdbdb8ddb5b86f40db50a0b1df4031ef9c31f860dfa94031ef09c9c5d3d860dffb5b860dffb4fbe5f0abb0df4031ef09c9cdbdb860dfdb5b86f40db75adf0afa1dfc1f9c31ff3ffa4dffb03dabb3d4affa4df9b21efab6df3dea4dfcd0b0001ff652dff1fe0f2a7fa7f9c9cdbdb5bdb3d0f586fdb5e0f3a7fa7f9c9cdbdb5bdb3d0f586f0db1e0f3a7fa7f9c9cdbdb5bdb3d0f567adf0db0ab0dfca1dfa131ef9c3df1ff1f582dff1f 29))) (by decide +kernel)
def ZfE : List Zi := Zl Ze 256 8 (unB 51 0x1020b2c670304a260420700609474081ca00c1184010394018231302100e0304a1016201c06094082c40380c120081160701825020b2c0e0304a1016202406094082c40480c12008116090182514022c120304a0416582406094081ca0880c11 15)
def Zoq : List Nat := [1373,3707,3254,15647427,68,3771,1024,7189154,2811,2633,3709,2212]
set_option maxHeartbeats 0 in
lemma Zor : Zc Zf ZfE := capStepP Zoq (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 199 (unW 0x5af8b1dfc1f31fb4f3fd0df5af48fb4fb4f06f145f28b16f37fb4f15b5b90f5b5b37f220f20f137fb4f16f7b16fab6dfa2f1031ef66f90f8bd27df8b09f37ff90001ff820001ff16f116f316f3b4f1635f35b5b331313b4f16f316f8b2e4f66f3d27df83ff1fde21ef35f4af3372df83f83fed0df5af48fb4fb4ffb356a131eff1ff1f35af648f31fb4f33c2fc2fc1f0dbb4fdb5bdb35b86f566f0db055af6c1f31fb4f36a131eff1ff1f35af260001ff48f31fb4f3c2fc2fc1ff90001ff5db4ffb5b3fb366f3fb135afc1ffbfb35af2b1dfc1f31fb4f16fb4f5bb4f116f216f8b61a2f8d8b2bc1bc16f7b16f1b0001ff66f8d8bd27df1e70fc90001ff70fa4f6f21ef452df 33))) (by decide +kernel)
def ZfF : List Zi := Zl Ze 256 8 (unB 59 0x10254051c044023004a80a380880420601cb80c11840c01039701822000102542e03044023004a85c06088046c2cb0140c1200ae01038681824011302100d03048021016201a0609004082c40340c1200008116068182401020b2c0d0304802a2040ea00609004082c40980c12 15)
def Zos : List Nat := [3707,1373,3254,1024,1821,7189154,2152,15705681,2468,3323,7695664,2551]
set_option maxHeartbeats 0 in
lemma Zot : Zc Zf ZfF := capStepP Zos (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 244 (unW 0x110092f05b001001087f1e03d2e0bc5e0d2fdf1e01192f5b100e1d0f187f00e2bc208d0001ffa20001ffd2fdf10d21ef00192fab12f4af13112f312f337f3d93fcdf0fc131efc90001ff3540001ff93f349df0d21ef00a0001ff05b133b0f1f160001ff110092f05b0e0c6f3bc6f1e01de070f001192f5b00e13b3b110237f205d0001ffb52df70f3c1dfc1f9c31ffb12fb3f1c93f12fcf2dfecf48f9c5d0fcf5b012fce01ef5d13d33f0e1cc2fdf0e0df48f9c3ce01ef7a2df33f93f1cc2fdf6a131ef9c31f12fce01efb3fb3f3c2fdf648f9c31f3ce01efb3f93fc1bdf3c1f09c9c5dfbb3ffb12f5b387f87f3fbb3f3b3fbcb3f1c1cfb93f93f0e5fe5fd2fdf70f0c1dfc1f9c31f3ce01efb3f1c93f93fc1bdfdb0df48f9cb3f00ce01efb3f134ddf34ddfc82dfc2fdf29b1df48f9c31ffb3b3f93f 39))) (by decide +kernel)
def ZfG : List Zi := Zl Ze 256 8 (unB 59 0x210300e0a3808c2060081c147011 2)
def Zou : List Nat := [3644,201,16712257,2468,7695664,15705680,1154,1823,3323,3319,2421,1673]
set_option maxHeartbeats 0 in
lemma Zov : Zc Zf ZfG := capStepP Zou (by decide +kernel) Zp (Zk 123 573 0 (Zb Zh 37 (unW 0x1a3fa3f0016f9df92fab590001ffa3f3a3fd0f33fbfbbf0f93fcd4dce21efb90001ff33a0001ff220001ffa3f0a3f1a0001ff0a3f130492df 8))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxI : List Zi := (((((ZhW ++ (ZhX ++ ZhY)) ++ ((ZhZ ++ Zia) ++ (Zib ++ Zic))) ++ (((Zid ++ Zie) ++ (Zif ++ ZeJ)) ++ ((ZeK ++ ZeL) ++ (ZeM ++ ZeN)))) ++ (((ZeO ++ (ZeP ++ ZeQ)) ++ ((ZeR ++ ZeS) ++ (ZeT ++ ZeU))) ++ (((ZeV ++ ZeW) ++ (ZeX ++ ZeY)) ++ ((ZeZ ++ Zfa) ++ (Zfb ++ Zfc))))) ++ ((((Zfd ++ (Zfe ++ Zff)) ++ ((Zfg ++ Zfh) ++ (Zfi ++ Zfj))) ++ (((Zfk ++ Zfl) ++ (Zfm ++ Zfn)) ++ ((Zfo ++ Zfp) ++ (Zfq ++ Zfr)))) ++ (((Zfs ++ (Zft ++ Zfu)) ++ ((Zfv ++ Zfw) ++ (Zfx ++ Zfy))) ++ (((Zfz ++ ZfA) ++ (ZfB ++ ZfC)) ++ ((ZfD ++ ZfE) ++ (ZfF ++ ZfG))))))
set_option maxRecDepth 16384 in
lemma Zu : Zc Zf ZxI := (Za (Za (Za (Za (Za Zrq (Za Zrs Zru)) (Za (Za Zrw Zry) (Za ZrA ZrC))) (Za (Za (Za ZrE ZrG) (Za ZrI ZmB)) (Za (Za ZmD ZmF) (Za ZmH ZmJ)))) (Za (Za (Za ZmL (Za ZmN ZmP)) (Za (Za ZmR ZmT) (Za ZmV ZmX))) (Za (Za (Za ZmZ Znb) (Za Znd Znf)) (Za (Za Znh Znj) (Za Znl Znn))))) (Za (Za (Za (Za Znp (Za Znr Znt)) (Za (Za Znv Znx) (Za Znz ZnB))) (Za (Za (Za ZnD ZnF) (Za ZnH ZnJ)) (Za (Za ZnL ZnN) (Za ZnP ZnR)))) (Za (Za (Za ZnT (Za ZnV ZnX)) (Za (Za ZnZ Zob) (Za Zod Zof))) (Za (Za (Za Zoh Zoj) (Za Zol Zon)) (Za (Za Zop Zor) (Za Zot Zov))))))
def Zig : List Zi := Zl Ze 256 9 (unB 67 0x102070503045d0a4023a040e0a084014804081c1488108029008103828e0210053080207050304200a402040e1a06084014804081c380c108029008102818203100520102050304062f0a40210040e0a06092a80420081c140c11dd00810382818b023ba000102050304067740002040a06080d708000408140c101969 15)
def ZrJ : List Nat := [3644,16712257,8228144,3323,2900112,2468,2811,2404,333,3319,3707,1561]
set_option maxHeartbeats 0 in
lemma ZrK : Zc Zf Zig := capStepP ZrJ (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 539 (unW 0x869f898dc010df90d9f6c0190dff7f04c7d0010631df00880df1e010e03b2df0e02040e062089541efd9f8686c06c8f8df64e00c0e07b4241ef8541ef4241ef94241efdcd80df20d9f06c9bb1fb8adfb1fb8adfb1fb1f0835dfb1f1e00c1e0b1f0e0968f3541ef68f268fdc2404bd9f06c0010141df2e020e020880820fc73fb8adf4b90c09869f84b2480e4f80dfd9f6c989b1f0341ef9114848721df414210c002021869f82859f47cd9f242f6afb1f0341efd80df14021df414210c01b2df0e20218898dc5c406c2b250001ff2bb1f0341ef0032f0105b0001ff2e00c002b00908898dc5c406c2b5c2b40f40f0e40001ff9018f32f0bbb4df7541ef011005b0001ff0320df0e00c002b1e09016b36b6b36bc7edf169b34b6b36b31314b339bbb4bacfc79f58fab39b6af9bf0c0c3033ac0ac16b36b6b36b26f1e04b6b36b01304b33004bac043f06541efac180df0e0acac00c0c1e04b6b26f30f6bbb6bdca60dfbb0d9f6c1bb2e0acac4bf7f04cacac0acac000c0c1e0b93dfbb0016b106b16b0dc010015e060e04c6e032f2e00c0c9e016b106b16b0dc010013e02b060e02b040f6e07621ef032f4e00c0c6e0bd153f53f13f19cf013f113f1dc01196f013f113f1053fbb0013f12b2bb141ef06653f002b040f0013f1b3cdf10241ef0653f653f07621ef132f0e0c5f01b0e053fbf31ef53f111041ef1041ef1018cf8cf1012b147f011 65))) (by decide +kernel)
def Zih : List Zi := Zl Ze 256 9 (unB 59 0x1020e0304060a6040a4406080c14c0814dc0c10182981028e0182030520102050904060a6040a0612080c14c08140c58101829810281ce82030530205030419060a6040a06082a0c14c08140c12e418298102818203138530205030406210a6040e0a0609c814c081c1470117429 15)
def ZrL : List Nat := [3644,2900112,8228144,16712257,3323,2404,2468,333,2941,194,3319,3707]
set_option maxHeartbeats 0 in
lemma ZrM : Zc Zf Zih := capStepP ZrL (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 472 (unW 0xc0f18118181e176f940001ff2e1c0f4a0001ffc0fb9fd60001ff0e13a0001ffb50001ff0e1c0fd90001ff860001ff59f59f32f1109f580df0c1c0f1c03dfae188686060a2f00dd470001ff09b9b8b5dfb1f0341ef0032f00c001012e088bb8950001ff0bb0bb00bbbb061e0e3fe3f1c5df1c5df32fbb4df7541ef00c0010100e3f08818110bb0e010bb009c0001ff2e032f0880df1e05f2df01001611f2f3e150f950001ff41e16bf950001ff911ca0001fff2f40e1dd932f11bb40cae1606f1e1560001ff41150f06f50f401aa0001ff050001ff46b0001ff49b0132fbb4bb00c0e10e088bb842f4450001ff6c1401da0001ffc40001ff3d0df49b0bb32fbbbb00c4bb1e2df4bb10088181109b50f950f010419b52f2b132f0c0e101088180e1c50001ff52f2b09f3e032f000c2e01050f8898dc5c943fab58f13e0a541ef32f000c50f0e00c0c900881811b50001ff009f4b94b32f032f104100e118f32f0be3f0c110101881811c50001ff11018f32f0be3faa0001ff032f032f0e00c3e014b8898dc5c943f5c4b84f90abfb541efa541ef32f0be3f110032f032f0e00c4b3e00c0c90869f828247bd9f6c2d2d99029119f02011024102042068f3541ef68f968f010df90d9f06c0290dff7f04c7d001078f241df78f00980df1e04b2df002020e0 61))) (by decide +kernel)
def Zii : List Zi := Zl Ze 256 9 (unB 67 0x1020705030904150a6040e0a062c082a14804081c140c10d4290000810281824b052010205039d04960a4000210040a060c148000408147010182900008117018203052003102050304060a4023a040a06080c148042008140c101829008d8102818203052011802050304060a40204160a06080c148000408340c101829 15)
def ZrN : List Nat := [3644,3707,16712257,8228144,2900112,3323,2404,2468,333,194,3071,3319]
set_option maxHeartbeats 0 in
lemma ZrO : Zc Zf Zii := capStepP ZrN (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 556 (unW 0x3f50ffcf40001ff7b4a11df00c8fcc541ef7d7d0f73df0c50f869f30f828dc222d2d58f2d4e00c50f1e00c0c2181081810110110200102d9b2e069f10d1f032f1e02d0100c0e1011011001008818110250f950f010212d52f2b69f32f2d10c0e101038ab3868ab386839b63620dfc0fddc0f33ab69bf60001ff29f43fd60001ff620df36c0001ff3dd80f43f240001ff32f620df3cc0001ff7c9b320001ff30c0cdd0af35c3356f7b0001ff3a90001ffe10001ff3168f1068f168f101e104bbb0010caf62e01101c0001ff032f0e0980df0e23df0e10110010018181810c0f1c0f10110400104af6004c0e01108c0df032f1e0b23df0e101100100181081810110110bb0010d90001ff4d2e0daf36f07621ef132f0e0440001ff0e0bd0e101101100110e05c36f0884d80100a2ff3f240001ff0e0e90001ff1e032f0010c1e018a2f887c884d8019b1c0fe4fc0f84f044b3643f05f58f9b39ba40001ff03f4b32f9b19b10c0c42f42fac0001ff9b640001ff030184d887c8868017c1c0fe4fc0f960001ff040bf0e80f080fa541ef5c18fabfb541efa541ef59f59f32f18fdb0001ff1c30001ff10c0c42f42fa60001ff018f08181881800e1dc11049b0dd76fa2f16bf6050001ff06c0df32f0c0c173f110c9b0001ff5f2df10c0c10c1e1b241ef818dc100e184d1840001ff041861a0001ffb50001ffdd1a0001ff9b01803fcaf032f0c10c0c4e181e1814d16cf1f50001ffbb1e1818bff0f91103f911819b0001ff97621ef132f11bb90cae1 70))) (by decide +kernel)
def Zij : List Zi := Zl Ze 256 9 (unB 67 0x1080207050304190a65a040e0a06083214804081c140c1138290081038281824e052010207050304bb0a402040e0a0608bc14c60081c140c117829008103828e020a8520102072e0304150a610040e0a06082a14c60081c140c1054298105838281820a8520102070d0304150a402040e1c06082a14804081c1424105429 15)
def ZrP : List Nat := [3323,3644,2468,8228144,15704641,2900112,2404,3707,333,3319,3006,194]
set_option maxHeartbeats 0 in
lemma ZrQ : Zc Zf Zij := capStepP ZrP (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 371 (unW 0x88081c0ffc030001ff4b58f154f62f00e81c0f2d2d58f54f62f0869f8985d0001ff92bfc79f78ff7f02b0341ef1078f478f5e054f54f062f62f02b020869f828222d2d58f2d90191890df0201041005c02a83df02082869f50f89875fb2f75f975f2d2d58f2d9101001042d12d02954f54f962f62f9921869f898b2f9043f4d0001ff58ff7f04c010110e0b20001ffae02020e0808b2f26d0001ff1690df5cf0f168f3541ef68f968fb2f975f0fc79f58ff7f014e019f62f62f00541ef0541ef062f62f0e4f0262f62f0869f89875fb2f75f9fc79f58ff7f04c14e019f54f54f00541ef0541ef054f54f0983df0254f54f08808b2fbc0001ffc90df954f62f0808b2ffc5c283df98b2ff2ffcdd181054f62f9869f8b2fb2f86973f98fc79f58ff7f911982819b2f18b4054f54f062f62f902175f869f30f8b2f859fb2fb2ffc79fcc0001fff7fb90dfd541ef121b2f120df18b475f0083dfb2fb2f62f62fb2f02162241ef73f9b2fb2ffc79f58ff7f9a60001ff121941ef0df4054f54f962f62f0021 49))) (by decide +kernel)
def Zik : List Zi := Zl Ze 256 9 (unB 67 0x1080207050309040a404160e0a06120814800081c340c2410298401038281a48205201020705033a040a402040e0a38f00814804081c140de01029008e8103828b02052010207052216040a402040e0a382c0814c20081c140c58102900810386818b020520102070e0316040a40002040a38be08148000408140d7c1029 15)
def ZrR : List Nat := [3323,3774,8228144,16712257,6656577,333,1544,2404,2208,3189,2421,3771]
set_option maxHeartbeats 0 in
lemma ZrS : Zc Zf Zik := capStepP ZrR (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 522 (unW 0x26bbdaf1c0f7b478f9b478f910001ff10c53f2241efdc1e172f7b81f0e21e16cb0001ff287d22869f8b241ef86d0001ff500001ff7b25cf80c10c1e186e172fb50001ff81f0e45e150f2b0001ff50f48469f180e181390001ff3c0001ff1020001ff0e1560001ff0e4fc0001ff484bd7e181e188bb82c0f9b78f78ff50001ffbb0c869f8282472f7b81fd9fe6f417d1ee0df02011024bb7b202bb3e41a3df4242bb68f268f3541ef0bf68fbb68f75fa60df75fbb98f7d9241efd9f7de6f14100175fbb7de31df0603f207d1a3dfbb21082869f0bf8bb875fa60df75fbb98f7d9241efd9fe6f141001107d475fbb7d9b00c0c207d7d4bb410627d98f72f72f89541efd9fcf9df72f868e6f7d8f8df72f4d0001ff72f63f463f0063f7d7eddf72f0a0df63f0272f0c72f98f043a3df47b63f04241ef69f4241ef64241ef3d0001ff27dd9f7de6f0d63f463f0063f1eb1ff90df835df63fb1fb1f00c0427d2a3df47b63fb1f068f3541ef68f268f242d9f2e6f141001bb2d31df02041a3df421088bb825a0001ff7d7eddfcc0dfbb0c0a3dfbb869f82480e472fabb341efd9fe6f1148481421bb8bba50001ff911df40c442f93df421bb75f869f53f82859f472f7cb341efd9f21414213d0001ffc20001ff6afa50001ff811df40c75f403f0e2e93df421a60df168f1068f168f101e17d07de6f003541ef1088f0e0107e0001ff0e07d0e0980df0793df0e1011001001810818101101172f7d81f04e6f0069f1088f0e0100107e0001ff0e07d0e0880df0693df0e101101100100 72))) (by decide +kernel)
def Zil : List Zi := Zl Ze 256 9 (unB 67 0x102070d2203040a402040e1c44060814804081c145c0c102900810382950182052010207053303040a402040e0a90060814800040814ec0c1029840103828e0182052011d02070509040a4023e040e0a12081480420081c1424102900010583828482052000002070d09040a402040e0a44120814804081c145c241029 15)
def ZrT : List Nat := [3323,3709,16712257,8228144,2900112,3771,333,3707,454,3071,3254,2468]
set_option maxHeartbeats 0 in
lemma ZrU : Zc Zf Zil := capStepP ZrT (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 540 (unW 0x8d869f88b8b8184d28b8b7c1390001ff98b8b0d10d836f7b44c0001ff98b51f8910001ff8bb1f0341ef90c00218b18b0c0f869f30f88b859f128b7c11a0001ff8d8b8b0d10d7b4c0001ff8d8bc0f1a0001ff19bdfb1f0341efd80df0cc0f02d3df8b7b218b18b062241efd1f8d48d129b7c1daf09b00d10d1e401412590001ff930001ff49b1e40c041e08d2022241ef160001ff0e2a31df21000d10d1e20121410001ff402b2b20c02020869f868d1f1280f7d1eb0001ff09b00d10d4049bfc541ef610001ff49b19bdfc541ef0c04219b109f9bf075f869f30f868dc5cf121000d10d1d0001ff0458f810001ff402b0c75f07d0c0c217d0987b08688b04af8b69f9088f1e035f4041e09b09b1e01002b00c7b97d08b9007d049b0088081c0f0bb4be90001ff044bfc0c0001ff190df2d17c3df1f3f27b7b2241ef14ad0001ff7b4417b17b4007b2b2b9c10001ff0210c040015c24dab2f0f2241ef1450f370001ff90f44190f1c0f90fc0f98f49241ef447e0001ff950fd10001ff4210c0c24490f90f15c37cab3ab2241ef167c34b270001ff334131c0f3c0f0c0001ff44b2dfc79f58f6bf3d10001ff6af2d31310c0c1e32d330f112241ef11dc7e1ab03f24d221e1ab8bff50001ff1e0001ff21620001ff0e173f20c0e10c4e168f9e1641e1d90001ff0c0001ff1620001ff1f6f1142f4bd3e168f1e17b2241ef4d7b47b127bab17d0001ff47b40d10d400420001ff00c04217b10062241eff60001ff8d48d1276fab16456f40d10d0e425cfca0001ff46bf1e40c44218d18d28d 72))) (by decide +kernel)
def Zim : List Zi := Zl Ze 256 9 (unB 67 0x1081302070503040a4026c040e0a060814c2060081c140c10290084058382818205308020b070503040a62804160e0a060814800040840140c102900840108028182052000102540503040a4023004a80a06081480474081c340c102900840103868182052010802072603040a4023a040e1c06081480420081c380c1029 15)
def ZrV : List Nat := [3323,3644,15704641,7189154,3771,2468,3707,333,6656577,2811,3319,1154]
set_option maxHeartbeats 0 in
lemma ZrW : Zc Zf Zim := capStepP ZrV (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 518 (unW 0x334a0001ff331b0001ff530001ff354f62f3c13c23c21078fb241efdd01ab178f6e0001ff3c43c04e541ef1bf80f0e541ef2b2bab0df52f212054f54f462f62f56f03c313cf0ffb0001ff1333c05fbd0df1f2f0f3df11330f5a0001ff4bb241ef3dc34b329f3e90001ff53f4b358f8bf3a00001ffffadf1313354f54f362f62f331309f133fa0001ffd20001ff154f62f1335a0001ff13fa0001ff2a20001ff154f62f3c3a2f2241ef3080f0b241ef0d1f3dc05cf30e03c650001ff3cbb053fbb1e01bf3080f002b2b1052f1e0470001ff390054f54ff2f0362f62f17f039b003c33cab3cf3f2241ef4bb241efab0dd9b34b5cf3c501df3c0bb4b1bf58f0e80f6af9b480df9b306f054f54ff2f62f62f590001ff04b4b3c0e1030f10b241ef011dc0110e03c13c1053f21e01bf104ba21df002b2b790df052f1e014b1100f2f0101fe3df010110013c13c30fb241ef100e1dc13c13c0253f1bf24c4c0b21df2b2b690df52f11f2f11ee3df20e14a0001ff28b90f198b18b150f8b8b17f7b472ffb0001ffb341ef90f8b90f8b92b2b7a0001fff6ff80df21054f54f062f62f8b0111e3163a0001ff34b31314b3384f30a0001ff8b44b358f8bf3210001ff331313354f54f362f62f333c13c33c31dc0001ff9b34b3c34b33c33c9b24b31bf58f530001ff39b6af31313354f54f362f62f331da0001ff28b3c190f3c8b59f3c7b3c72fd1fb341ef90f8b1bf8bbb0001ff2b2b4a0001ff6afe80df210ed3df8b7b62f62f8b03c13c33c316da0001ff333c359f3c33c8b4f3f31bf29f4a0001ff31b0df6af313133dd3df3362f62f33 74))) (by decide +kernel)
def Zin : List Zi := Zl Ze 256 9 (unB 67 0x11302070503041a61026040e0a06083480004081c140c10d1009181038281821a201080207051c040a40210040e5c06081480420601c140c1029008f8103828182052012302070503040a40046040e0a06081480794081c140c10298e840103828182052012d02070503040a40228040e0a0608148044c081c140c1029 15)
def ZrX : List Nat := [3323,3644,16712257,6656577,3707,333,2811,7189154,1284,3771,3319,2468]
set_option maxHeartbeats 0 in
lemma ZrY : Zc Zf Zin := capStepP ZrX (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 566 (unW 0x5ca2f23289f22d1f232dd1e29b9b22b2be60001ff52f20c7cf239babdd2dd4df0f30cb7f90f288f088f09cf0ab20620e013fab13f200af20f60df07d0013f90f0d1f002b2bab052f0e0670001ff00a8f290f2007d027d02200b7f13f7c213f088f09cf13f213f0ab0e22641ef13f213f00af2e213f0f3f02b2b4d52f20a8f02203c13c33c316fc0001ff04b1641ef301314b33c33c0bb4b36f1bf58fcaf39b0001ff6af290df313160f3df30302041ef12041ef32041ef316ad0001ff04b301314b32041ef32041ef044b0641ef58f4af39c0df31316ce3df30303f31ef13f31ef313130fd1f4bfb0001ff4bb241ef353f353f4b33f31ef33f31ef81f4b3f31ef43f35f58f5cf37c0dfffadf0c1310c3f2f330caa0001ff7c3df30c0c33c13c7d27c3c6284f2241ef3c1050f3c4e0001ff90f40190f150f90ff541ef3c43c014198f49241ef441bf3c9b050f2b2bd10001ff52f4010c0c2440e90f24188f0100a90001ff22012120ac0001ff2201210e290f09b02b2bc00001ff52f200c02203c76f288f088f0b241ef07c20390001ff20e03c4af3c20d30001ff20f60df07d001bfab04f0001ff002b2b3b0001ff052f0e0090df000c290f2007d027d0220033c1f2f20b241ef3013133c33c041bf2b2b9b52f0c1e39d0001ff3c04038b3c47eddfd90001ff90f0c3c13c33c3104bb241ef301314b33c33c044b1bf80f058f2b2b410001ff52f310c0c303301bf11bf31bf80f113c0001ff9b0b241ef3013131bf31bf041bf345f150001ff39b3230300c4e3110b241ef301313cc0001ff32043302b2b5c0001ff52f30c1e3 74))) (by decide +kernel)
def Zio : List Zi := Zl Ze 256 9 (unB 67 0x10207050304350c40002040a06080c18804082c140c10183100810382818210062000102070503044a40204960e0a060894804081c140c1030ad0105838281820615a0102070503040c6540002040e0a060822804082c1c140c10450081038281820608b020b070503040c1140002040e0a06083480420081c140c1069 15)
def ZrZ : List Nat := [3644,3323,8228144,2900112,2468,16687681,3707,333,324,3771,2698,3319]
set_option maxHeartbeats 0 in
lemma Zsa : Zc Zf Zio := capStepP ZrZ (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 561 (unW 0x230f2dc224c2d2d5a0001ff2df60001ff2b40f1221220c202002211050df1ab1dc27fd1f11abd60001ff76f7c27f14c1f50001ff6d1f4db9f670001ff27f2b140fb9f06f13f1460001ffdd4af370001ff32f27f1b9f36f0c940001ff1176f27f17a0001fff50001ffcb0001ff84f0abb30001ffac0001ff0520001fffd1b7f89fabdc627f6dd113ff60001ff13f76f460001ff4c4c13f635f270001ff7ca2fb9fe60001ff2b40f13f42f4afcaf32f0c0c940001ff16d0001ff6f3fdde30001ff230f2dc22abd9f6c4c2d2d62d42f2bb1f0341efc10001ff127c7e0001ff2212210c2022000e21e1030f10011dc0110e06041ef1021e01067c005c2e010c15041ef01007d01022000e130f101dc100e16041ef025c7c04d0c0020122241ef30f42f11dc114dda0001ff0c0c10c1a70df120c20c0ce00001ff4e1570df121224c4c0001ff4c230f2241efdc242f214d0af0c0c10c770df3b0001ff220c20c0c550001fffdb7f1e126b89f89f20e13f4c230f2dc2e26ba0001ff20c2bb22660001ff127b1e3f1e3f2570df22140f7b40f250f9d40df0030f0e0ab0dc04d1e04dce006f7e00cae0fde241efb7f6b30f10f089fabdc606ab10f13f613f006f13f25cb0f45f0206d40df370001ff660df213f0c5c5cd40df42fb9f930f6dcabf2f2ddb0fabd40df6660df2670001ff50f9910f0e035f10f0060001ff17fd1f21202f02f5c11d40df570df27fc71df1222df7bf0f2fd7c13f27c360001ff91b0001ff213f02f38f660df7b4b323330f37cf3dd3dc660dfab1e34d27b23223324b9b7c3a60001ff7cf9b39b220c24b3307cf54f54fdd2362f0e203324b637c9b7cfc0f4b69b4d9b34bc0fabc0f4d9b278f4b2dfc79f58fe60001ff7cf9b6af2d1330c0c5c4b054f54febf62f2d0 82))) (by decide +kernel)
def Zip : List Zi := Zl Ze 256 9 (unB 59 0x1020b070d03040c402040e1c060818c082c1c380c1031008103890182063020b071203040c6040e0a44060818c081c16140c1031008103828482063020b070509040c6040e0a06120818c081c140c58103181038281a0820630207050371040c6040e0a06083218c081c140c105431 15)
def Zsb : List Nat := [3323,16687681,3644,2900097,2900112,2468,333,2633,3771,3319,3707,2438]
set_option maxHeartbeats 0 in
lemma Zsc : Zc Zf Zip := capStepP Zsb (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 513 (unW 0xfd1b7f6b30f6e16b1226b5cdb0001ff20c0001fff6f0c0c2112900001fffd1b7f1e130f117041ef0e159f2e17b24e167b0001ffb0f10c0001ff16af117b21b0c3c3e1270df110e205f971dffd1b7f30f117041ef2e159f12215c7b0001ff20c0001ff6af0c0c2112b00001fffd1b7f1e130f5e17b24e165b0001ffb0f109f1e17b2bd0ca90001ff3e1270df10e217f871dffd1b7f30f1e12215c5b0001ff20c0001ff10c0c2112010001fffd7bb7f30f7bdc7b13c23c7bb0f145fe10df7b7b17b4a0001ffe10df7bed76f8b5df390001ff1b0c3c7b07b2430001ff0e7b0fd2b7f30f2dc23c23c4db0f21170001ff970df22127bd9f6c2b0001ff17f52f262040001ff7b60f23c20220fd1b7f0e13c130f119cf0e1dc2e1ab5c22e13c1ab05fe90001ff1550001ff152f111af21b0c3c3e1fe0001ff110e236f900001fffd1b7f130f119cf1dc2e11e25cea0001ff2db0001ff52f0c0c2112481dffd1b7f3c30f9cf1dc1d3edf12641ef7b21e1f0f6bf221e13cca0001ff740001ff52f7b256f21b0c3c102e20fd2b7f30f2dc22b0fd9f6c3641ef13641ef21221daf650001ff52f170001ff56f21b0c3c200e210fd2b7f30f2dc227bd9f6c1221daf740001ff52f7b4f0001ff21b0c3c2bb0e2120001fffd2b7f30f2dc223c23c4db0f21daf870df221219f224c2d2ded2dca0001ff52fc4f0c3c2870df217fe10001ff2fd13cc7edf30f6b16bdc13c13cb8f11bf2d2d6bf2d520001ff52f4d3b0001ff221e1221b0c3c10200220c0c2fd9b7f30fb0fdcb0f5c4cfc79f09ff7fbb1df52fb7f1b7f21b0fb0f17b21b0c3c90b0f00b0f21 74))) (by decide +kernel)
def ZfH : List Zi := Zl Ze 256 9 (unB 67 0x102070503041e7540002040a7606091080004081c140c10c900810382950182192000102072903040c40204160e5206081880004201c140c1031008e8103828182062014d02070503040c40210040e0a06081880450081c140c10310084058382818206308020b070503040c62804160e0a06081880004081c340c1031 15)
def Zow : List Nat := [3707,1373,3319,6656577,16687681,6726209,1024,3771,3323,2468,2438,3644]
set_option maxHeartbeats 0 in
lemma Zox : Zc Zf ZfH := capStepP Zow (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 649 (unW 0x4b4b1b226fc0f0b0b4b6b66b4bc0f6c0f1b7c1b78f4bb8fc141ef1241ef4b02b2b052f40fe041ef0c0c0054f62f4c06641ef1b11b27e04b4b1b9606b66b0dc0f3f00bbdf5641ef0bbdf0e341ef0c7adfe341efc7adf0e032fd341ef32f0e341ef001bc341ef1b081f1e0e341ef0e0c4f02b04b02b052f00e341ef02b2b0e02b0e00bbdf0bf31ef0c7adf01041ef032f08cf002b047f04b4b1b8d8226f88f1b030f88f0b01b08682dc0ab200801bab1b281f05341ef205341ef07d001241ef9b1b04b9b002b2bab052f0e05341ef0800c24b03f20054f0262f5341ef022004b4b1b226f1b30f0b1b73f22dc24b4d4b288f0024641ef1b21b81f0e207c221241ef1b4b2b2be4f52f9b0200c4b054f62f62f201121130f10bb0f5cdaf570df22e1270df1350001ff281f7b210e21269c0001ffb0f12b2bad0001ff270df2570df7b2628dfa70df2041ef20e10270df0e20d71df130f0b1273f223e1281f225c9c0001ff22b2b1b0001ffb9f221270dff81df13dd3330f3a2f02f34d3dced390001ff1e3f0f681fedd1f302f360df33d1f3a2f02f5a0001ff02fffadfed3ed35f765df0c3f31efe4f50ff0f6491df34b02fca0001ff360df38d0001ff8bfed0810001ff127b81f10b0be60dfc7adf0b0b81f7b7b17b1879df81f7b81f7b72fb0fb341efe60df7b7ba40001ff6c0001ff81f2b2b1a0001ff52fa10001ff1b0c3c7b7b07b7b012281f81f7b11230f0b22121dc2281f0e27b26c0001ff2b2b240001ff52f260f0cf541ef22022012302f16d1f02f30b0b02f4d27f17c1360df605f3750001ff7b21b0001ffd1fdd84f02f7b0001ff6af1b0c3c6f0f391df3076f012302fed02f1164d38f30f0bdd27f17c1dc05f76f7b281f2edb0f84f38f3c0001ff660df2c4f0c1bf0d81dfd40df338ff12df2d81df130fa2f302f7cdcf0f360df7c35f3650001ff81f1b0001ffa2feddd45f02faa0001ffffadf0c0c84f6dd291df02fe12dfc81df17f0b1ab3a0001ff3c0001ff0cc00001ff02f17f13a0001ff2f40001ff0cd40df1e16b130f10b5e16b0e181f7b22e16b16db0001ffb0f12b2bdaf1f6f117b2bd0ccaf3e1270df110e256fa71df 99))) (by decide +kernel)
def ZfI : List Zi := Zl Ze 256 9 (unB 59 0x1020705030446604160e0a06088cc20081c140c10799681038281820f3020b070503041e402040e1a06083c804081c380c10790081038284820f30207050309041e6040e0a062c083cc081c340c10647981038701820c8f30207050904191e402040a06080c3cc081c140c107af1 15)
def Zoy : List Nat := [1373,3319,15962689,16712257,2900112,3707,3323,2468,3644,2811,2178,454]
set_option maxHeartbeats 0 in
lemma Zoz : Zc Zf ZfI := capStepP Zoy (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 581 (unW 0x50f50f1b9226f0030f00b01b060dc0ab1e01b5c1b4e013f9e0c4f0c7341ef4e0a8f00a8f0ac02441ef0fde241efb7f13f30f0bb2f089f2dc2073f2213f213f0213f5cf0f0ab0c0c0e2670dfa8fa8facd40df2441ef1b11b21b626f1e00b0b4b1b7c019b04b7c1bd1f1b004b1241ef0f0f006af9bfe041efe60001ff9b00c0c00ac09641ef1b11b21b226f00b0b00b0b4b1b601ab04b7c1b61b004b1241ef1e0e041ef00c0c00ac09641effde241ef1c7edf30f0b1089f1dc100e106f1202117f9b003f20c20c0c0214c16641ef0e1c7edf1010b04b2e100ab13af1020e00e1017f007c0f341ef10e0ab10c0f60001ff01001004c16641ef01b1126f1010b01b1e1001b11b102001011241ef1045f00dd06af10e0e041ef10c0370001ff010101004c16641ef01b16126f11b010b01b0f2f0e1dc011006210011241ef11b084f001af0e0c141ef35f0e041ef10c03af011e024c16641ef01b226f1b0b1b370001ff10dc16a9df04641ef021e036f21e01241ef1b0e0c141efc141ef00e041ef0c2e04c06641ef4b4b1b26f30f0b1b2dc21b21b0d9f6c60f160f21e01241ef4b009bf9bf00e041ef0c4b3e04c06641ef1c7edf0b4b113af10e0f341ef7c0e011e00c01001b26f0b1b11b11b01241ef06afa2f0e011e00c001001b226f1b0b1b03f10dc11241ef0c141efd1f2e02000c01001b161b060dc06001bf2f1b2e0b8f8641ef1241ef00dd0e02b002b2e00b032f1e0e041ef00c3e04c06641ef1e0e041ef20e041ef0be041efe32df10dc17641efe041ef1e041efe041ef000c06641ef06641ef50f950f21013e0 74))) (by decide +kernel)
def ZfJ : List Zi := Zl Ze 256 9 (unB 65 0x600102050304060f5880810281820307a042008140c10183d0236040a06080c1e81020b050304060f4000810681820307a000408380c10183d0002040a12080c1e810205030904060f408102818b020307a000408140c109c3d0002040a0608421e8001020503042f0f40810281820307cc20408140c10183da5 15)
def ZoA : List Nat := [3709,2980,2811,2633,15705680,194,14634729,3766,1024,3707,1852,2404]
set_option maxHeartbeats 0 in
lemma ZoB : Zc Zf ZfJ := capStepP ZoA (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 551 (unW 0x145fc4f0d4f10c4f1dc10470001ff109e9df1b8ff641efe641ef9b4c0c4f0c4f1e0c4f0c4fa8f1041ef8cf0145fbd0d4f109cf1dc10ecf1096f10e056f7e0a8f1041ef8cf016bdd6bab4d0d4f9b04ba2f60ff60001ff004b9b043f06541ef2e04b04b0e0440df9b04ba8f1041ef8cf016b4d6babab0d4fab00bfa2f60f3af000bf80f80f0080f5e0a8fa8f00a8f1041ef8cf0fdd641efc641ef89f4ddc60d4fd1f16bd50001ff81f046b629f6cf4d6bf9b06ba60001ff6bb90001ff060001ff4a0001ff0ab027fa2f6b16ba8fa8fe52df0e13df0650001ff1041ef8cf1bd145f4bd4fd4f16b0f50001ffbb0bb0116b029fb9f0d4f0e016b6cf6b0a90001fff0f0d4fd4f00a2f06b16b090a8fd50001ffd4f018cf00101f3f1d4f160f0ab60d50001ffd4f011076f390001ff0d4fd4f0e01e60001ff0caff0f0d4fd4f00ab010f0f0a8f460001ffd4f018cf001016061dc003f1860001ff401105cf860001ff0e0d90001ffd1f013af005f36f0400bb401090a8fb52df1041ef00ee0001ff0410bbdc660001ff6a9df0b641ef040073f400f2f008bf43e044e0a8f1041ef8cf8cf4e04bbbdc460001ff60f472f0a641ef6c60f160f40043f03f4b03a0001ff40e00bf6e00bfa8f0bf1041ef8cf3e016b606b66b0dc06060f0f2f2e0c4f00f0f02fe00b0a5f00e3f3e04b96060dc06060f0f2f081f3e043fd1f4b3e0bdae00b0b00a5f00e3f002141ef0056060dc073f060f042e06c0e0dd4e096f3e0320df5e00b0a5f008cf0e02141ef08cf0bd9cf9dc5c96f90e4f6e0a8f1041ef8cf04b94bf2f4e0660bf660ff2f0bfdd5e0a8fbf31efbf31ef01041efa8f8cfa8fb30df00103f3e080f0f52df00 78))) (by decide +kernel)
def ZfK : List Zi := Zl Ze 256 9 (unB 64 0x4202c1c140c10820420081c340c108200042008140c188204082c140c101882000408340c101882000408380c10188200c40408140c10be00042008140c18be04082c140c1018be000408340c1018be000408380c1018be000408140c101911000408140c10190100042008140c183df00408140c10183d 15)
def ZoC : List Nat := [3709,2988,2811,2633,73,16180033,64,15705688,1024,1527,3774,2421]
set_option maxHeartbeats 0 in
lemma ZoD : Zc Zf ZfK := capStepP ZoC (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 536 (unW 0x80b1df72ffcfc6b7adf96fe3f9e01ef86b0600df02dfcfa2dfb8adf96fe3f9e01ef8c80df00f04c6b6fa2df52f0e5b1f0e06c24fb08dfa5fe3fe3f030508e01ef09e01ef0e3f0e3f08fa1df00ffdc00df72f0010001ff5b1fabf24fe3f96f1f0001ff77f09e01efe3f8900f0bdc00df6b406c4c6b910001fff6fb1f0024f6b18fc00dfe3fe3f096f196f0613df09e01efc00df9e01ef0e3f0e3f0805f00f0c00df4004c1b55b1f0024f18f59fe3fe3f010509e01efc00df9e01ef0e3f0e3f0470001ff9780df918fb401efa5f9f3ddf9010df0996f906c4c04c0ea2df52f40f40f024f24f96f024f0420df0024f8680dfb30001ff04c6b673f52f0e5b1f040f06cea2dfb08dfa5fbb4df0096f396f050620df0e08ea1dfa30001fffd820df72f05c5b1fabfe00001ffbb4df96f19f723df027f89a30001ff0bd820df6b406c4c6b610001fff6f40f40f096b18f820dfbb4df0096f196f0860001ff0d23df820df008580df462df0820df4004c1b5540f40f0010df18f59fbb4df0096f196f050c23df820df00960600600f2f063f63f81f0e06c04c01b0f0f0052f0040f40f63f007441ef00abf6441ef0e0a5f00e3fe3f63f0e0bd2e0a8f063f0e05441ef016b606b66b006001bf2f1b063f0e06c04c01b0a2f0052f0040f40f63f00b3cdf7441ef0e018f00a5f00e3fe3f63f5e062f063f010e024f000f04c9b6b73f4d6ab0634f52f0634f07c34f0ab663f63f40f0663f0170001ff06c07afca0001ffdd07af80ff0f0620df07af063f7af63f0762df0b73df0ab440df6440df60160001ff008cf063f0fdd641efc641ef0d4f11bd1bd10f50001ff141b11b63f6c4c4c104c1bf92df50f52f40f40f63f00f00f1010bd00fbd100f9100f63f00f63f5091bd8cf63f1 81))) (by decide +kernel)
def ZfL : List Zi := Zl Ze 256 9 (unB 59 0x1080205030621a04160a06080c4300408340c10188600810701820310c01020509040621a04160a06080c8f00450081c140c820091810382821051d020b070504208023a040e1a084100474081c3810828105838291021040102070d220420802040e1c440841004081c14a81082 15)
def ZoE : List Nat := [3644,2633,73,2988,1674,3707,15647427,324,2551,3319,15705688,1332]
set_option maxHeartbeats 0 in
lemma ZoF : Zc Zf ZfL := capStepP ZoE (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 419 (unW 0x8490df440001ff0a60001ff04c6b662b62b66060f06f40f43f3c2dfbf7df50a5fa5f32fe3fbd3bd032f032f0e087b1df440001ff960001fffd130df5c42fabf7d0001ffb35df11032f89440001ff0960001ff0bd130df6b953f4c6b73ff6f40f96babf1c2df032f130df32fe3fbd1bd032f130df32f0e08390df440001ff0d60001ff075f130df60f73f53f04c62d0001ff0130df40fb2fabf5032f130df32fe3fbd1bd032f320df32f0e03c977440001ff0c60001ff095c4cab2df2bbb9abf50a5fa5f32fbbbd1bd032f032f0bb086b1dfe30001ff3affd0e5cabf8b2dfb35df32f824c6b669df2d24f669df2d518f669df22b52b5a5f9e9df5b1f50553fe3f6c6cacac9e9df5ac5acace3f52ac090df2110001ff25424f024f6c18f9cf26c26c2a5f4c09b202d2d02b2e0e3f0082b1dfdcedf24f6c8bb1f2d50866b2bd24f6be3f6c18f6c06c8b44c6b2d2d02d2d0f6f96f00e3f08b8e80df2c0f24fe3f6c18f72f8b59f4c2d2d02d2dc0f2d06af9e9df0c0f0e3f08b4241ef1b1dffd24f8b206cb1fb7adf5b1fb1f04241ef9bd24f6b18f8b42b2df20053f6c6c06ca00dfb1fb1f6bb8adfb1fb8adfb1fb1f08bb1f96f00e3f08b4241efd80dfc0f24f18f53f8b59f2053f6c6c005b1fb8adfb8adfc0fb1fb8adfb1fb1f0f8bdfb1f9e9df0c0f0e3f08b3c25341ef2224f24f26f18f2b2df202a5f524f6c6cb8f202d2d02b421e0e3f1e0 65))) (by decide +kernel)
def ZfM : List Zi := Zl Ze 256 9 (unB 59 0x1020e03041906802040a1208320d0042008140c541a81058281820a83401020d03041506802041c06082a0d00408142410541a81058281821a83401080205030627a04160a06080c4f00408340c10189e00810701820313c0102050904062786202040a0608430046c08140c1086 15)
def ZoG : List Nat := [2208,3766,3707,333,15705681,3709,1024,2633,64,3323,2811,1852]
set_option maxHeartbeats 0 in
lemma ZoH : Zc Zf ZfM := capStepP ZoG (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 422 (unW 0x8177042df000f06b6b16b60f10b8f107d2df140f5011e059f003c177f32df000f0673f10dc1e6fb8f10652f070001ff50e05e2df1e08c90df7700f04c6b43f6652f543f0d2df5060f540f8eddf43fe6f669df5c4f3e043f008bb1df700ffdf30df65110897700f050f50fbd50ff30df6b981fe6f4c6b43f1d2df0f6f40fbd1bd0f30df0e06b0f30df008b90df7700f075ff30df60f581f04c0d2df50540fc4f1c4f051e059f003c97700f050f9dc550fe6f4c43f5052f5c4f1c4f0e051e08ab1df7600001ff00ffd5c5cfc2df8990df77e40001ff0a50001ff04c6b6b66b6b66b52f643f660f6c2df40f43fe6fb3cdf30b08df43f0be3f543f043f1e088b1df7e40001ffecffd6b103fb8f5c5cb3cdfabfb20001ff123df7cf08177e40001ff0ecf016b4b16b03f10e6f4c4c06b030001fff6f40fb3cdf1018f1e3f913df010e08177e40001ff0a50001ff06b6b16b60f104c4cc4f9d0001ff140fb3cdf1018f59fe3f5010e03c177e40001ff0b50001ff0642f10dc1e6f4c4cc4f6c2df52fbbb3cdf1018f0bbb50e0bb0760001ff9590df91e7441ef4b4b54b4bbd0b90bf3ddf9dcb2fe3f9dbcdf981fe6f4c04c043fab4b52f40fbd0e0b541efb541ef1e6441ef56b76fdfabf1c2df0b50bf39dfabf5abf60f5e3fdb8dfabfe6f4c50bf7df5abf052f40fbd18f59f18f 62))) (by decide +kernel)
def ZfN : List Zi := Zl Ze 256 9 (unB 59 0x1020537090406802040ad412080d4082c140c24101a00810681848203401020e030904068023a040a2c080d00408148858101a0081029b8b02035020b0503160406802041a062c080d00408380c58101a81058281a08203401080205031906a04160a0608320d00408340c10641a 15)
def ZoI : List Nat := [3766,462,1503,2633,1024,15705681,2208,3709,2941,1852,3707,3323]
set_option maxHeartbeats 0 in
lemma ZoJ : Zc Zf ZfN := capStepP ZoI (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 451 (unW 0x3cbb9141ef9141ef7700f0bbb20001ff0bb0bb00d00d50f404c933df2b02b2b040bb4df03cbb032dfbb7700fbbbbb20001ff1bb5bb00d10d50f404c833df2b0e4040bbbb0e402a0df0c1df7700ffd1d3edf72f04c60001ff04060001ff52b753df0b1a0df11e700fbbbd1d3edf1072fe40001ff81f41150f760001ff50f4114c0fc0001fff6f110001ff2b2b4653df451f000b1bb0b0b4bb03c11e700f472dfc0f16a9df1072f581f411c0f5c0f4114cc0f5c0f152b2b41f0001ff450c0f0b960001ff0b0b4bf2df080a0df7700f0698f72ffd2dfe6f08f8df72f572f60f404c02b6eddf57eddf72f2b4000bfefdf0b0b72f0b0b04241eff90df7700f06560e6f0d60f4055b1f400e0b01541efbb9141ef9141ef7700f0bb920001ffbb0e6f0d60f404c333df2b02b400ebb4df08fb1df7700ffdc40df72f0104ecf55f0001ff0b8bb1e700fbbbdc40df6b472fe20001ff0e6f1144c40df14c6b3d0001fff6fb00001ff2b353df451f06b0bc40dfbb0bbb0b0b08e90df1e700f372df75fc40df60f472f50c40df60f160f4320df14cecf1e52b6f0001ff45050b560001ff0b7f2df0b0b08eb1df7700ffd5c72fc20001ffecf5153df8d90df77342df000f016b6b66b6b66b2b9b2bc0f6c0f60f6d2df2b78fe6f543f4e00b0b4b0b008cb1df7242df00ffd6b103fb8f730001ff9b223df9b08177142df000f016b16b03f1081fe6fb8f10d30001ff12bb13df011e06b0b10b00 67))) (by decide +kernel)
def ZfO : List Zi := Zl Ze 256 9 (unB 51 0x1020563030406a040b3406080d408161c0c101a008102aa82034010205890406802040b0c080d474081424101a8f81028482035080205090406a36040a12080d4082c1424101a008106848203401020e090406a040a4412080d408145c24101a 15)
def ZoK : List Nat := [3766,3707,2633,2811,333,332,15705681,3323,1024,1852,3709,2980]
set_option maxHeartbeats 0 in
lemma ZoL : Zc Zf ZfO := capStepP ZoK (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 525 (unW 0x3cbb232dfbb7700f066bb0dcc20001ff5bb00d00d0bbbb001bb04c4cc4fc43df2b4bb0040f2e08bb332dfbb7700f0bbdcc20001ff1bb0e00d00d60f4004cb43df2b440040fdc8df01d9df08bb432dfbb7700f04bbbdcc20001ff60f160fbb00d00d60fbb0e04c43fa43df4b2b4bb0040f0e03c17700fe72df2e1dc0e160f0e144114c11943df5512b10e4115911443c17700f611011dc0119e9df0e144014c109b5002b04401050e0403c17700fc72df11011dc01196f0e144014c10843df5002b04401050e0403caa0df7700f00e4f72fbe2df01008f8df572f472f04c40f40f00572f2b40e072f03c9a0df7700f700001ff1f0f4d320001ff015150f598f0e44c743df550550f2b445050f43c8a0df7700f800001ff15cf0f54d390001ff01514b5544b56d2df43f5053554b3c7a0df7700fa00001ff15c4d54dc7f01510bf5540bf4c430df550502b518fabf5059f18f6a0df161c1df7700fa00001fffd119cf1dc100e10af0a0001ff44c110001ff65d0001ff720001ffdd4d502b8f0001ff950001ff03f1f2df05a0df17700fd00001ffbd114b0e1caf4114c1310001ff17d0001ffd20001ff9f6f116d0001ff8bf41c50001ff12f0001ff90e1bb43c17700f672df2e1540e14c117c550e1b33df54115650001ff59f113e2df43c4a0df7700f0abdc505e2df0500d00d405b1f5b1f835dfb1f4b1fb1f003c3a0df7700ff00001ff6dc5105f5500d10d4055d2df551e400 67))) (by decide +kernel)
def ZfP : List Zi := Zl Ze 256 9 (unB 59 0x11b02620304068023a041c06080d0042008380c101a008d8107018203401020b0e03040680204162406080d4082c14880c101a00810691018203401020e22030406802040a5406080d0040815200c101a8105829b818203401020d37030406802041c6e06080d0040815a80c101a 15)
def ZoM : List Nat := [3707,3766,2633,462,15705681,1503,1024,2811,3709,1852,2980,3323]
set_option maxHeartbeats 0 in
lemma ZoN : Zc Zf ZfP := capStepP ZoM (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 502 (unW 0x83b0df7700f382df16b66bf03df230df0bf560f5050bf230df4c630df5505052babf5018f82b0df7700f00b03df81fc9f60f572f5004c02b2b0581f52b2b000b0b00b0b81f0b0b081b0df7700f282df16b7c6b0b0001ff34f60f504534f5d1f0d2df5053550b0b00b80b0df7700f182df16bab6bacf230df60f5045230df4c530df5505052babf5018f8168c1df7700f082dffd5e16b181f0414c6b66d0001ff720001ff4d6d0001ff5012b6b73f0b903df00b8166c1df7700f520001fffd116b181fc9f000001ff14c6b66d0001ff820001ff7c3d0001ff8b0001ffb40001ff12b6b42f0bfc0001ff5b2df10b85c1df700ffdc9fdd81f0cf2df0d4ed5b1f0b8fa0df7700f0bd4bc9f05c7c00b9f00d10d6be4fed2df051f6b51fc9fb1f006b0bc9f0b0b08ea0df7700f0c9f0ef2df0500d10d60f5500e5b1f000e0b03cda0df6522df7700f0ab5cab0dcab5caf00d00d0a2f19f0015e2df0b8f9b09b2b49b002b2b000b000b0b08ca0df7700f075f6dc5c4f1c4fcf2df00d00d60f50e04c43f502b45002b00b00b0b00b84c1dfe441ef700ffdc9fa20001ff81f0bb0d47d0001ff77f2b2bbb4df8bbe441efe441ef7700f0bd4bc9f0a20001ffbb00bb00d10d6bbbbb04c6bf43dff6f02b2b02b2b06be3fc9fbb4df008ba0dfe441efe441ef7700f0c9f0ab029f00d10d60fa2fe00001ff04ce43dfc9f02b2b02b2b0e3fbb4df003cbb132dfbb7700f0bbdce20001ff005bb00d00d96f44001404cd43df2b44002b2b1e0400 69))) (by decide +kernel)
def ZfQ : List Zi := Zl Ze 256 9 (unB 59 0x102990503040680204a60a06080d004202c140c101a008d858281820343c020b05030406a3a04160a06080d534082c140c101a84010582818203514020b05030406a3604160a06080d4e4082c140c101a008e810681820340108020d03040680236041a06080d004082c340c101a 15)
def ZoO : List Nat := [3707,3766,2633,2980,15705681,332,1373,2186,1674,3323,3709,2811]
set_option maxHeartbeats 0 in
lemma ZoP : Zc Zf ZfQ := capStepP ZoO (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 381 (unW 0x817700fa82dffd1c4fc4f0c4f1c4f1dc101e153f044c9b559b5502b40f50b50b0b0816ca1df7700f982dffd1bdbd0bd189f1dc101e153f044c6cc0001ff530001ff9bcc0001ff502b40f0b423df0b38f0b0b0a5f0b88b0dfa2fdc1df7700f882df189f56fdced4bb9f76f53f4b384fed43fe90001ff0ed3ed0b2df4b87b0dfa2fcc1df7700f782df189f4ddc45f0bfb9f000001ff53f0bf4c02f02fedc63df02b40f01eb7fc641efc641ef89f1619dffd1fd1bbd1bd1dcedffd60f1b4c8af58affd669df5c4f1b2b40f0b8af0b0bfdbd1b83d1df700fdcedf1c9f72f440ff63df50b8e441ef2d1df700ffd53f1c9f53fbd2df40fe63df77f81d1df700f8af15b0001ff34f2d2df500b80d1df700ffded16b0001ffedfc2df8fc1df700f8af1acf230df02f02f5abf8910001ffec1df700ffd02f1910001ff38fb63df38f8b2df86b0df7700f001b0001ffbd010150fc9f35f72ffd2df004c40f40f00a63dff6f40f000b0b00bc9f085b0df7700f682df1f0fbdba0001ff51f151f14b34f56f044b3d1f43f8bf051f351ffa2df0b0b4b34f84b0df7700f582df14dbdba0001ff230df1230df10bf230df7a0001ff040bf4c730df730df51f0730df0f6f40fabf1c2df0230df816ac1df7700f482dffd6e153f044c62d0001ffb20001ff4d2d0001ff51f0f6f40f03f0b33f01 62))) (by decide +kernel)
def ZfR : List Zi := Zl Ze 256 9 (unB 64 0x42008140c581a02f80408140c101900047c08140c101a00048c08140c101ac4042008140c101a0004b408140c101a00044c08140c101ac4046c08140c101a0005d008140c101a0004e408140c101a0004f408140c101a046cf408140c101a0004d808140c101a0005cc08140c101a0004092c140c101a 15)
def ZoQ : List Nat := [3766,3707,332,2811,333,15705681,2633,2980,3323,2186,3709,1292]
set_option maxHeartbeats 0 in
lemma ZoR : Zc Zf ZfR := capStepP ZoQ (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 505 (unW 0x8cc0df1e77aff82df4c43f43f1b61b62b52b43f73f5540df5b1f540f6eddf506c60f360f5050bf43f860001ff050001ff00a8f0a8f01b111041ef0e01b0100108cf1e01b11b2e047f047f04c4cc4f00b73df0e02b040fee03c5c0df7700fe82df1b11b01bf0f1bd13df015150f560f4014198f0e44c1b9b550550f2b40f41b5050f45c4c0df6441df7700f05419cff3f01d1f0caf0c5f0176f00e2df04c09bab0070f2b40f2e0c30001ff2c0df700f138fdd523df34f1550043fb3cdf4b81c0df7700f01b11b9b1bd1f1bb13df01504b51b51b004bb8f5c4f80f500502b40fbd004b80c0df6f41df7700fd82df50189fe4f01d1f14af5c940001ff504b8f359b9b509b2b40fa23df38f0f30001ffeb0df700f138fdd423df230df154c3b401ef76fdf8db0df7700f01b11b7cf1ba2f1b913df01500bf51b51b000bf4c4cc4f80f500502b40fbd0e08cb0df6861df7700fc82df07cfbd0189ff3f01dd14af1f2df044c9b38f50773df2b40ff3f590001ffa20dfda2df8bb0dfaba61df7700fb82df50189ff3f01dd15cf5c0f2df5044c4c59bdc0001ff507cf2b40f923df38f08b61df700f502f013df230df5b8f7cf518fabf8ab0df7700f01b11ba2f1bf3f1b613df015078f540e04c80f500502b0e078f89b0df7700f01b11bd1f1bf3f1b513df01501ffdf540e04c80f500502b40f0e08166a1df7700f0fd160f60f160f160f153f153f011010e04c6609b373df002b40f0e0 67))) (by decide +kernel)
def ZfS : List Zi := Zl Ze 256 9 (unB 51 0x11402050306a1026040a060d004202c140c1a840105828183514020b05030680210041a060d0042008980c1a0084010701834010205170306802040a66060d4200814dc0c1a0084010284834010205170906a10040a06120d42008140d241a 15)
def ZoS : List Nat := [3766,2633,3707,1373,2421,64,15647427,2811,3259,2980,2438,3709]
set_option maxHeartbeats 0 in
lemma ZoT : Zc Zf ZfS := capStepP ZoS (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 593 (unW 0x8dd0df47f47f7afd92df4c59b669df553f38f80f553f53e4f352f59b35a90001ff33bf0001ff540f1e577f5384f50b0c2df77f377f58a00001ff6151df47f47f7afc92dfb8f355c5f502fdd02f6bd1f6b52f9b034fab3b90001ff5cd40001ff540f055c973df00b8ad0df7cad1df7afb92df4c3f0f37c352fedf3f3f5fcaf3335fab40fed740001fffb0001ff5e0001fff5f33ac2dfb63df6b2dff5f3053dfca2df89d0df47f47f7c9d1df7afa92df4c8af357c52fddf5f64d3034fcaf3350001ff40fdb0001ff3f0001ff0502f0b0bfb2df773df088d0df47f47f7c8d1df7af992df4cfd3502fed02f53f7c52ff0fdc53f653f77f7ccaf3550001ff40f81f53f77f5c63df0b0b53f38f7b2df87d0df47f47f7af892df4c36b6bd3609ff6f51f34f334f34f36b3f3fab40f51fa40001ff9b0001ff8e0001ff34f336b84f730df0beb2df34f34f3f43dfba2df86d0df47f47f7af792df4c59b1b564a0001ff1b334f35530df337f0001ff540f1e534f77f5384f50bdb2df77f377f585d0df47f47f7af692df4c561b56f90001ff1b334f3336f540f0e59e0001ff534f34f5384f50b0b6bb2df34f3e43df53c4d0df47f47f7af592df1b553f61b0640553df44c51b9b9b553f552f00d48e9df04400e40040f0448d1b050b1e04083d0df47f47f7af492df1b553f60640253df44c59b80f553f552f00d4044040040f04bb050b2e082d0df47f47f7af04c1b6652f77fab01bab1b40f040f77f056f00d00df0f40f77f333df0e3fe3f1c5dfbb4df00cf31ef0d0df47f47f777af392df4c55cab1b56ab1b36352f563506f3743df1e5540df531b35f50b200001ff540df3833df53cfc0df47f47f777af292df1b553f61b4644644c51b370001ff743df553f552f40d4e48d1bbb50bbb2e4cf31efec0df47f47f777af192df4c51b61b73f52f556a9df30b1f540f0e5540df59b2e5051b0bc60001ff5d43df08dc0df47f47f7af092df4c1b6433df52f0e5b1f5056c60f360f0e5050b77f77f0 91))) (by decide +kernel)
def ZfT : List Zi := Zl Ze 256 9 (unB 59 0x1020b0705090415802040e1a12082b004081c382410568103868184820ac01140207050335a28040e0a06086b4202c1c140c10d60081038681821ac0102070e030435802040e2406086b004081c142410d61e00840102818348a0108020503068620210040a060d004742008140c1a 15)
def ZoU : List Nat := [3323,3709,2468,194,333,2633,15705681,3707,3254,1024,2404,2550]
set_option maxHeartbeats 0 in
lemma ZoV : Zc Zf ZfT := capStepP ZoU (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 411 (unW 0x6e0df0e1dff4f7fdb2ffc51105e0df9cbcb7750f50fbd030f50fb2fb2f50f069f7f9650001ffbd1bd219b2f1da3df43cb2fcbcb7775f75f1b1b30f1bb2f59f5b2f1bfc55f7f0e5c4f1c4f21b2f41544e0dff4f77fdd3edf72f50f530001ffbd8b42d0001ff0820741ef0741ef1e4441ef6b669df2d669df2de73df30f669df0e28e9df2ac22acac58f4f7a00001ff6bfd002669dffc2df8700001ff4541ef7852dfd73dffc7f0001ff82cbcb776050f50f96b30f50f226b281f6b2d02d0e040e082cbcb776075f75f1b1b30f1b259f60f281f01b2d2d02d06af0040e082cbcb77552df275f75fb0f6b30f26b281f26b2d2dd73df2d9f0001ff21221223c2cbcb77530001ff050f50f1b1b30f1b2dc250f1b2d02d021e020cf31ef3777aff92df551b58af35034f531bbd3bd5c0f5c0f0450001ff5560f1b51b43f50bd1bc0fe441efe441ef83777af002b2b77f60f6b060473df60f6b36b034f0060f6b36b3c0f3c0f6a9df3043f0096f60fc0f020001ff3fd0df3777afe92df56f0f563dafbd3034f339cf33c0f3c0f0843df3596f343fb3cdf30c0f590001ff3ea2df8ed0df777af01b01b84f6b051bdd1ba63df034f005c0f5c0f60f556eddf5001b00c0f0 56))) (by decide +kernel)
def ZfU : List Zi := Zl Ze 256 9 (unB 59 0x108020726031580210040e1c062b004081c145c0c560081038299818ac01080207050915802040e0a2e122b44c081c140c10568405838281820ac0108070d030415a10040e1a06082b004201c380c105600810382aa820ac01020705890415802040e0bcc082b004201c14241056 15)
def ZoW : List Nat := [333,3707,3254,2633,15705681,2468,3323,3709,64,1397,1024,3070]
set_option maxHeartbeats 0 in
lemma ZoX : Zc Zf ZfU := capStepP ZoW (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 394 (unW 0x79f79fcbcb2541ef2541ef4c6bfcf7f543fb0ffc5fc60f540ffcb0fac2d2db0f6af2d9bf2d79f79fcbcb2541ef2541ef4c6b5fcf7f5fc0b0f59f60f540fd7adffcb0fac2d2db0f6af2d9bf2d3c9e0dfcbcb77654c1b5f7f052f0d9e9df550040f5ac0ac00acac400c541efc541efcbcb77b0f54c1b0f7f052f0d60f540fac9bf9bf019bdf9bf9bf079f79fcbcb2541ef2541ef4c5fcf7f543f483df52f5fc5fc5fcac2d2d550df6af2dac2d3c8e0dfcbcb7766f54c1b5f7f552f0d500ac2acbb4acac4408351dff4f7fd06bb0f5b8f556b5081e1df4541ef7350dffc68af5058f58f1741ef1741ef7750f6b6b30f050f51f350df6b981ffcfc6b43f43f0fcfc4b4bbd0c0f4b4bc0f78f4b8f4f76bbd0b0f350df6b1d2dfbd87e0df1741ef1741ef7775f6b30f0350df59f60f581f05fcfc1bfc0d2df005fcd7adffcc0f0c0f05c0fc0f03c9cbcb7750f30f9dc560f050f4c1b55f7f552f5121941543c9cbcb7750f30f9dc59e9df050f4c1b50f7f052f512e0503c9cbcb7750f30f9dc59e9df050f4c1b50f7f052f512e05058f58f1741ef1741ef7750f530f09dc550ffcfc1b43f43f0fcfc4b0c0f4b4bc0f78f4b 54))) (by decide +kernel)
def ZfV : List Zi := Zl Ze 256 9 (unB 59 0x12d020705090419804160e0a120833000081c342410668103828b84820cc02070d0309041980210040e0a069d4082c1c140c113a0081038681822740102070e03044e802040e0a12089d004081c1424139e008a010382818ad081302070503158021004200a062b00420081c340c56 15)
def ZoY : List Nat := [333,3124,2988,2633,15705681,324,2811,3707,3323,3709,1024,1397]
set_option maxHeartbeats 0 in
lemma ZoZ : Zc Zf ZfV := capStepP ZoY (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 445 (unW 0x3cf4f7942df1b22d83df1b8f2d03c2cbcb77842df230f26f1bdc11b0e1201b27cdf08f2d2d093df669df251b2d4d2df2b28af52e50df221b19cf2cbcb777c442df104b2e1062127cdf008f112de83df02d03d2df0110d1f5c0bdecf0010110fa3df203cf4f7642dfc83df01b008f55d2df00cbcb1e7542df04b1102006a8df008f1f0f6bc7edf6b08f008f6b2d2d0140f40f00d7edf206bbd01d3edf0e08b206b79f79fcbcb2541ef2541ef4c6bfcf7f043fb83df2b52bffadf560f50fc6c08fac2d2dfc0fc2d06af2d9bf2d83e1dff4fe441effd8bfc596f25089cbcbe441efe441efbd6b50f8b8b6b96c08f4c6bb83dff7f0f6f096f196f040e08b0e087ccbcbe441efe441ef8b59f60f56c6a01ef008f4c1b5f7f0501040e040e03c9cbcb779dc56c08f4c1b5f7f02b51042e0503c9cbcb779dc56c08f4c1b5f7f02b51042e0508ae0dfcbcb4441ef4441ef4c6b0e43f0f7f530fb0f2b52bdc59e9df540f81f6c08fac2acb0f5acac579f79ff4f2541efb8f43ffc43ffc6b2bb0ffc5ac2dac2d79f79fcbcb2541ef2541ef4c6b43ffcfc43fc5f2b52bffadffc5fc60f540fd7adffc08fac2d2d06af2d9bf2d79f79fcbcb2541ef2541ef4c6b43f43fbdfc6bf7fabfc43ff6fb0f43ffcb0ffcb0f6b483df40fd7adffc6c08facacbd2d2db0fb0f2d9bf2d 61))) (by decide +kernel)
def ZfW : List Zi := Zl Ze 256 9 (unB 59 0x1080b0705034104802040e2406820900420081c140efe008a010382818cc01020705170319802040e0a2e123347c081c140c10668405838281820cd0802070d030419a5a040e1a0608334b4081e5c0c10668401038701820cd2d02070e030419a3e040e0a120833420081c14241066 15)
def Zpa : List Nat := [1373,3124,3707,1821,15705681,2811,2468,3323,194,1284,3319,2178]
set_option maxHeartbeats 0 in
lemma Zpb : Zc Zf ZfW := capStepP Zpa (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 320 (unW 0x87e1df4541ef77fd53f9e0001ff13f72f7eddf13f43f710001ffb7adfac82cbcb1e775f75fbd13f30f0b91f91f213f213f72f7b81fd9f212214c4c13f893dfad2df27bacaccb0001ff279f79fcbcb2541ef2541efb8f11b1bfc26f000b0b4b1b352f5ffadf591f1b51b2bfcacacc4ffc0fc0b00b2d9bf830741ef0741ef1e1441efb8f0669df669dfc7edf9b0b669df0e391f669df3669dfac2ac33acac53c2cbcb77c141efc141ef1bd7edf26f1b0b1bd7edf2d7edf291fb8f08e9df1b08e9df1b21b2002ac0ac00acac4003c2cbcb77c141efc141ef1b226f1b0b1b60e291fb8f151b293df200ac2ac24acac4403cf4f7252df1b020b0b193df11b198fb8f5050f48310001ff4541ef7152dffd53f093df39d2df08f4f7052df100b16221efe83dfb021effc8d2df08f4f7f42df10b0b16221efd83dfb8f08f4f761b0b0b1bb8f08f4f7d42df1b00b1b669dffc7d2df08f4f761b0b0b1bb8f03cf4f7b42df1b020b0bf83df198fb8f5050f43cf4f7a42df1b2ab00be83df1669dffc6d2df0 48))) (by decide +kernel)
def ZfX : List Zi := Zl Ze 256 9 (unB 59 0x1020726034904802040e0a0674088048c081c145812008e8103868b024011d02070e1604a04160e0a442c09004081c3488581200810387110b024010207052a1604a10160e0a062c090040b00140c581200810802818b0250802070d031604802100e1c062c0900534081c150412 15)
def Zpc : List Nat := [1373,3124,2633,1951,2988,15705681,1024,2144,3323,3319,1462,3707]
set_option maxHeartbeats 0 in
lemma Zpd : Zc Zf ZfX := capStepP Zpc (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 510 (unW 0x82cbcb1e74b30f0b24b491f572f578f6c21578f578f510214b0e504bbb820bbdf4430f40b448684dc403f491f0e43c43c472f36f81f0e46c446c48424ba8f4bbb460370001ff454f4462f62f6449e9dfbb24b1a0001fff73df41e2df0e42a3df4420bb030001ff2641df2cbcb7798f98f598f98f406c30f0b9cf26c26cdc291f1e20e0acac57eddf0e2df085f0dfcbcb776b298f98fbd72f6b0b0b6ccf9df0b0b72f6c8b6c98f72f8b72f91f91f0e408b6b8b7eddf72ffd2dff6f084f0dfcbcb772572f0b0b6ccf9df0b0b72f8b91f408b5572f504241ef9e1dff4f7fd8b272f06c4acb1fb1f4241ef3f0dfcbcb774b4bbd6b30f0b4b8b91f91f4a93df28b72f8b4b6c6c8b6c4408bac6b4b0eb1fed2df8bb1fb1f04241ef2f0dfcbcb7775f30f0b8b91f1b21b72f506c6c55408bac50eb1f50eb1f03c2cbcb5341ef2774b4b1b226f1b30f0b1ba93df22dc291f4b54b6c6c21b21b0022acac51b4b0e2bdd2df2bacac42b2b088e1df4541ef77b50df72f7eddfdcedf04b43f6fc8bb00f01e74b0bf0bbbdc591f572f006c6c151e02bacac4bf7f052f40f40f0acac008bbcbcb1e74b0bf0bbbdc591f572f0e06c351e04b1e08f4f776b4bbb0b2b50df6221ef8b7eddf3fc133df2d81f0df1741ef1741ef1e775f6b30f5b50dff6edf572f506cb50dfc0f5c0f0a50dfc0fac5d0001ff540df5fc5fcc0ffcfc082e441efe441efcbcb776a9df298f98f6a9df81f81f46a9df6c30f0b6a9df26c26cdc291f006a9df57eddfbd2dfac0 69))) (by decide +kernel)
def ZfY : List Zi := Zl Ze 256 9 (unB 59 0x10207052a0904a040e0a2e541209004081c156c241200810382a4048240102070564090480002040a761209000040814c024120081028b980482413020705030904a10160e0a0612090040840140c2412840103868184825080b070503490480204200a069209420081c340d2412 15)
def Zpe : List Nat := [3644,1113,1024,3771,324,3673,15705681,3071,3319,3323,1332,16179777]
set_option maxHeartbeats 0 in
lemma Zpf : Zc Zf ZfY := capStepP Zpe (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 420 (unW 0x3c2cbcb822df2226f0bfa3df0e2a5f52100163f263f0063f55e2df4063f03cf4f722dff3f5ae0001ffa33df223cef0dfcbcb13f0bda3df5a5f124510b00b0163f563f0063f54063f03cdf0dfcbcb75f13f30f0bca3dfdc5a5f1210b00b0163f63f56cd9f6ce6f6c63f63f56c6c4554063f6c3ccf0dfcbcb75f13f30f0bba3dfdc5a5f1210b00b0163f63f56cd9f6ce6f6c63f63f56c6c4554063f6c3cbf0dfc341efc341ef513f7b06409a3df49050b0a5fa5f32f0063f46c4e6f06c463f46c05051e01063f46c03caf0df00f932df513f606406a3df49050b0a5fa5f32f0063f46c4e6f06c463f46c05051e01063f46c03c9f0df00f832df13f65529f55040ba5fa5f32f63f4063f63f0293df53e403c2cbcb13f0b25a5f6a9df200e535250206b56bc7edf6b89f6b1e56b8f0dfce1df4541effd13fc0fd3edf72f4bed4bfcfc733dffcfc3cbbcbcb13f0bbb5a5f6a9df0e051e0556e07f0dff4f213fbb0b1c0fd3edf8b44b51f44b2dfc633df2d2d8be1df4541effd6bc0f6b13f72f6c96f6b4bfcfc6fcfc8bbcbcb6b0bbb5a5f6c6c60f506c06ce6f6c60f360f55e06c008f4f6b6bbb0b2c0f6b51f6c96f4b2dfc433df2d2d 55))) (by decide +kernel)
def ZfZ : List Zi := Zl Ze 256 9 (unB 59 0x102100509048021004200a120900474081c342412008f81038684824010802070d09048023e040f82120900420081c982412008e81038704824011f02070e090480210040e1c1209004081c34882412008103871104825020b0705170904802040e1a2e1209004081c385c2412 15)
def Zpg : List Nat := [1373,3124,2633,15705681,2811,1951,3707,3319,1154,1332,3771,73]
set_option maxHeartbeats 0 in
lemma Zph : Zc Zf ZfZ := capStepP Zpg (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 533 (unW 0x3c601dfcbcb775f0f24f30500d1f3dc00b3df391f0056c524fbb6c0e6f055052b002b2b10e056c03c501dfcbcb7755cab5a2f24f4bab04b3df534b591f56c6c56c6c4b24f6ce6ffc50430df430df56c401df7bcbcb77d3edf1bd2bd24f0148b18b150f8b91f91f4424f08b08b2b2b90e2bbe2dff6f0301df90fcbcb77bd1bd2bd224f41450f90f190f150f90f91f91f498f4424f490f550001ffab3df2b2b92b2b50f2b2bae2dff6f4201df3cbcb7715c3abbd324f316f2f34b31314b391f91f3ca0001ff6c6c46c6c4b24f6ce6ff3ffc4c0001ff97d0001ff39e2df36c3c90fcbcb7712224f1450f90f50f491f98f4424f490f52b2b52b2b50f2b2b543c3cbcb771635324f15f0001ff534b34b591f56c6c56c6c4b24f6c3fc55e00001ff356c3c7bcbcb771224f148b91f424f08b52b2b50e2b503c90fcbcb7712224f14490f91f0e424f490f52b2b52b2b52b2b543c3cbcb771635324f12f0001ff50e391f56c6c46c6c524f6c3fc55e33df356c101df7bcbcb77bd24f04b8b91f91f417c28b8b53fab53f1aa3df48b8b1424f08b00eb1f7e2df8b03c7bcbcb7724f8b91f12553f553f19a3df4551424f08b0eb1f50001dfde1dff4f7fd24f8d2b90001ff52be0001ff422d33df2ff0df8dcbcb77bd24f44b8d91f91f4162470001ff17f4d1ab429f8d1424f48dd1f2e4f7c0001ff6d0001ff48c8d0e43c8dcbcb7724f8d91f12551be0001ff4551424f48d25b33df4550e4 67))) (by decide +kernel)
def Zga : List Zi := Zl Ze 256 9 (unB 59 0x10802070555048027e040e0a12090048c081c1424128f9181038284824012d020705090480228040e0a12090044c081c1424128409810382848240813020705090480026040e0a12090047c2c1c1424120084058382848251f020b07050904a1004160e0a1209450082c1c142412 15)
def Zpi : List Nat := [3644,201,3707,1821,2633,15705681,2811,2468,3323,3771,1414,3319]
set_option maxHeartbeats 0 in
lemma Zpj : Zc Zf Zga := capStepP Zpi (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 434 (unW 0x3c3cbcb7716351b31b1cf0001ff534b1b341514b5a5f60f5544b1bfc55943df353c011dfcbcb7717d251bab1b1d1f504b1b3f0001ff01514b5a5f4b54b577f1bfc550f743df540df55640001ff2841df2cbcb775410109cf201212a5f20e0500e2b4f2df0840001ffbaff4f752290f98f0e2b3c3cbcb771b11be50df351b8af3526f1b104b1bbd3bd01514b5a5f544bc4f1b52b2b02b2b02b2b51bf3cbcb771e50df35c4f51c4f16f0001ff50c4f301515a5f54669df355643df30e5530001ff3751df2cbcb775251331038b3df3301313a5f2452500e2b3f2df730001ff651dff4f75ab3d1f4f0001ff33fc543df3c551dfcbcb771b7c5f3f5e50df1b4b5ab531bfe0001ff4b5a5f0e54b1bfc55443dfe50df53c451dfcbcb771b5231b25e50df1b26351b3df3a5f337d20e5352551b252b552b2b2f2dfe50df5355b01df23f1df22741ef2741ef77fd15230f50f9cf253f253f50f2a5f98f240e23c3df2b50f2b2bee2df2a01df34dee1df1741ef1741ef7714d330f03f4b9cf353f353f4b3a5f3b0001ff4bdc0001ff06d0001ff3de2df901df1f1dff4f7151290f240e2b801df0f1dff4f728afbf0001ff133fc243df701dffe1dff4f72fd3af0001ff153f322143df 57))) (by decide +kernel)
def Zgb : List Zi := Zl Ze 256 9 (unB 59 0x102070e330304802040e0bd206094082c1c15980c1200810382f4018240102070d480304802040e1c900609004081c15900c1200810382de818243c0102053b030480204160a760609000040834ec0c12000081071d818240001020530030480002040ab20609460081c14700c11 15)
def Zpk : List Nat := [1373,3124,324,3707,1024,3771,15705681,2698,2468,3673,3319,3323]
set_option maxHeartbeats 0 in
lemma Zpl : Zc Zf Zgb := capStepP Zpk (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 567 (unW 0x8811dfcbcb77c0f1b30f0b1b960df91f12c0f5c0f517f0001ff05514c0f960df049bfc0f5253df4519bdf482cbcb6b0001ff2774b4b1b1b30f0b1b2dc291f60f160f24b04b2e01b21b78f009e9df4b0e087f1dff4f7fdd1f13f3527f0001ff13f2153df82cbcbe22df2774b4b1b1b30f0b1b2dc291f4b04b210011b21b81f0454b9b408711dfcbcb7775f6b30f0b8b8b91f91f8b1210b00b8b1ca3df00451fdf2dff6f4086cbcb7775f1b30f0b1b8b91f1210b00b41508b045519bdf408511dfcbcb7775f1b30f0b1bb0fdc591f0210b00b01581f04554082cbcbf22df27775f75f1b1b30f0b1b2dc291f10011b21b81f0413fedcf2df403c9e341ef977fd9508b58b1b94bc0f5c0f50b0b01bc0f0b0b4b32f045460f550f4b501b4b50f187bf30001ff7be341ef732df77fd9589f7bdc7b08b7b8b6bc7adf0b88f032f13f7b13f81f0413fed5018411dfe341ef632df774b97b4b0e8b96b0c7adf88f0b07621ef8b32f8b00aa3df481f040400904b51f0f6f8b0010e08311dfe341ef532df77c0f57b1b0e8b88f1b0c7adf50b032f8b009a3df481f048b040050c0f5019bdf50010e08211df00f0774b56b61b060dc0cc3df001b0c0f00b032f0060f04081f4e01b04b6e08111dfe341ef0774b561b060dc03b0001ff0e0c0f00b032f0e04081f5e04b6e062f860f160f80bbdf60f62f02030f0b60f8180541ef62f162fdc191f3c62f4240c0c2f40001ff12160f160f3c13c62f262f62f262f72f7b81f21e19e9df60f62f4c4c07c3df2c0001ff4c4c3b2df7b2 71))) (by decide +kernel)
def Zgc : List Zi := Zl Ze 256 9 (unB 59 0x1080b07120304a1004160e240609450082c1c480c1200810382f501825020b0705170304802040e1a2e0609004081c385c0c12ae0103829501824020b07052a0304802040e1a540609000081c34a80c12008103871501824010207055b0304a04160e0a660609004081c34cc0c12 15)
def Zpm : List Nat := [3707,1373,3254,1024,3771,15705681,2633,324,2811,3709,3323,1332]
set_option maxHeartbeats 0 in
lemma Zpn : Zc Zf Zgc := capStepP Zpm (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 479 (unW 0x837caf1df1741ef1741ef7716b6b30ffb0001ff336b381f0e6cb90001ff6c3fcfc6bfcfc3a0001ff7d0001ff3303df3fcfc6c8cf1dff4f76b8afdf0001ff0b0e6c2dfc2d953df2d8bf1dff4f76bfd3bf0001ff6c6c6b2853df6c3c8dcbcb77526f0bbd8dbddc5c4f1c4f05010b00b00d10d60f0e5910df0151c4f5405d11df9f1dff4f7fd8d2ed027f0001ff0d41d7edf0753df2c11df8dcbcb77bd00b4b8d418b251f51fb0f18c0001ff051f51f0d10d96f0e48d0141d7edf20fa0001ffa00001ff451f51f0e43c8dcbcb770b8d125517f0001ff0550d10d9e9df0e48d014125553df4550e43cf4fc22df7020b0b1d3df220d24b53c2cbcb827730f0b26fdc28b228af520206b89f0d81f200e26b2ed55b6b2b11df2cbcbb22df2778d288f00b4b229b0001ff21040d10d0fa3df2e2012151f0003df2402cbcb8922df7788f0b04b8b8b28b8b0bd7b0001ff288f6b042206cf20b10df08b026b0fa3df251f00dc0001ff08b8b051f6b002b2df03c2cbcba22df277226f0b8b22521020d10d01e201215ef2df6af4023ca11dfcbcb770b0d3dfdc5c4f0c4f04500b00b00d00d9e9df550e0152e088f1dff4f7fd960df6b3027f0001ff0d6c6c9bf9bf453dfb8adf8911dfcbcb77bd6b0b4b960df416b26b38b17f0001ff051f51f0d10d6b46c6ce6f06c6c49bf9bf6bb0f353df451f51fb8adf46c 63))) (by decide +kernel)
def Zgd : List Zi := Zl Ze 256 9 (unB 59 0x1360207ba030480002040e5006088047c081c380c12009181038701824012d02070e030480228040e1c06090044c081c380c12840981038701824013602070e030480210160e1c0609420082c1c380c128a0105838701824000102100e03048021004201c060900450081c480c12 15)
def Zpo : List Nat := [3707,1373,3254,2633,1821,15705681,2811,2212,1028,3771,2438,3323]
set_option maxHeartbeats 0 in
lemma Zpp : Zc Zf Zgd := capStepP Zpo (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 489 (unW 0x8221dfcbcb771b11b21b210b0b00b0b78f1b600df78f491f4044600df0d52b2b02b2b02b2b574f628df181e2adf1628df110b1811a8f0e18a8df1628df1628df15c0001ffc30001ff2e1768df1628df1dd0001ff2b4f0001ff12b2bc03df0e12d3df1b2df3c90fcbcb771b11b21b21b10b0b00b0b41b90f91f60f401411e490f0d1b52b2b02b2b52b2b574f4850001ff2941df2cbcb775410100b22412191f0201210e20d0500e2bb03df74f283cbcb771b11b31b326f10b0b00b0b01b391f1b51b04530dc4f52b2b02b2b02b2b574f83cbcb7713c4f5119f0001ff500bc4f3515191f50430d35063df356601ef574f583951df2cbcb77551c7edf100b0e313191f1b3df350430d5500e2ba03df74f8851dff4f753df0001ff0b35fcf53df8021dfcbcb771b11b21b210b0b00b0b01b600df91f4044600df0d52b2b02b2b02b2b574f837cef1df1741ef1741ef77130fdf0001ff01e391f381f530d07d0001ff3703df74f8002dff4f78afdf0001ff0b3fcd53df8ff1dff4f7fd3cf0001ff132c53df6601ef8f11dfcbcb771b5aa0001ff3050b01b32bf391f530df000b3df505002bf00d55052b002b2b1074f50e08e11dfcbcb77561bf0f0b0b01b2bf91f50552bf0dfc50530df530df574f83cbcb7713bd31169f0001ff30b91f91f338b230d3b0f6d0001ff3503df6601ef374f2 62))) (by decide +kernel)
def Zge : List Zi := Zl Ze 256 9 (unB 59 0x1080b070d0304a1004160e1a0609450082c1c340c12000081080681824010802100d03048023e040f8206090048c081d400c1200898103930182401080b07260304a1004160e4c0609000040840980c1200968103cb8182514020b0767030480226040e7006094204c081ce00c12 15)
def Zpq : List Nat := [3707,1373,3774,1821,15647427,2633,2811,1028,2468,15705688,3323,2182]
set_option maxHeartbeats 0 in
lemma Zpr : Zc Zf Zge := capStepP Zpq (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 444 (unW 0x837c602df130fff0001ff4b334b330d381f4b0dacac03d0001ff3413df6601ef374fd7adf8802df8afff0001ff0b133fcac663df6601ef8702dffd3ef0001ff13ac2563df6601ef8621dfbd3ea0001ff30730df0b04b2bf2bf32bf2bf0d007b3dfbb0bb0e00d34c3051f2b002b2b10f6ff6f74f51f040f008521df36bd0b0001ff0b0b4b51f2bf51f34b2bf2bf0d0b0001ff0bb4b0dacfc683df0730df730df51f6601ef51f74f9bf3c90f1b11b21b21b10b0b40b0b50f1b90f50f40d60f4414198f0e490f0d4c1b52b2b52b2b50f2b2b574f2b40f4a50001ff2a41df290f90f10100b50f220d0201210e20d4c0acac2e3df00e2b213df6601ef274f40f283c51df2551c7edf100b0e31314b30d5b3df350530dacac5acac500e2b9b74f2b40f83ab302df130fed4b9cf34b30d381f4b30dacac0463df3ed74ffcd7adf8402df8afef0001ff0b33fcac363df8321df1b5da0001ff3050b01b32bf34b5530df377f0d004b3df505002bf00d54c5052b002b2b1074f52b040f00831b11b31b326f10b0b00b0b4b1b34b50d1b51b054b30dacacc4f52b2b02b2b02b2b574f2b40f8202dffd3ef0001ff3ac2263df6601ef83b51df2331c7edf130b4b330d2b3df30e230dacac3acac310e2b113df6601ef374f40f8a51df33ca0001ff4b2d0001ffacacfc163df6601ef 62))) (by decide +kernel)
def Zgf : List Zi := Zl Ze 256 9 (unB 59 0x11302100503048021016200a0609004082c40140c128401058802818240001022c0503048020416580a0609450082cb0140c12008f81038681824012302070d0304a3a10040e1a0609004b4081c340c12008a01038681824011302070d0304a1026040e1a0609004d8081c340c12 15)
def Zps : List Nat := [3707,1373,3774,324,3771,15705681,2633,1024,2468,2811,3323,2178]
set_option maxHeartbeats 0 in
lemma Zpt : Zc Zf Zgf := capStepP Zps (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 467 (unW 0x8150001ff6f51dfcbcb775002f260df80f00b89fa2f02bf7c3dcd90001ff0d5c0c3df5050d5509b74f8f21df7ce02df1741ef1741ef7734b89f17fdced4b5cf0deb3df81f4b0d0efc002f02fedffadfffadf74ffc8e21df7cd02dfcbcb77fd3502f0b80f089f84fdc4d02bf5cf30ddb3df81f050ded50174f8f02dff4f78af0bf0fbd3df2bffc2d02fb0bdf8d21df00f0771b538f0e00b01b084f0dc0d90001ff000d00cb3df3e00d5e074f1e08c21dfab760001ff00f322df77fd35f0f0b38f089f84fdc7c0ab4af30dbb3df81f050ded50174f8b02df00f7fded35f6d0001ffe73df38f6601ef921df90fcbcb77bd1bd2bd2410b0b00b0b50f90f190f150f90f40d44014198f0e490f0d4f0001ff51f050fd13dff6ff6f74f4d50001ff20cf2cbcb7790f410100b412150f220d0201210e20d051f0110001fff6ff6f74f28f4f7040b00b38b47eddf1a0001ffd7adffc0001ff6601ef2d83cbcb77bd1bd3bd3c7edf10b0b00b0b4b31314b330dbd3bd044b0dbd300b13df6601ef374f83cbcb7713bd311bf0001ff51f00b31314b330d3040d3b0f963df351f6601ef374f283e51df2cbcb77331c7edf100b41314b330d8b3df32040d330a13df6601ef374f8d51dff4f733ea0001ff0b331d0001ff2dfcd2f6601ef8721dfcbcb7796f196f2bd210b0b00b0b78f600df1600df178f600df40d40440d300613dff6ff6f74f 64))) (by decide +kernel)
def Zgg : List Zi := Zl Ze 256 9 (unB 64 0x4212c1c140c120420092c1c140c120610092c1c140c1200047c2c1c140c120474202c1c140c120534202c1c140c120004b42c1c140c1204204c2c1c140c120004d82c1c140c12047c082c1c140c12f134082c1c140c1204b4082c1c140c1204d8082c1c140c1200f0040840140c1203ac040840140c12 15)
def Zpu : List Nat := [3124,1951,1373,3707,2633,15647427,2468,1024,2811,64,15705688,3323]
set_option maxHeartbeats 0 in
lemma Zpv : Zc Zf Zgg := capStepP Zpu (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 327 (unW 0x837c8a1df16b60f360f30f04b60f3dc34b391f60f304b08fac60ffcfc0573df0074ffcfc8aa1df6b60f60f00b133fc2d473df89a1df6bfd060f0130373df531df2a12df2fd1dcedf230f0b50f9cf2dc250f291fdcedf281f298f2426a01ef208f4c2edac50f323df74f28912df6b81f81f20b81f381f72f7eddf6a01effcf63df2d8812df6b81f37eddf6a01effce63dffc83712df2fd18af6b8af6b30f0b4b89f6b36bdc34b391f6b8af38af81f4b08facac8af6b3ac0223df74f8161df612dffd6b35d0001ffacacd63df82512df2fd196f6b30f0b78f89f2dc278f291f6b281f408f4c6b3ac0023df74f431df61dcedf0b0b1290f1246a01efacb7f6bdcedffde3f0b1fd90ffd6a9df6a01ef8e9df8616b8af0b0b6b1335b8fac8212df96fdcedf0b0b12600dfac3c3fd3550b0b026f1b0b0b4b02bf531bbd3bd4b591f065560f1b51b4b08f504c4cc4f1b50f174f2241ef3580f26f62bdf1e02bf3026f3dc391f91f004c3df300bbdf3008f004c26f074f 47))) (by decide +kernel)
def Zgh : List Zi := Zl Ze 256 9 (unB 59 0x1180207051c0440230040e5c060880570081c140c1200f7810382818243c230207050304aa246040e0a060947c8c081c140c1291840103828182401ee0207050304803da040e0a06090f04c081c140c1296898103828182401ec020705030480336040e0a06094da6c081c140c12 15)
def Zpw : List Nat := [1373,3124,324,3707,3771,15705681,2811,2468,1284,3323,1527,2633]
set_option maxHeartbeats 0 in
lemma Zpx : Zc Zf Zgh := capStepP Zpw (by decide +kernel) Zu (Zk 123 887 0 (Zb Zh 524 (unW 0x27cdf62f68f0e168f103bdf1162f16dc0001ff0130f10b1168f168f10541ef162f162f1153f153f191f113c162f24d226dd117f108f0e1829df162f24c4c0710001ff6ee0001ff4d0001ff1af0001ff174f1124c4b2df47ddf54f80e181e2adf1154f163e0001ff0130f10b18154f3e10c0c2e1628df1628df10541ef254f281f7b21108f0e1628df154f24c4c0a10001ff6be0001ff6d0001ff1b23df0e17b23ca31dfcbcb7710058af2526f10b0b00b0b4bbd8e3dfbd01514b591f1b51b01514b54b56a01ef910df08f1b5050f574f51bf90fcbcb77004100b0b00b90f0150591f50150506a01ef008f1e074f0b7fb7fcbcbb7fb7ffdfd10b0b026f0b0bfd9cf5bd90fbd619df591f051b51bfd5fd56a01ef910df08f01bfd574f56cf71ff4f70026e0001ff256a01ef00c73df6601ef26cfb9ff4f7520b0b290f2498f6a01ef6cfc41dff4f7252300b32527eddf6a01ef2d2dfc70fb0bdf2d83cbcb7716b36b6b36b26f00b0b00b0b4b6b36b01504b591f1b51b004b08f1b1e074f83e441efe441efcbcb7716b36b6b000bbdf000b6b36b0130391f6a9df30e008f60f0e074f3c261dfcbcb77fdfd1c7edf0b0b6b26f0b0bfd89f6b56bbd3bd619df591f6b6c3df551bfd08f56b1bfd574f83aff4f756b30b0b6b33582e441efe441efcbcb770201100b20121291f20408f6b5077f74f82e61df2cbcb775016b100b89f20121291f6b20408f6b50823df74f8d61dff4f7520b0b2600df 67))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxJ : List Zi := (((((Zig ++ Zih) ++ (Zii ++ Zij)) ++ ((Zik ++ Zil) ++ (Zim ++ (Zin ++ Zio)))) ++ (((Zip ++ ZfH) ++ (ZfI ++ ZfJ)) ++ ((ZfK ++ ZfL) ++ (ZfM ++ (ZfN ++ ZfO))))) ++ ((((ZfP ++ ZfQ) ++ (ZfR ++ ZfS)) ++ ((ZfT ++ ZfU) ++ (ZfV ++ (ZfW ++ ZfX)))) ++ (((ZfY ++ ZfZ) ++ (Zga ++ (Zgb ++ Zgc))) ++ ((Zgd ++ Zge) ++ (Zgf ++ (Zgg ++ Zgh))))))
set_option maxRecDepth 16384 in
lemma Zax : Zc Zf ZxJ := (Za (Za (Za (Za (Za ZrK ZrM) (Za ZrO ZrQ)) (Za (Za ZrS ZrU) (Za ZrW (Za ZrY Zsa)))) (Za (Za (Za Zsc Zox) (Za Zoz ZoB)) (Za (Za ZoD ZoF) (Za ZoH (Za ZoJ ZoL))))) (Za (Za (Za (Za ZoN ZoP) (Za ZoR ZoT)) (Za (Za ZoV ZoX) (Za ZoZ (Za Zpb Zpd)))) (Za (Za (Za Zpf Zph) (Za Zpj (Za Zpl Zpn))) (Za (Za Zpp Zpr) (Za Zpt (Za Zpv Zpx))))))
def Zgi : List Zi := Zl Ze 256 10 (unB 59 0x11802070503040a604160e0a060814804081c340c10290081038701820530207052203040a6040e0a38060814804081c142410298103828184820530207050316040a6040e0a073a0814c081c140c10642981038281820a8520102050304060a6040e0a06084014804081c140c11dd 15)
def Zpy : List Nat := [3323,3709,2900112,16712257,8228144,2144,2468,333,1951,3254,2941,3707]
set_option maxHeartbeats 0 in
lemma Zpz : Zc Zf Zgi := capStepP Zpy (by decide +kernel) Zax (Zk 123 555 0 (Zb Zh 883 (unW 0x1d11d0e11d17d21ef1e16270001ff1197f0e11d11d4e1d3f5e17d2427b23e17b0001ff26440001ff84f5b0001ff56f1b90df0e17b257f57f1157f0e15c0e157f18e0001ffd32df1157f157f4e17d21ef11d197f3e1fd21ef11d11d1d3f8e11d1dd1460001ff17b27d2423e11d164b0001ff640001ff04f04fd1f9b0001ff84f21250001ff0e17b257f0e157f57fde11d17d21ef11d6e11d1dd1a60001ff1f90001ff260001ff3e11d1ea0001ff56f1540001ff1a0cdf110d0001ffe20001ff57fae1c3f11d17d21ef1197f0e11d11d1308df2e1d90001ff460001ff4e1c3fca0001ff56f1540001ff0e10d0001ff380df57f1c3f1e1862df7e18d1d7b7d21ef404001d61d8b0ab8b0010ab7b7d067d10d1f510df7d040adedf1adedf00f3f4009f40510df07d0004f9b09bd2f00d2fd2f05f00d2f0c7f4e21ef840001ff057f7b8d4007d08b7d017d17b7d049b04f004f011d17d21ef101001d11d101100117d0a2f7d1003f17d0101010117d0f60001ff410101010108b0001ff0035f0e07d07c07d0680df0d32df0e100101e1001616d21ef2e173f5e114f643e18bf76f1e40001ff0e104fab457fbe1616d21ef2e106f7e1160001ff0e45e114f09f14f0e47e1e90001ff76f1c40001ff0e13af0e404f04f4af0e457fee1bb1d27d21ef2e41d61d4403f3e47c4e4ddf0e4ad410e412e414bb2590001ff76f4550001ff0e4d60001ff4476f0e457f2bb3e4cb0df44e02df43c0001ff4142610001ffbb11d17d21ef2e11d11d6e17b23e16b0001ff214f36f14f9116129f2e17d2420e19b8c918c8cb50001ff118c19b8c257fde11d17d21ef101001d11d10110e011021e01109f8c008c8ca20001ff008c008c01b0001ff05f0af0101010107d04057f0e100101100e10101114f91d67d21ef9097fb2f001d61db2fd3f06b2f0e06601af1e098c0d6fbd21efad21efe90001ffe0ddf0a60001ff0ae3df00d2f00191af010150df040107d04057f42f14f99005c09f2f098c90057f57f5cf91011d611d61d1320df4d1163af35fab320df118ce60001ffdd36f19fae3df320df1d2f590001ff360001ff29f1170001ff05f670001ff320df1590001ff660001ff57f03f15c1135f4d18c76ff60001ff129f19f191d27d21ef404001d61d4003f40e0447c04e4ddf0e0ad098c041f7c041f003f0ae3df00c7f4e21ef520001ff01440bcfcd0001ffbcf4401040d9fdf4d9fdf01057f2940040403f048c20045f410101f12e9df1010001f101f10110e01105c1e011004fab0e0ddf0ab0a0cdf0004f00157f57f110010100100 117))) (by decide +kernel)
def Zgj : List Zi := Zl Ze 256 10 (unB 59 0x108020705030420a04160e0a060841004081c340c108200810387018210401020503040620802040a06080c5f00408140c10183d0081038281820f30207050304191e402040e0a060818c082c1c140c1031008103828e020520102072e03040a63a040e0a060814c20081c140c1029 15)
def ZpA : List Nat := [3644,1113,2988,1154,16179777,324,2633,2811,8228144,3323,3319,3771]
set_option maxHeartbeats 0 in
lemma ZpB : Zc Zf Zgj := capStepP ZpA (by decide +kernel) Zax (Zk 123 555 0 (Zb Zh 1054 (unW 0x580df1e2cba21efba21ef501f201f9d69d1e0ecec11f9d60e00df5011f53f3dfd5f52e011fadad541f41f9dd6f0041fcc0001ff003c9df41ff39df001cf31cf0511f011f1e01d2acacb20001ff22c2cba21efba21efc8f2501f97fec40cd2d3f20e00df2600df3f3df01f2d1fa0f0204adad22f01f41f41f06f35f25041f1af8cc7f2051df17ddf117ddf24d170001ff22992df2202012211d480df1e2cba21efba21efbbf92401f04ec011fe00dfe00df600df44001f044d1f0a0f40ad00ad422f901f041f7c041f01af0a0cdfe00df0c7f4f41df017ddf117ddf440972df4401040e00df410380df1e2cba21efba21ef9d5249d04ec09d2e00df600df308df40d5f044f3f0a0f40ad0e00df0422f59d041f5041f01af03c9df50c7f471f01cf11cf440162df4401040e00df410280dfacacba21efba21ef64f09d569d060d3f073f0d5f040e0a0f00ad022f09d0120001ff0e08c0c7f1e09d00ec03f3df3f3dfb6f2e01cf11cf0e09a1df8e0180dfacacba21efba21efd60001ff09d569d060d3f073f0d5f040e0a0f00ad022f09d05c0e08c0d2fd2f0e0e10001ff09d00ec03f3df3f3dfb6f00f63df0e017ddf117ddf0e0ae0001ff0e0320df2e09ddd69d06d4fd3f06d4fd5f066e1f0a0f06f0ad022f42f9d04d5c008c0d2fd2fe1f0064fe4f9d1af9d064fa2f60b6f320dfb6f064f0e1f64fe1f0131df09d4b1df9d06fa21ef0dd5b21ef0b6f0ea21ef0e1f0acac80f0101f62e9df101ec0001f601f1d3f0613f3df0e066e1f0a0f1af0ad00ad00d21ef1041f84f041f06008c0d2fd2fe1f0065f657f003f0760df0e020f0e1f01a131ef0101f22e9df0e0ec0001f601f0d3f0603f3df0e006f0e1f0a0f00ad00ad00d21ef041f0041f1e08c0d2fd2fe1f00a90001ff8e0e1f0e1f2e057f4e020f0e1f010e011050df1197f1ec050df1ab1d3f570dff0f13f3df0e1abf60001ffe1f29fa0f7c1ad050df570dfad11a60001ff7c76fab13af050df570df1e1f45f7c57f060001ff0e1050df050df56f570dfba21ef1ba21ef56fe1f3af35fab660001ffc8f11e21ef1101f197f1ecb0f11050df2cd1ab1d3fb0f61570df264d113f3df1101f1170001ff2e1f7ba0f2e1fe1f29f2170001ff21ad22ad1101f2642fb0f7c56fab21dd050df660df1e1f7b257f57f060001ff20e1050df050df3a0001ff2ba21ef1ba21ef2e1f22ab5b0001ff1aa21ef17031ef0e1ec11aa21ef1aa21ef1d3f0e13f3df1e1e1f7d11fa2f1adada40001ff11ad0e1fb0001ff36f1caf0e1e1f7d22fa80df5a2df120f120f0e14031ef4031ef1120f120f1e11d17d21ef0e1ec11d11d6e1e1f7da0f41ad11ad0e1fb0001ff36f10a0df0e1e1f7d44a2df2e14031ef4031ef4e105c56f7d7b90f1d7b7d21ef4010ececb60df04ec001d7c1d8b4017d10c28df0f3f8b3f3df00e1f036f467ff3ffe21ef4e1f0b60df07d0e1f090f07d0d40001ff09c0001ff00b9f0e0e1f0420001ff020f20f7d017b57f7b90f4007d08b20f20f7d0e1f47b00131d61d7c31d61dab7d21ef80f80f180f64d0e80fecec11f80f31d61d349b1ab1311fa50df84f33f3df80f80f3dd7ce1fe1f7d9b4b50001ffe1fca0001ff11fdd80fad80fa50dfad3341fe4fd6fbd21efad21ef84f80fdd80f4af80f3c9df9b3e1f9b41fd10001ff8e0001ff9b1410001ff1357f57f84f470001ff30e80f5c3320f20f1a0001ffec0001ff341f9b4d3 154))) (by decide +kernel)
def Zgk : List Zi := Zl Ze 256 10 (unB 65 0x1020d0304068000008107018203400040814880c101a0002040a6e06080d000001020509040680008102818482034000408140c58101a0002040a0608320d00010205030415068000810281820313c000408140c10188600023a040e0a084100010207052204209e0081038281821058004081c140c1082 15)
def ZpC : List Nat := [3644,3624,1503,2633,2468,15647427,2551,324,1332,3707,3319,73]
set_option maxHeartbeats 0 in
lemma ZpD : Zc Zf Zgk := capStepP ZpC (by decide +kernel) Zax (Zk 123 555 0 (Zb Zh 835 (unW 0x1d990dfacac64f020001ffbbf1a0fb90001ffd4fd4f101f1d1fb50001ffba0001ffddd4f122f101fc20001ff5a0001ff4b0001ff650001ffa0cdfd4f1d2f8c0001ff860001ff07f101f740001ffc3f0c0001ffe40001ffb111efd4fb6fd4f18c0001ff341df1d890dfacac64f420001ff1a0fcaf1d4f1d5f1d1ff50001ff85f7a0001ffddd4fd4f122f1d20001ffc3f6bfc3f0b0001ff650001ffd4fd4f1d2f8c0001ff860001ff07f1b40001ffc3fcb0001ffe40001ffb6fd4f18c0001ff241df1d790dfacac64f05a0f6060060e060e029f2e0d5f0a2f00371df1e09b0d2f09b0d2f0c64df0d2f0c7f0e007f00c3f00b6f2e01d690dfacac64f0bba0f60600ab0e0ab0e045f2e0d5f0d1f00830001ff1e022f00ab1df0e08c0d2fd2f1e0d2f0e007f00c3f0173df0b6f0173df0f63df0e099f490dfacacebeb64f830001ff1a0f6161403f14af44122f1030001ff9b0001ffc90001ffc20001ff48c1eb0001ffc90001ff407f1f50001ffc3f6bff50001ffb6f4107f871df499f390dfacacebeb64fe30001ff1a0f60610370001ff1a58df100f40001ff00e4010f2f0e4001122f10cb0001ff5008c0d2fd2ff30001ff0403c0001ff49b40007f10c3f50b6f00070001ff04007f07f981df4001d290dfacacebeb64f340001ff5a0f6064d3f003f4d5f04467ff30001ff0e0ad0d5f1d5f0e4001422f50a1cdf2c0001ff11f5008c0d2fd2f830001ff009c0001ff49b40007fbb032edf50b6f006cf00781df4001d090dfacac530001ff064f01a0fa0f01f6001f601f0060d5f0f2f2e0acf100d30001ff0e08c0d2f000b1df8e007f07f0e0c3f00b6f1e007f07f1e01df80dfacac7231ef7231ef64f05a0f6060d3f060d5f0f2f085f1e022f00a1cdf861df0e08c0d2f00b5f1b5f8e007f2e0b6f5e01dd80dfacac370001ff0f50001ff01a0fa0f01f6001f601f0060d5f0f2f2e022f22fb5f00530001ff0e08c0d2f00feadf100c3f00b6f1e0c3fda1dfc3f0e0b6f0b6f4e01dc80dfacac170001ff0760001ff09a0f6060060d5f0f2f2e022f0042f0e08c0d2f00600fe6dfc51df003f3df3f3dfb6f00173df00bbf1bbf0e0b6f0b6f4e01d880df1e2c060567f607f00e4ddf000b8df0e0600ad0ad0067f151df67f0e022f0041f41f0e041f067f041f1e08c01cf1e067f067f4e08d21ef780df1e2c5a0f607f2e060061e0d41df1e0e4ddf1e0ad09b0c7f0f39df0c7f0f39df0c7fc7f00ce3df0c7f01cf9e0acac99f91e2cc8f254007f07f2e9df0e00df5600dfbbf9bbf50454d5f55e4ddfad41f41f5022f22fb5f41f41f58cc7f551150501cf11cf0e515010df17b21ef91e2c5a0fa0f5b5fa0f1e007fb5f0e00df50b5f9504501cf50e4ddfadacf00522fe0ddf22f22f0a0cdf22f9b001cf11cf052e0 126))) (by decide +kernel)
def Zgl : List Zi := Zl Ze 256 10 (unB 59 0x102070e030415802040e0a12082b4081c140c241056810382818b020ac01020705030435a04160e0a06086b000042008140c1a1e00810281820348a0102050304068c002040a06080d0c40408140c101a008e810281820340108020503040680236040a06080d004082c140c101a 15)
def ZpE : List Nat := [3644,2988,3323,2633,454,333,15705681,3707,3624,3319,1462,2144]
set_option maxHeartbeats 0 in
lemma ZpF : Zc Zf Zgl := capStepP ZpE (by decide +kernel) Zax (Zk 123 555 0 (Zb Zh 897 (unW 0x1d9a0df2c2cebeb5a0fb0fb2f05a0f0b2f250dfb0f308dfb2f00070001ff585f050ad0250df0550d6fe4f3f0001ff5e0ddf0a10001ff0250df50e0b5f1b5f5bc1df010750df0120df5108b04099f8a0df2c2cebeb9d5a0f699d05a0f09d06b2fd3f0370001ffb2f0014f55b2fad00559d0d6ff3f0f0001ff5e0ddf0700001ff0e076f50b5f1b5f5d20001ff010650df04010c12df54099f7a0df2c2c1eeb9da0f9da0f9d070001ffd3f5a58df0067f085f51e014f514f51e09dd6f50e0ddf0e0210001ff500b5f1b5f2e07d00400e42df51e01d6a0df2c2c1eeba0fa0fb0fd3f5567f00adad951e0d6f50e0ddf00fd1df500b5f5b5f2e07d0e07d51e01d5a0df2c2cebebe21df09a0f20e0a0f0060d3f0ab1e09c1df085f0e0ad2e041f41f0e041f01fe01d2450001ff22c2cebebd21df2c8f2b0f01f97fa0fb2f0cd2d3fa0f2a0f073f2201f285fa0f02ad01f41f41f42fa0f62be0001ff41f361df1221221d2a0dfebeb3bf31df9b01f03fa1cdff0f6ab620df634f9b634fa1cdf620dfc3f670001ffc3f34f36fab69b170001ffc9cdf05fa1cdff60001ff620df34f4e0001ffd1fc3f80fa1cdf120001ffb6f620df34f5f0001ffd1f99f1ebeb64fc10001ffc8f1d90001ff101d4f1e1bbf1bbf111f0e101d30001ff14119d19d114f551e101b5f11a1cdf1a0001ff11f5511551101bbf11c3f59b6f11bb52031ef2031ef1d1ebeb64f0e0a0fa0f060001ff01a0fa0f01f100d4f1e001f101f0d3f010a58df10085f3e08c8c001cf00a1cdf7c1df11f7e017ddf00c3f00b6f1e07b21ef1ebeb64f710001ff11a0fa0f8bf1b5f1a0f100d4f0e1b5f011d3f01100481df1411cf01185f0500acf100a1cdf9b11f50a0cdf009b001b5f0c3f50b6f1e0c50001ff1f90df1ebeb64f710001ff11a0fa0f8bf1bbf1a0f100d4f0e13fddf011d3f01100d30001ff14117ddf01185f0bb001100100a1cdf590001ff11f7c2e0feadf100c3f1d0001ffcaf0b111ef1b6f0e0641df01de90dfebeb64f0e056f014f585ff0f0dd0e0d4f0e0c28df085f76f85f0036f067ff20001ff8e0c9cdf5c1dfbcf085f9e0c3f085f0b6f2e01dd90dfebeb64fc00001ff1501f84f01f9b11f5dddd0dd34f00d4f9b19b11f0c3f590001ffc3f34f0390001ff50045bcf011f5009b5dd0a1cdfe90001ff009b034f09b0910001ff01b1df0c3f511f0b6f1e01dc90dfebeb64ff00001ff1501f601fd1fc3f5f0f4d0ab230df00d4f7c1230df32edf0c3f590001ffc3f230df0150001ff50045c3f032edf500500e80f500c3f80fc3f53e02d0001ffff6df0fe6dfc51df00308df308dfb6f0e0ff6df01da10001ff6640001ffebeb64f710001ffc8f1f3f1cd1dd1d3f27fa0f6a0f1027fd4f76f1101f1d1f650001ff85f0b0001ffa0f150001ff02b0001ff4ab27f1101fa20001ff6d90001ffdd8b0001ffa0f320001ff4d8bf9bbb0001ff0250001ff27f18c0001ff860001ff101fe30001fff0f3c0001ffa0fe20001ff05f6c0001ff0a40001ffb6f27f18c0001ff441df 138))) (by decide +kernel)
def Zgm : List Zi := Zl Ze 256 10 (unB 66 0x4082c1c140c1066000102070d03041980004081c380c10660001020705090419804081c140c241066010207050316041980004081c140c113a000108020705031580004201c140c10563c0102070503041598004081c140c1056f00102070503041580420081c140c105601020b070503041580004081c340c1056 15)
def ZpG : List Nat := [333,3124,2988,3323,15705681,1024,3707,324,3673,3319,2178,2811]
set_option maxHeartbeats 0 in
lemma ZpH : Zc Zf Zgm := capStepP ZpG (by decide +kernel) Zax (Zk 123 555 0 (Zb Zh 876 (unW 0x1d1950001ff22c2cebeba21df2c8f1103ddf97f10cd1d3f100e1a1f06f1285f02adacf1141f41ff2fdf1df29b041fc61df8cd2fddb82df227cf220201e1221d12c2cebebdd421df0e103ddf101011f0e1a1fa1f1100ab13af1020ad001acf0e141f8f1df041f0b61df0110d2f00d72dfba0001ffcc1df010100e108b0401d12c2cebebdd321df9d112e9df10109d0e1a1fa1f308df1009d19d1020ad0101acf0e141f5f1df041f0a61df03c9df10d2f001f0001ffdafbc1df010100e108b04099f12c2cebebdd221df9d1612e9df19d0109d0f2f0e1d3f011a1f00621ad001acf0e141f2f1df041f0961df008c045f630001ff07c0001ff6bfb20001ff010101010e12df24099f12c2c1eeb621df09d22e9df9d9d370001ff10d3f1a1fa58df0e021e042f21e0acf1041f41f08cd2fd2f00cf1df20052e07d004007d21e01d22c2c1eeb521df011f11f9d2e9df97f9d2d3f2a1f9d29d67f00adadd5f1d5f21e0acf2041f41f11f41f08cd2fd2f0149df149df0011f511f2e07d0e0a42df21e01d4b0df2c2c2031ef2031ef561e09d060d3f060a1f0e0f2f1e0ad0e022f00d1f00e0ddf1e08c1e010e04ce0bd21efbd21ef2c2c6031ef6031ef22f56a1cdf5d6fb0f450df0e0ddf560d6f5a1cdf09d06b0f08c68cb0f3b9df0d6f7cd6fb0fa1f0e04d5d2f05139df0d6f50ad0e004f541f041f0450df03c9df041f0149df041f0ad21efad21ef5231ef5231efebeb14f59b0097f0e09d0f0f0d3f09b0a1f0e073f085f0e0ad0e0a1cdf0d6f0d6f0a1cdfa1cdf003b9df0d6f0139df0d6f2e011f011f0e011f099f92c2cebebc8f95509d46edf14f0250df5b0f9d914f6cedf56cedfa1f0655d5f514f6cedfad22f22f5022f9da1cdf55e0ddf58cd2f19d99d1951557b21ef92c2cebeb14f14f5514f25f1e0b5f97f0250df50b5f9d3f5a1f06501cf585fadacf00a1cdf50e0ddf22f22f0a0cdf22f022f125f025f3e07b21ef92c2cebeb14f14f5514f500b5f97f0250df50b5f9d3f5a1f05d1df501cf585fad22f22f0022f0d6f50e0ddf08cd2f6e01dda0df2c2cebeb565ab3e09d60250df5000f0001ff50a1f51e0ad500861df3e054e01d920001ff201dfb0f2c2cebebc8f9525f97fb2f0cdb0fd3fb0f0250dfb0fb0fa1f25f19f25f85f05ad22f22f25fd6fb0f3afff0001ffb0f50e0ddf761df8cd2f11521150201b0fb0f17b21daa0df2c2cebeb14f9b0f9097fb2f014fb0f250dfb0fa1fa1f250dfb2f00abd60001ff85f0b0f0ad00b0f22f90d6fe4f63f0001ffe0ddf0a10001ff0a0cdf250df0d2f0019cc1df010850df0250dfb0f108b040 119))) (by decide +kernel)
def Zgn : List Zi := Zl Ze 256 10 (unB 65 0x10802070503490480008e8103828b0240004081c148858127802040e0a062c0960010207050316048084010382818b02404082c1c140c58120002040e1a062c09000102070e031604808105838281a08240004081c140c12fe0002040e0a0609e30060020705030419808401038281820cc04b4081c140c1066 15)
def ZpI : List Nat := [1373,3124,2988,2698,15705681,1951,2421,3323,1527,64,3319,1544]
set_option maxHeartbeats 0 in
lemma ZpJ : Zc Zf Zgn := capStepP ZpI (by decide +kernel) Zax (Zk 123 555 0 (Zb Zh 938 (unW 0x1d2c0df2c2c1eeb5264650c3fec609d0001ff52c3f5c3fa1f9d59d9b50bcf5bcfadad35bcf5bcf580f00504fd6f506b1df540df541f541f541f41f01deb0df2c2cebeb025f625f7da5cdf567fb0f400ececad00b8df4ecec67f00640ad7dad0ca7df067fb02df67f4a1f00e1f0e4e1f41e0e1f422f507d00b9cdf567f00471df0e0e1f4008d21efdb0df2c2cebeb56404ec0064064a1f0e09d702df9d7d7d050adad7d00ad0e1f0e4e1f41e0e1f404f505c7f00c7fc7f371df00c7f0e1f4c7fc7f0099fbb2c2c1eebc8f254ecec02e9df32edfec0c50df52bbfbbbbf6cedf56cedfa1f04549d59da5cdf55adad19d59d15910df15022f9d6cedf1e57b21efbb2c2c1eeb5525f4502df5025fec0c50df5225fbb25f5a1f0454b5f5b5f67f50adad1154541b5f5b5f1001acf2004f22fe0ddf22f22f5a0cdf22f04f04f522f04f04f522f22f01dbb0df2c2c1eeb52ab465032edfec60c50df52dc0001ff5540dfa1f9d59d7d504b9cdf50adad3580f00504fd6f505b1df540df541f541f541f41f01d2601df22c2c1eebc8f2501fececa0f40cd2d3f20c50df22a1f25f225f67fb0f27d204adad1122112424122122f22f25f602df04f04f50171dfd30001ffd42df21dab0df2c2c1eebbbfbb2401f44ec4b0fc50df2a1fa1f1e425f425f467fe4f0e4ad44ad4111e410e4c50df41422f22f25fbb2302dfb0f4071df4a0cdfc50df2d30001ff44c42df0e41d9b0df2c2c1eeb6cedf520e4ececa0f42c50df2a1f0e49d49d467fe4f0e4ad4c50df4410e410e4120df41422f52202df554f61df452d30001ff44b42df0e41d2501df22c2c1eebc8f2501fececa0f42cd2d3f2442f22a1f25f225f67f7b85f622adad122122f22f25f002df04f04f52e61df7b04f04fbc0001ff21d12c2cebeb110e0ec0010010a1f0e09d19d0e1fe1f85f0e0ad00ad0100ef1df3e0ae3df00d2fd2fe1f0010e0560df2e0ec0ec2e0e1f0e1f0e01d12c2c1e2031ef110e0ec0010010a1f0e09d19d0e1fe1f85f0e0ad00ad010041f0041f0e0ae3df00c7f0e1f0010e0d92df8e0e1f0e1f0e08231ef8231efebebe7fe7f9d1109d09d00ec09d010010a1f0e09d19d0e1fe1f85f0e0ad00ad0a18df0acf013ddf0acfacf00a04df0acf0c98dfc98dfe1f0acf0025f025f0e025f0e1f0b5f01da00001ff2c2cebebc21df09d19d29d69d1e0c3fec9d7c019b0c3f7cc3fa1f9d2f1df9de1fe1f00e1fe1fbcfadada18df30d6f00d61df0041fe1f41f54e0e1f0e1f01da00001ff2c2cebebb21df09d19d29d29d0ecec0c3fec9d601ab0c3f7cc3fa1f9d1f1df9de1fe1f00e1fe1fbcfadadacf32e0e1f4e0e1f0e1f0 120))) (by decide +kernel)
def Zgo : List Zi := Zl Ze 256 10 (unB 59 0x102053b030480002040e0aaa0900004081c162412008e81038284824011f020705090480210040e0a1209004082c1c142412000081038684824000102070e0904802040e0a441209004081c145c2412840103828184825020b0705030904802040e1a061209004081c380c2412 15)
def ZpK : List Nat := [1373,3124,3771,324,2633,2811,15705681,1024,3323,3319,1332,3707]
set_option maxHeartbeats 0 in
lemma ZpL : Zc Zf Zgo := capStepP ZpK (by decide +kernel) Zax (Zk 123 555 0 (Zb Zh 791 (unW 0x1d030001ff2f21efe11dfebeb66068bd3f07a0001ff8b88f088fec0b6f00d5f0d50001ff40ad4a4cdf0e0ad09b09b1e080f00ad099f12c2cebeb2e1ec1e1d3f0e1a1f11d5f0e14ad41ad1a4cdf1e15e0001ff2d0001ff1f20001ff0e14ad499f12c2cebeb2e1ec1e1d3f0e1a1f111cf0e14ad41ad1a4cdf1e19b2d0001ff1481df0e14ad499fcc0df2c2cebeb1017f7b567f7b4010ecec404ecec67f00dd44017d10ca7df0eb0001ff4a1f00467f467f441e04507d06e0001ff0567f00281df0e040099fbc0df2c2cebeb156d1f5abf0f4414ecec0e4ecec14f44ab0e417c1414f42b0001ff4a1f44a5cdf6e45830001ff4d0001ff56e0001ff5514f54181df3e499fac0df2c2cebeb1573fab5c4d5abab331567c430df430df5ecec11f430df3ab34517c1311f5960001ff3a1f339c0001ff5adad455adad11f53ad5a4cdf540df5541f76fd6ff3fb90001ff559b0001ff430df081df430df3c9df53541f41fad5040001ff16801df2c2cebebc8f3e197f1ec2e13fddf0e1d3f6e1a1f11ab670001ffad2ac0001ff2adad421ad1a4cdf0e1f30001ff1abcd0001ffc10001ffe4f5e0001ffbc0001ff21e71df0e1122dfad28c0df12c2cebebbbf3e1ec111f0e1a1fa1f0e1bb0001ffad41ad1a4cdf0e1640001ff17d0001ff5d0001ff1d71df1a0cdf1103fad499f12c2cebeb2e1ec1e1a1f116ad41ad3e13d0001ff5d0001ff1c71df13c9df11f12dfad499f7c0df2c2cebeb57b404ec0064d3f04d4a1f00107c7b7d0ab510912df47d040101e41e045c7f05c7f00c7fc7fb71df0ce3df004c7fc7f0099f6c0df2c2cebeb560e4ec4464d3f464a1f44156260001ff1a0001ff5ab51464c90001ff0e417e4545f56f55a0001ff54eb0001ff4a71df5e499f5c0df2c2c1eeb162561650ecec11fcd0001ff015111f5a1fa58df307d50454511f511f35540df59b55454511f511f80f00541fd6f507b1df430df53c9df541f41f5541f41f0d30001ff1701df22c2c1eebc8f0e197fec103fddf1d3f100e1a1f1fcdf1167f7b85f27d204241e1f0f8f0001ff227d224241e12512df50771df7b2652df23c0df12c2c1eebbbf3e1ec111f0e1a1fa1f0e11fcdf0e1b20001ff0e45e1082df0e46e1a50001ff13c0001ffad0001ff1671df1a0cdf11e40001ff0e4fa0001ff0e499f12c2c1eeb2e1ec1e1a1f11a58df0e1f30001ff0e45e1762df0e47e1551571df13c9df11e40001ff0e4452df0e4 111))) (by decide +kernel)
def Zgp : List Zi := Zl Ze 256 10 (unB 64 0x420081c340c120004082c1c340c12000420081c980c12000474081c380c12000420081c380c120004082c1c380c120004082c1c480c12f004081c14880c1204082c1c14880c120004081c34880c120004081c38880c120004081c145c0c120004081c14a80c120004081c14cc0c120004081c15200c12 15)
def ZpM : List Nat := [1373,3707,3254,2633,1951,15705681,1024,2811,2468,3709,3323,1332]
set_option maxHeartbeats 0 in
lemma ZpN : Zc Zf Zgp := capStepP ZpM (by decide +kernel) Zax (Zk 123 555 0 (Zb Zh 1042 (unW 0x1d8d0df2c2cebeb1301f601fabbbf36ab301f3136bc0001ff730df730df3ecec11f730df2cf51f12cf1311f2cf2cf3730df3301f3b9f7c8b51f4210001ffbf0001ff11f84f3730df2cf304f301f590001ffd6fe4f6a90001ff35a0001ff730dffc0001ff730df2cf51f351f41fab0001ff1d16011df2c2cebebc8f1e101f197f1ec00fe101f0e185f7b28b2421e122f101f1603f8cb0f04f04ff0f672df4b0001ff218c8c891df1a0cdf117b8c21d7d0df2c2cebeb1501f601f9b56633157c0001ff9b630df9b5ecec11f630df32cf311f5530df0e3d5f34af59b5da0001ff5511f5352cf77f504f59bd6f4a0001ff9b55eb1df630df9b9b541f3541f51d6d0df2c2cebeb100c0001ff8b585f7b4010ececc60df04ecec85f00e8b40d5f0b90001ff467f8bf440c60df08b0422f508b08c8c3d0001ff058c8c85f008c8c5c0001ff058c008c8ccf0001ff01d5d0df2c2cebeb1501f601fab56ab331568b0001ff530df530df5ecec530df530df32cf0e3d5f38bf58b545545f5352cf2cf504f576fd6fe4fb90001ff556bf530df591df530df541f3541f51d16e01df2c2cebebc8f1e101f197f1ecee101f0e185f7b28b2422e122f101f1603f8cb0f04f04ff0fe52df8b0001ff218c8c391df118c17b8c21d16c01df2c2cebebc8f1e101f197f1ec5e101f0e185f7b28b2520001ff22e122f101f1642f8cb0f04f04f7c852df8b0001ff218c8c291df1e17b8c299f8d2c2cebebc8f7b54ecec02e9dfecec11f08b58bbbf8dbbf11f501076f55b5f1b5f8d56cedf56cedf1342df955adedf1adedf0454d5f511f511f5910df5d2fd2f004f04fb5fd2fd2f14fd2fd2f5d2fc7f551d7bb01df7b2c2cebebc8f7b501f97fec40cd7bd3f7b08b7b8b136f27b85f7b85fb0f07b0ab27b18b0001ffe10df7b7badedf1adedf01f7b85f9f0001ff047b4e10df7b04f01fedd2f04f04f50d2fd2f1c0001ffd2fc7f2cf0001ff1d4d0df2c2cebebbbf8d7b401f04ec011f1e8b40105cf3f0e8b0f0f8b10e90001ffd10df8b08b0adedf1adedf8b01f0a90001ff409f0001ff40d10df08b0404f51f01f051fd2f00d2fd2f1c0001ff08b8b0c7f4cf0001ff01d3d0df2c2cebeb57b404ec00e8b4010e4f8b8b0f0f510e90001ffc10df8b08b0adedf1adedf8bd5f0a90001ff409f0001ff40c10df08b0404f505d2f00d2fd2f1c0001ff05d2f0c7f4cf0001ff099f2d0df2c2cebeb56404ec0064d3f017f400157d9b9b5f0f5143c0001ff09b0e0adedf1adedf41cf04404404041e0141404f5c90001ff004f54a0001ff004f0cb1df49b04004f004f00e4099f430001ff2c2c6c11dfebeb8dab22e9df88f088fec005cab8b2d3f0c20001ff2000d0001ff17f09f2188f1e0adedf1adedf200caf20960001ff20810df07d1e01e12df1204f04f9b9b09b8c008c8c1c0001ff008c004f04f49b0e08c8cdf0001ff01d0d0df2c2cebeb56404ec0064d3f07c40015f3f9b80f57d514fd0001ff09b0e0adedf1adedf4d5f044043e04404f5054a0001ff00bb1df49b00149df00401dfc0df2c2cebeb6cedf5b0f88f097f5ec0068bd3f0ab8b00b5f1b5f5dafb0f15ec0ec0e0adedf1adedf8bd5f0b12df50053e04522f509b58c008c8cd81df008c0458c8c0e08c0 147))) (by decide +kernel)
def Zgq : List Zi := Zl Ze 256 10 (unB 59 0x1130207050304a1026040e0a0609004d8081c140c120081258382818240102990705030480210160e0a06090f0082c1c140c128e81058382818254d020b07050304a1004160e0a0609450082c1c140c12000081600281824000102100503048021004200a060900474081c340c12 15)
def ZpO : List Nat := [3124,1373,3707,2633,1821,15647427,2468,2438,3771,1154,3323,15705688]
set_option maxHeartbeats 0 in
lemma ZpP : Zc Zf Zgq := capStepP ZpO (by decide +kernel) Zax (Zk 123 555 0 (Zb Zh 957 (unW 0x1d070001ffab2f0df11f11f63211f11f560dff90001ff1203ddf33130297f3ec7cf301f05f01f3021a2f13d3f660df0b0001ff3a1f0e373f0a0001ffab0001ff202427ba0f232aaf239b329b9b0211f9b8cda0001ff38c8cfa1df7cf9af9b39b21d070001ffab1f0df9b3511f11f5c5f11f11f502fa2f02f03ddf345f9b7cf80f0c3fecec11f01fe4f01f9bd1f9b302cfa2f311fc3fea0001ffc3fa1f5c0d0001ff59b205bcf11faaf550d6f8bf9b3c1df7cf9b9af1d2e0df9d19d56e4fbcfbcf9d54d56f4014ecec00c3f4ececbcf0005f4001a2f14bcf0c3f162dfc3f4a1f0e0440044bcf04400aaf005080f58c8c00bcf58c8c0e08c8c9a1df09af1e01d16cf0dfc8f1d5f1a0f1d5f1d5f1e1097f1ececa0f0110e011d3f0a0f1a0f1001e1a1f0e01100a0f2004200aaf0010668c8ca0f09b492df0e08c8c609af1e01d17231ef7231efc8f1b5f11b5f1b5f2e197f1ec0e1ecec01e1d3f0e102e1a1f2e15a0f5054511aaf0e18c19b58c59b58c8c0518c8c6a1df1ae3dfae3df9af1158c51d740001ffdd411df13e4f3397f336f02fc3f311f02f3a2f3d3fedb9f311f360dfc3fdafc3f3a1f0e3c90001ff7ceda0f100001ffbcf192df11fd1f302faaf360df33ca0001ff11fed084f3e90001ff02f8d0001ff02f9afed3edc41df1e21ef1e21ef1ec1ec8df1ececc8f12e9df19d1e1ac7df1c8f1c8f19d1bbf1bbf1a1f2e118ddf5c8f5d5fc82df9d511aaf0e18c1ffcdf58c8cc8f5b5f59db0f18c8c2a1df19af11551d7b811df7b1218ddf7b51ecece60df039dfec407b7b17b1c28df7b08b7b8ba1f7b67fb0f2047b4e60dfa5fdf7baaf7b8c8cbe1df292df8c508c8cec0001ff9afcb0001ff1d2711df212c8f2c82df7ba0fa0f11297fec88f022121d3f208b22a1f2a0f2a0f102df0e2a5fdf2aaf7b2192df8c77f08c8c0a1df9af21d940001ff7c311df12ffcdf351645f02f3ecec02f80f0a2f27f117f1360df6f0f302cfaa0001ff3a1fd10001ff7b2292dfba0001ff05aafd6fb0fa90001ff508bf02ff91df9af1d940001ff7c211df12c8f3502fed02f11684f38f97fec338ff3f27f136f1d3f7c77f7caa0001ff3a1ffd0001ff7b2a0f77f5aaf2edb0f6236f8bf38f910001ffa1fdf660df9af21d164f111f11f9d0e10c3f1ec0011d3f011a1f0e0110a0f502df00aaf0018c011f9b8c008c8c80f0ae3dfae3df9af0e08c01ddd0df11f11f9d4d73f390001ff0c3f80fec004af2bfd3f00b0001ff2bfa1f0e05cf05f0a0f402df00aaf009b011f80f8c008c8c80f09af1e01dcd0df9b569b11f11f9d5ab05f260df0c3f5ecec11f00f0f2bf0029f9b2bf9b11f0c3f0b0001ffc3f2bfa1f0e0b90001ff500da0001ff5bcf011f500aaf0050d6f4e1df0e00e80f09af1e01d9d0df01f101f04d0001ff8b14f14fbbf90f7b401f010ececd60df0039df4ec08b018b18b14f0e8ba1fa1f8b4001f0f90001ff467f8bf440d60df0a5fdf8baaf0490f01f08b08c8cae1df0bcfe72df8c008c8c9c0001ff0a0cdfa0cdf9af8b00251df0 138))) (by decide +kernel)
def Zgr : List Zi := Zl Ze 256 10 (unB 66 0xf00474081c140c1260011d0207050304800047c081c140c1200012302070503048f00420081c140c128a010802070503048047420081c140c1200012d02070503048000450081c140c12 9)
def ZpQ : List Nat := [3124,1373,3707,3673,15705681,1821,2551,3771,203,2468,2438,2811]
set_option maxHeartbeats 0 in
lemma ZpR : Zc Zf Zgr := capStepP ZpQ (by decide +kernel) Zax (Zk 123 555 0 (Zb Zh 648 (unW 0x99f90f2c2cebeb01045415c90f518ddf7b54007f9d1ecec908b58b9d90f51515a1f0454d5f5a5cdf0e5a5fdf910dfaaf58c8c09d58c8c58c8c14f8c8c59af57b21ef90f2c2cebeb0e02a2df50025f90f25f585f85f585f85f25f1e007fb5f0ecec008b50b5f90f01005a1f04501cf567f500a5fdf0aafacf0e022f22f022f22f85f22f22f0a0cdfa0cdf9af22f22f099fbe0df2c2cebeb1525f7d25f35f525ff0f25f45f07f49d41400e49d445f404135f144de0001ff4a1f44d5f0e40414144a5cdf3e4a5fdf4aaf4459d7c0001ff9b58c8c0558c8c14f548c8c3b1df49af2e45c0af6fe0df2c2cebebab90fa0fa0f25f240a0001ffa0fa0f1207f07f25f88f0007f07f188f0088f03fddf025f45f25f200135f120ca0001ff2a1f1e025fc5f25f2001da0001ff120a0fd02dfa0f20f60df0a5fdf7daaf0025f90f009bab00e92df8c8ca0f008c8ced0001ff09af0e0451df099f32c2cebeb115560df55129f35ffcdf355007f9d1dc0001ff5302cf539d351515a1f0eb0001ff55d5f0e511faaf56b0001ff509da1cdf558c1df359af2031ef2031ef1d32c2cebeb0e0f0f077fd5f1d5f3060592dfd5f30007f07f46adf2e02cf0001f301f01303a1fa58df30e011faaf001cfd6f007c1df009af1d7e0df2c2cebeb025f35f25f57b0e040576f07f0ecec2e0e72df02cf0e08b505a1f50450b9cdf500a5fdf0aaf07a0001ff00139df005c1df009af01d6e0df2c2cebeb157cff3f5dd36f07f30150050005f3001a2f130da0001ff3a1f0e0832df50045011f500aaf005080f58c8c0058c8c0e08c8c0b1df09af1e01d5e0df2c2cebeb157cf9b5a0f38f80f5a0fa0f1507f3315d1f9b09b538f34af30519b135da0001ff3a1f0e3ab0001ff505455a0f535aaf77f55caf9b5a0f8bfa0f55fe0001ff38f9b9ba1fdf9b9af535551df5 84))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Ztk : List Zi := (((Zgi ++ Zgj) ++ (Zgk ++ (Zgl ++ Zgm))) ++ ((Zgn ++ Zgo) ++ (Zgp ++ (Zgq ++ Zgr))))
set_option maxRecDepth 16384 in
lemma Zkc : Zc Zf Ztk := (Za (Za (Za Zpz ZpB) (Za ZpD (Za ZpF ZpH))) (Za (Za ZpJ ZpL) (Za ZpN (Za ZpP ZpR))))
def Zgs : List Zi := Zl Ze 256 11 (unB 57 0x60010207050304808e810382818240420081c140c120204160e0a0609000102070d030480008103870182404081c14880c120002040e0a12090102070503090480810382818b02404081c140c106602040e0a06082b0001020503040680810382818210404081c140c1029 15)
def ZpS : List Nat := [3323,3709,1154,2468,3673,194,15647427,333,2941,3707,3254,15705688]
set_option maxHeartbeats 0 in
lemma ZpT : Zc Zf Zgs := capStepP ZpS (by decide +kernel) Zkc (Zk 123 144 0 (Zb Zh 967 (unW 0xc111ef0e1d1f1145bdf0e1590001ff1e1086df2e1dcf0e1086df7e1850001ff141207df0e19b0001ffa2f1e1b61df145f16cfdf9bccf36f37bdf1ccfccf76f1f6adf1ccf16cfdf9bccf36f3bf400001ff1045bdf73f45bdf7d1cadf05fa9fd1f415f010b60df0597df4015f04d8b40dcf7d10196df017f8b001c6df045f4d05dfa40001ff440b60df07d00ccfac0001ff15f07d00cf0cfb30001ff0d8fd8f20bdf9d0001ff0d8f017f0f42df0e00cf0cf29f03bf900001ff19ba9f6a9f0aff3fa9f4da9f7c80f15f80f180f6ab0e80f08adf80f15fa50dfab2cf49bdcfab12cfa50df60cdf960001ff60cdf2cf80f80f1c6df7a0001fff0f4d7d9b4050001ff20bdf5b0001ffa2f80f80fa50df2cf6cfdf9bd8fd8f15fe4f417df64de4fd8f80ff0f80f29f80f828df9bd8f2cf6a7df9bd8f05f3bf1af6310001ffb25df1f3f145bdf1a9f1317df1050df11050df050df19adf1a9f4da9f1f06df570df614570dfdcf17f1e1a9f145bdff0f45bdfd50001ffca0001ffb05df550001ff7dea0001ff4f0f1050df570df1ccfccf45bdf1a9f940001ffd8fd8f4d0c0001ff630001ff6cfdf6cfdf84f5c0001ff6e4fd8f1e30001ff050dff42df570df13d0001ff0cf05f3bf610001ff1a9f590001ff1a9f11370dfdcfdcf1dcf11a9f1f0f360001ff09fe4f1370dfdcf1ccf1a9f250001ffd8fbb0001ff05fd8f1e30001ff370dff6adfdcf13d0001ff0cf05f3bf910001ff60cdf1a9f29f115f1317df1170df15f1dcf1866df111c6df1f0f660001ff3a0001ffb05dfe4f1170dfdcfdcf1ccf115f550001ffd8fd8f60cdf8b0001ff05fd8f1e30001ff170df828dfdcf13d0001ff0cf05f3bfa10001ff6a9f6415f04015f068b0ab8b001015fab15f7d7d0b05df6b05df7d10e4f510df7d040f3ddf1f3ddf01c6df0a2f40da0001ff40510df07d006cfdf9b15f06a7df9b06a7df0f3f01d2df00d41df44af09111ef620001ff5d5d145bdf6115f11070df15f1614f2f0e11cadfd90001ff41441ccf115f460001ffd8fdaf29fd8f1a40001ff070dff42df416cfdf7d0001ff49111efb20001ff5d5d145bdf6115f11415f16143af0e1fb6df141850001ff0e4111e4111cadf7c0001ff1cadf0e4111e411ccf115f960001ffd8f4a0001ff29fd8f1840001ff4f42df41370001ff40cf0cf446cfdf6cfdf6e0001ff0e43bf030001ff5d5d7cb05dfb05dfa9f6415f44b05df415f4644b05df1afb05df0e41c6df0e4d05df7c443bbdf0e4ba9df41c6df11c6df0e412e414ccf05f15f170001ffd8fc90001ffb05df29fd8f4f40001ff4f42df44d60001ff40cf46a7df6a7df6e0001ff0e43bfe60001ff6b40001ff15f1a9f6748df115f01015f0a9f6a9f1061001c6df015f615f6019f1e0b61df161d8f7a0001ff0d8f0d10001ff0f42df0e00cf0db0001ff76f4b0001ff010760df040107d0403bf240001ffc811efc811ef1cadf4da9f6150df15f0317df150df015f06250dff06df06250df001c6df0660b05df19f1e0ccf73f15f0417df64da90001ff37bdf0560001ff0f42df0e00cf01a2f15f5b0001ff15f010150df040107d0403bf6cfc211ef360001ffd1fa9f615f320df6d4f320df19fd4f1c6df84f606ff3f470001ff320dfd4fccf45f15f070001fff0f84f0aff42df320dfd4f56f0cf860001ff36f15f3af35f1af320dfd4f56fcaf3bf260001ff7ca9f6415f04015f06401af4001c6df0447c043bbdf0e0ba9df0ccf60cf0cf15f0d8f4d0cf0d8f00cf0cf1af0f42df00cf0d41df4c10001ff0207df1207df44020bdf7f0001ff20bdf440104020edf420edf0109111ef13bf6c311ef13bf11220df4411ef13bf63bf1120df7c0e13bf19111ef69111ef06ff3fab1220df120df1ccfccfc111ef13bf3afd8f35f6d8f119f220dff42df120df1e4f0cf370001ff73f11220df1b6fb6f5c11e4f4d1ddccfc5fccf1 175))) (by decide +kernel)
def Zgt : List Zi := Zl Ze 256 11 (unB 58 0x3c010207050304a2804081c140c12 2)
def ZpU : List Nat := [64,3709,1113,2988,3771,2486,15647427,1982,463,15705688,2811,3707]
set_option maxHeartbeats 0 in
lemma ZpV : Zc Zf Zgt := capStepP ZpU (by decide +kernel) Zkc (Zk 123 144 0 (Zb Zh 127 (unW 0x9111ef1b25df15cf2e160edf115f2e1dcf1e146fdf146fdf2e1f3ddf0e1850001ff141115f115f19b0001ff08adfd1f1ba9df11cddf1e1440001ff1086df11ac0001ff45f1440001ff1f42df1f3ddf11d0001ffc10001ff3bf110b05dfb05df5b0001ff11b05dfb05dfa9f1101060edf11c6df01010dcf1100a9f1a9f10110f3ddf0fb6df1410b05df40ba9df01cddf0010440001ff0207df107d0001ff003b0001ff0f42df0f3ddf0e0 22))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Ztl : List Zi := (Zgs ++ Zgt)
set_option maxRecDepth 16384 in
lemma Ztm : Zc Zf Ztl := (Za ZpT ZpV)
def Ztn : List Zi := [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]
def Zto : List Nat := [2208,1951,3254,1154,3673,1503,2144,15647427,2941,2438,15705688,3707]
set_option maxHeartbeats 0 in
lemma Ztp : Zc Zf Ztn := capStepP Zto (by decide +kernel) Ztm (Zk 123 17 0 (Zb Zh 44 (unW 0xf801ef070001ffdd678ddf80f220df80f5d0df220df120df6dcf120df0afdcf8cedf80f5d0dfdcfa2f61afa2f06f80f5d0df220df03adf120df0ccdfdcff3f19fe4f680f0af220dfb3f120dfdcfd1f6 10))) (by decide +kernel)
lemma Ztq : Zc Zf [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := Ztp

def T_raw : Nat := 508887990328557738
def wit : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.or, [4,0]⟩, ⟨.or, [7,6]⟩, ⟨.and, [2,5]⟩, ⟨.or, [2,6]⟩, ⟨.and, [0,3]⟩, ⟨.or, [11,9]⟩, ⟨.and, [10,4]⟩, ⟨.not, [13]⟩, ⟨.not, [12]⟩, ⟨.and, [14,5]⟩, ⟨.or, [15,16]⟩, ⟨.and, [17,8]⟩], 18⟩
lemma wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
lemma wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := Zkg wit_legal (by decide +kernel)
lemma upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
lemma lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact ZdE (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 1) (p1 := 9) (p2 := 41) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change ZS true stop_R stop_T 10; exact stop_L) (by decide) Ztq h hlt

end PEqualNP.Outside.V_meta_128864__k13_aux

theorem PEqualNP.Outside.V_meta_128864__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (508887990328557738 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (508887990328557738 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128864__k13_aux.upper, PEqualNP.Outside.V_meta_128864__k13_aux.lower⟩
