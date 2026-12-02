import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128675__k13_aux
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez, as used in the merged V_meta_127264__k13.lean
   (odinfree). Namespace and row payload changed. Counted-NOT split (ZH, ZcX, ZdX) added. -/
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
def Zcb (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
lemma ZY {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
lemma ZiY {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (Zcb d) b a := by
  rcases ZY h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, Zcb, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
lemma ZoK {u d} (h : allowed u d) : allowed u (Zcb d) ∧ Zcb (Zcb d) = d := by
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
private lemma ZdA {u target k S} (h : ZT u target k S) : ∀ a ∈ S, proper a := by
  induction h using ZT.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma ZoL {u target k S} (h : ZT u target k S) : S.card ≤ k + 1 := by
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
private lemma ZaD (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma Zaj (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma Zat (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
lemma Zan {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
lemma ZbI (a : Sig) : nrm false a = a := rfl
lemma Ztt (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, Zaj, Bool.not_true]
lemma ZoM {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
lemma ZiZ (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
lemma Zkp (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, Zaj, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, ZiZ]
lemma Zce {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
lemma ZkF {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact Zce h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
lemma ZaR (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
lemma ZoN (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply Zan
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ZaR, ha, hb, Zat, Zaj, Bool.and_true, Bool.and_false,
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
def ZaI (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma Zja (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Zan <;> intro i <;>
    simp only [Zat, Zaq, ZaD, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma ZqV : neg zero = one ∧ neg one = zero := by decide
private lemma ZcC {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma Zkq {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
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
  rcases ZcC ha with rfl | rfl | ⟨ham, hap⟩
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
  rcases ZcC hb with rfl | rfl | ⟨hbm, hbp⟩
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
lemma ZdB (a : Sig) : nrm true a ≠ one := by
  intro h
  have := Ztt a
  rw [h, ZaD] at this
  exact Bool.noConfusion this
lemma Zhf {u w a b} (d : Bool) (ha : ZaI u w a) (hb : ZaI u w b) :
    ZaI u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := Zkq (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold ZaI
    simp only [ZbI] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := ZoN d a b
    unfold ZaI
    rw [eq]
    exact Zkq e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨ZdB a, ZdB b⟩)
lemma ZaT {u w} {v : Sig} (h : v = zero ∨ v = one) : ZaI u w v := by
  refine Or.inr fun hp => ?_
  have := ZkF hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma ZcY {u} (w : List Sig) (i : Nat) : ZaI u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact ZaT (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
lemma ZqW {w a} (h : ZaI true w a) : ZaI true w (neg a) := by
  unfold ZaI
  rwa [Zkp]
def ZK (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma ZqX (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ZK g = false) :
    ZaI u (w.map (nrm u)) (gv w g) ∨ (ZK g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : ZaI u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply Zan
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ZaR, ZaD, Bool.and_true]; simp only [ite_true, ZaR, Zaq, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (ZaT (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (ZcY w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact Zhf d (ZcY w i) (ZcY w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact ZaT (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, ZqV]))
    | cons i l => exact ZqW (ZcY w i)
private lemma ZoO {u target} {w : List Sig} {z : Sig} {k S c} (h : ZT u target k S)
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
    · have hp := ZdA h z hm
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
private lemma ZoP (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (Zaq _).symm
  | some a => rfl
private lemma Ztu (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, ZoP]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact ZaD _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [ZaR]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact Zaq _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [ZaR]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [Zaj, Zaq]
    | cons a l => exact Zaj _ _
private lemma Zjb (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, Ztu i g w (hg g (List.mem_cons_self ..))]
abbrev Zy (R : Type) := R → Bool
def inv {R} (a : Zy R) : Zy R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Zy R) : Zy R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Zy R) : Zy R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def ZA {R} (a : Zy R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Zy R) : Nat := by
  classical exact if ZA a then 1 else 0
noncomputable def mass {R} (xs : List (Zy R)) : Nat := (xs.map cost).sum
def Zm {R} (u : Bool) (pool : List (Zy R)) (v : Zy R) : Prop :=
  v ∈ pool ∨ ZA v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Zy R)) := ∀ a ∈ xs, Zm u pool a
def ZG {R} (u : Bool) (roots : List (Zy R)) : Nat → List (Zy R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Zy R)) (a b : Zy R), ZG u roots p bank ∧ Zm u bank a ∧
      Zm u bank b ∧ c = combine op a b :: bank
lemma ZG.start {R u} {roots : List (Zy R)} : ZG u roots 0 roots := rfl
lemma ZG.two {R u} {roots : List (Zy R)} {p bank a b} (op : Bool) (h : ZG u roots p bank)
    (ha : Zm u bank a) (hb : Zm u bank b) : ZG u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
lemma ZG.ind {R u} {roots : List (Zy R)} {motive : ∀ p bank, ZG u roots p bank → Prop}
    (start : motive 0 roots ZG.start)
    (two : ∀ {p bank a b} (op : Bool) (h : ZG u roots p bank) (ha : Zm u bank a)
      (hb : Zm u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (ZG.two op h ha hb))
    {p bank} (h : ZG u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Zy R) : Nat → List (Zy R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Zy R) (rest : List (Zy R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
lemma Run.stop {R u} {goal : Zy R} : Run u goal 0 [goal] := List.Perm.refl _
lemma Run.perm {R u} {goal : Zy R} {s : Nat} {xs zs : List (Zy R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
lemma Run.two {R u} {goal : Zy R} {s : Nat} {a b : Zy R} {rest : List (Zy R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
lemma Run.ind {R u} {goal : Zy R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
lemma Zbj {R} (a : Zy R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
lemma Zhg {R} (a : Zy R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
lemma Zax {R} {a : Zy R} (h : ZA a) : ZA (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma ZaO {R} (a : Zy R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
lemma ZdO {R} (a : Zy R) : cost (inv a) = cost a := by
  have : ZA (inv a) ↔ ZA a := ⟨fun h => ZaO a ▸ Zax h, Zax⟩
  by_cases h : ZA a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬ZA (inv a) from fun x => h (this.mp x), ite_false]
lemma ZaS {R u} {bank : List (Zy R)} {a} (hu : u = true) (h : Zm u bank a) : Zm u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (ZaO a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (Zax h))
  · exact Or.inl h
lemma Zie {R} {a b : Zy R} (op) (h : ZA a) (g : ZA b) : ZA (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
lemma Zif {R u} (op) {a b : Zy R} {bank}
    (h : ZA a ∨ ZA b) (ha : Zm u bank a) (hb : Zm u bank b) : Zm u bank (combine op a b) := by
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
lemma ZaE {R u} {bank v} (w : Zy R) (h : Zm u bank v) : Zm u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
lemma ZkG {R u} (roots : List (Zy R)) {p bank a b} (op) (hp : ZG u roots p bank)
    (ha : Zm u bank a) (hb : Zm u bank b) :
    ∃ q next, ZG u roots q next ∧ Zm u next (combine op a b) ∧
      (∀ v, Zm u bank v → Zm u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : ZA a ∨ ZA b
  · refine ⟨p, bank, hp, Zif op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : ZA a <;> by_cases cb : ZA b
    · simp only [cost, ca, cb, Zie op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ZA a := fun h => c (Or.inl h)
    have cb : ¬ZA b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ZG.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => ZaE _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
lemma ZdY {R u} {bank : List (Zy R)} {d a b} (hd : allowed u d) (ha : Zm u bank a) (hb : Zm u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Zm u bank x ∧ Zm u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases ZY hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, ZaS hu hb, rfl, ZdO b⟩
  · exact ⟨false, inv a, b, rfl, ZaS hu ha, hb, ZdO a, rfl⟩
lemma ZdC {R u} (roots : List (Zy R)) {p bank a b} (d) (hd : allowed u d) (hp : ZG u roots p bank)
    (ha : Zm u bank a) (hb : Zm u bank b) :
    ∃ q next, ZG u roots q next ∧ Zm u next (comb d a b) ∧
      (∀ v, Zm u bank v → Zm u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := ZdY hd ha hb
  rw [e, ← cx, ← cy]
  exact ZkG roots op hp hx hy
lemma Zay {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
lemma contraction {R u} {goal : Zy R} (nc : ¬ZA goal) {s ws}
    (h : Run u goal s ws) (roots : List (Zy R)) {p bank}
    (hp : ZG u roots p bank) (hs : supply u bank ws) :
    ∃ q next, ZG u roots q next ∧ Zm u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := ZdC roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases Zay hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Zay hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := Zhg a (kept kb b rest) ka
    have hlen' := Zhg b rest kb
    rw [Zbj] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [Zbj, Zbj]
    omega
def observe (a : Sig) : Zy Row := fun r => bit r a
def table (f : Zy Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
lemma Zaz (f : Zy Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma Zbm (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact Zaz (observe v) ⟨j, hj⟩
lemma Zig (f : Zy Row) : observe (table f) = f := by funext r; exact Zaz f r
lemma Zkr (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact Zaj _ _
lemma Zgf (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, Zat, comb]; split_ifs <;> rfl
lemma Zcf {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
lemma ZaF {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
lemma ZaP (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma ZaJ (a b : Sig) (U : Finset Sig) :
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
lemma ZqY {u} {T : Sig} {k S} (h : ZT u T k S) (v : List Sig)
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
    have bm := ZaF kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := ZaF ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [ZaP, ZaP, er]
      exact ZaJ a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, Zcf, Zcf, Zgf] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
lemma ZoQ (f : Zy Row) : table (inv f) = neg (table f) := by
  rw [← Zbm (neg (table f)), Zkr, Zig]
lemma ZjY (d : Bool) (f g : Zy Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply Zan; intro r; rw [Zaz, ZaR, Zaz, Zaz]; cases d <;> rfl
lemma Zbn {u} {bank : List (Zy Row)} {a} (h : Zm u bank a) :
    ZaI u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply ZaT
    cases b
    · exact Or.inl (Zan fun i => (Zaz _ i).trans (Zaq i).symm)
    · exact Or.inr (Zan fun i => (Zaz _ i).trans (ZaD i).symm)
  · have := ZoQ a
    refine Or.inl ?_
    rw [← Zkp, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
lemma Zgg {u} {roots : List (Zy Row)} {p bank}
    (h : ZG u roots p bank) {T k S} (run : ZT u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ ZT u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using ZG.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, ZjY] at sub
    have rep := Zhf d (Zbn ha) (Zbn hb)
    obtain ⟨k', S', hk, run', sub'⟩ := ZoO (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def Zaf (a : Sig) : Bool := !(bit 0 a)
lemma Ztv {u} {w : List Sig} (h : w.all Zaf = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact ZoM (by have hw := List.all_eq_true.mp h a ha; simp only [Zaf, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
lemma ZkH {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : Zaf T = true) (nR : roots.all Zaf = true)
    (h : ZG u (roots.map observe) p bank) (hit : Zm u bank (observe T)) :
    ∃ k S, k ≤ p ∧ ZT u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := Zbn hit
  rw [Zbm] at hm
  unfold ZaI at hm
  rw [ZoM (by simp only [Zaf, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := Zgg h (ZT.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, Zbm, List.map_id']
  rw [e, Ztv nR] at hs
  exact hs
lemma ZaZ {u T k S} (h : ZT u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using ZT.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [Zat, Zat, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
lemma Zjc {u T k S} (h : ZT u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := ZaZ h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
lemma ZcD {u T k S} (h : ZT u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using ZT.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [Zat] at hp hn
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
def Zsz (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ZG u (roots.map observe) p bank → Zm u bank (observe T) → L ≤ p
def ZC (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬ZT u T k S
def ZcF (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
lemma ZdP {u roots T L} (hp : proper T) (nT : Zaf T = true) (nR : roots.all Zaf = true)
    (essential : ∀ a ∈ roots, ZcF T roots a)
    (noRun : ZC u T L roots.toFinset) : Zsz u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := ZkH hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact Zjc run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
lemma Zba {v : Sig} (hv : proper v) : ¬ZA (observe v) := by
  rintro ⟨b, h⟩
  have hr : ZaI false [] v := by
    apply ZaT
    cases b
    · exact Or.inl (Zan fun i => (congrFun h i).trans (Zaq i).symm)
    · exact Or.inr (Zan fun i => (congrFun h i).trans (ZaD i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
lemma ZoR (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
lemma ZkI (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def ZcG (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
lemma ZD (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
lemma ZR (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
lemma Zal (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
lemma ZaU (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
lemma nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
lemma ZaK (w p : Nat) : ZcG w (Nat.pow 2 p) = w.testBit p := by
  unfold ZcG
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [ZR, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [ZR, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
lemma Zgh (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply Zan; intro r; rw [Zat, ZD, ZD, ZD]
  by_cases h0 : o = 0
  · subst h0; exact ZR a b _
  by_cases h1 : o = 1
  · subst h1; exact Zal a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [ZaU, ZR]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [ZaU, ZR]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
lemma ZqZ (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
lemma ZoS : W full = one := by
  apply Zan; intro r; rw [ZD, ZaD]; revert r; decide +kernel
lemma ZcZ {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def Zah (R : List Nat) : List Sig := R.map fun i => W (xN i)
def ZN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Zsz u (Zah R) (W T) L
def Zv (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (Zah R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev ZAb (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ Zaf (W T) = true ∧ (Zah R).Nodup ∧ (Zah R).all Zaf = true ∧
  (∀ a ∈ Zah R, ZcF (W T) (Zah R) a) ∧ proper (W T)
lemma ZbJ {T R E} (h : Zv T R E = true) : ZAb T R := by
  simp only [Zv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ Zah R, ZcF (W T) (Zah R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [ZD, ZD]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [ZD, ZD]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (ZD 0 T).trans h0; simp only [Zaf, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (ZD 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [Zaf, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, Zaq, Zaq] at hd; exact hd rfl
      · intro hh; rw [hh, ZaD, ZaD] at hd; exact hd rfl
lemma ZAc {u T R E K} (hB : Zv T R E = true) (h : ZC u (W T) K (Zah R).toFinset) :
    ZN u R T (K + 1) := by
  have b := ZbJ hB
  exact ZdP b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
lemma Zbt : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def Zak (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma Zbk {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
lemma ZoT {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (Zak ws a b d ka kb).length ≤ cap →
      ZC u T (cap - 1) (Zak ws a b d ka kb).toFinset) :
    ZC u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using ZT.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := ZdA tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, Zbk (hn.erase _) b, Zbk hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [ZaP, ZaP, er, he, her]
      exact ZaJ a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := ZaF kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (Zak ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ZaF ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (Zak ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := ZoL tail
    have len : (Zak ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Zcg (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def Zac (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def ZP (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def Zab (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
lemma Zch (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zab rest a b z ka kb).map W).toFinset = (Zac rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [Zab, Zac, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
lemma ZdZ (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (Zab rest a b z ka kb).length = (Zac rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [Zab, Zac, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
lemma ZkJ {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ Zab rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [Zab, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
lemma Zhh {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (Zac rest a b z ka kb).Nodup) :
    ((Zab rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((Zab rest a b z ka kb).map W).toFinset.card = (Zac rest a b z ka kb).length := by
    rw [Zch, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, ZdZ]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
lemma ZbB : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (ZbB h)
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
lemma Zhi {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := Zjd h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => ZcZ (h2 x hx) (h2 y hy) e⟩
def Zq (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ZC u (W T) k (s.map W).toFinset
lemma Zp (u T k) : Zq u T k [] := fun _ h => by cases h
private lemma Zau {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || ZP z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || ZP z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact ZoS))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
lemma Zr {u R T E K W'} (hB : Zv T R E = true) (hI : Zq u T K W')
    (h : W'.contains (R.map xN) = true) : ZN u R T (K + 1) := by
  apply ZAc hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [Zah, List.map_map, Function.comp_def] using this
def Zl {R S : Type} (rows : S → R) (a : Zy R) : Zy S := fun r => a (rows r)
lemma Zih {R S : Type} (rows : S → R) (k : Bool) (a : Zy R) (ws) :
    (kept k a ws).map (Zl rows) = kept k (Zl rows a) (ws.map (Zl rows)) := by cases k <;> rfl
lemma Zbo {R S : Type} (rows : S → R) (d) (a b : Zy R) :
    Zl rows (comb d a b) = comb d (Zl rows a) (Zl rows b) := by unfold comb; split_ifs <;> rfl
lemma Zje {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (Zl rows goal) s (ws.map (Zl rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, Zih, Zbo] at ih ⊢; exact Run.two op hd ka kb ih
lemma Zea {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬ZA (Zl rows goal)) {roots : List (Zy S)} {p bank L}
    (hp : ZG u roots p bank) (hs : supply u bank (ws.map (Zl rows)))
    (hl : ∀ q bs, ZG u roots q bs → Zm u bs (Zl rows goal) → L ≤ q) :
    L + mass (ws.map (Zl rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (Zje rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev ZB := Nat × Nat × List Nat × Bool
def Zc (u : Bool) (R : List Nat) (T : Nat) (s : ZB) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ Zah R, Zm u (roots.map observe) (Zl f (observe a))) ∧
    ¬ZA (Zl f (observe (W T))) ∧
    ∀ p bank, ZG u (roots.map observe) p bank → Zm u bank (Zl f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def Zeb : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && Zeb xs
lemma ZoU {l : List Nat} (h : Zeb l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [Zeb, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def Zbu : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => Zbu vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
lemma Zci (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
lemma Zra (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    Zbu vs w r < 64 := by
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
lemma ZbC (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (Zbu vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [Zbu, ih _ _ hni, Zal, Zci, decide_eq_false hne, Bool.and_false, Bool.or_false]
lemma Zjf (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (Zbu vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [Zbu, List.getElem_cons_zero]
      rw [ZbC vs _ _ v hv_not, Zal, Zci, hw v (List.mem_cons_self ..), ZkI, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [Zbu, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [Zal, Zci, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def Zjg (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  Zeb vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := Zbu vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
lemma Zh {u R T E R' E' G d L vs w flip} (_hB : Zv T R E = true) (hB' : Zv G R' E' = true)
    (hL : ZN u R' G L) (h : Zjg u R T R' G d vs w flip = true) : Zc u R T (d, L, vs, flip) := by
  have b' := ZbJ hB'
  simp only [Zjg, ZoR, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := ZoU hnd
  let f : Row → Row := fun r => ⟨Zbu vs w r.val, Zra vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := ZD _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ Zah R, Zm u ((Zah R').map observe) (Zl f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : Zl f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, ZD, Zbt ⟨vs[j], hi6⟩ (f r), Zbt ⟨j, hj6⟩ r]
        exact Zjf vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : Zl f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, Zbt ⟨i, hi6⟩ (f r)]
        exact ZbC vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, Zah R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : Zl f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZD]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact Zba b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zl f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZD]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => Zba b'.2.2.2.2.2 (by rw [← ZaO (observe (W G))]; exact Zax hc)
  · cases flip
    · have obs : Zl f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZD]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zl f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZD]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := ZaS hu ha
      rw [ZaO] at ha'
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
  | c :: cs => Zjh u (bif Zcg u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def Zji (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Zy Row := Zl f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Zy Row)) (P : List Nat) : Prop := ∀ v ∈ P, Zm u bank (RF f v)
lemma ZbD (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := ZD _ _
lemma Zgi {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [ZD] at h; rw [ZbD, ZbD]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
lemma Zgj {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [ZbD]; exact Nat.zero_testBit _
lemma ZoV {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
lemma Zxd {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [ZD] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [ZbD, ZbD]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
lemma ZkK {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : ZA (RF f v) := by
      rw [← Zgi dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, Zgj]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, ZoV dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
lemma ZAd {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Zm u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← Zgi dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, Zgj]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, ZoV dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, Zxd dom] at e
    have e' := ZaS hu e; rwa [ZaO] at e'
lemma ZoW {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : Zcg u o = true) (hr : ZG u roots p bank) (hP : PS u f bank P)
    (ha : Zm u bank (RF f a)) (hb : Zm u bank (RF f b)) :
    ∃ next, ZG u roots (p + 1) next ∧ PS u f next P ∧ Zm u next (RF f (nb o a b)) ∧ ∀ v, Zm u bank v → Zm u next v := by
  obtain ⟨e, he, heq⟩ := ZqZ u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [Zgh, heq, Zgf, Zbo]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := ZdY (d := e) he ha hb
  refine ⟨_, ZG.two op hr hx hy, fun v hv => ZaE _ (hP v hv), ?_, fun v hv => ZaE _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
lemma Zks {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Zm u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, Zgj⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
lemma ZoX {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : ZG u roots p bank)
    (hP : PS u f bank P) : ∃ next, ZG u roots (p + cs.length) next ∧ PS u f next (Zjh u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, ZG u roots (p + 1) next ∧ PS u f next (bif Zcg u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : Zcg u c.1
      · refine ⟨_, ZG.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => ZaE _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := ZoW c.1 _ _ ho hr hP (Zks hP c.2.1) (Zks hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev ZQ := Nat × Nat × Nat × List Nat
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
def ZbK (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def Zgk (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : ZQ) : Bool :=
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
lemma ZbE {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Zm u bank (RF f v) :=
  ZAd dom hP (by simpa only [av, avD] using h)
lemma Zbv {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), Zao u d P l acc = some s0 →
      (∀ v ∈ l, Zm u bank (RF f v)) ∧ acc + sumc d l = s0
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
        obtain ⟨ih1, ih2⟩ := Zbv dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ZbE dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := Zbv dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ZbE dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
lemma Zkt {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, Zbj]; exact Nat.add_le_add (ZkK dom v) ih
lemma Zhj {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Zy Row)) :
    ZbK d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [ZbK, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (ZkK dom a) _
lemma Zku (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zac rest a b z ka kb).map observe).map (Zl f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [Zac, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def ZbY (u : Bool) (_R : List Nat) (T : Nat) (c : ZQ) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Zy Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬ZA (Zl f (observe (W T))) ∧ ZG u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, ZG u (roots.map observe) p bank → Zm u bank (Zl f (observe (W T))) → c.2.1 ≤ p
lemma ZoY {u R T c k rest a b o ka kb} (hc : ZbY u R T c) (ho : Zcg u o = true)
    (nd : (Zac rest a b (nb o a b) ka kb).Nodup)
    (h : Zgk u k rest a b (nb o a b) ka kb c = true) :
    ZC u (W T) k (Zac rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold Zgk at h
  cases hr0 : Zao u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := Zbv dom hP rest 0 s0 hr0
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
        (sumc c.1 rest + cn c.1 (nb o a b)) + (ZbK c.1 ka a + ZbK c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = ZbK c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = ZbK c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ZG u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Zm u bank' (RF f (nb o a b)) ∧
        (∀ v, Zm u bank v → Zm u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (ZbK c.1 ka a + ZbK c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := ZoW o a b ho hr hP (ZbE dom hP ha') (ZbE dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, ZbE dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((Zac rest a b (nb o a b) ka kb).map observe).map (Zl f)) := by
      rw [Zku]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Zm u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact ZbE dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact ZbE dom r2 (hka rfl)
        · exact kb' v hv
    have bound := Zea f (ZqY run _ nd rfl) nc r1 supp lo
    rw [Zku, Zbj] at bound
    have m1 := Zhj dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := Zhj dom kb b (rest.map (RF f))
    have m3 := Zkt dom rest
    have m4 := ZkK dom (nb o a b)
    omega
def ZL (u : Bool) (Z : List ZB) (c : Nat × List (Nat × Nat × Nat)) : ZQ :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, Zjh u (Zji s.1 s.2.2.1) c.2)
lemma Zs {u R T} {Z : List ZB} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, Zc u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ZL u Z), ZbY u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (Zji (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [Zgi dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := ZoX q.2 (ZG.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [ZL, Nat.zero_add] using b1, b2, lo⟩
def Zbe (_l : List Nat) (v : Nat) : Nat := v
lemma ZoZ : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (Zbe l a) = W (Zbe l b) → W a = W b := by
  intro l hl a b h
  exact h
def Zii (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
lemma ZkL {u T k} (l : List Nat) (hT : Zii T l = true) (s : List Nat)
    (h : ZC u (W T) k ((s.map (Zbe l)).map W).toFinset) : ZC u (W T) k (s.map W).toFinset := by
  rw [show (s.map (Zbe l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def Zw (q : KwD) : KwM := q
def ZkM (_T : Nat) (_q : KwD) : Bool := false
def Zpa (_l : List Nat) (_q : KwM) : Bool := false
lemma Zrb {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : ZkM T q = true) (h : Zpa l (Zw q) = true) : ZC false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
lemma ZcE (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
lemma Zgl (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := ZcE (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
lemma Zbf {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
lemma ZaL (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := Zgl b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
lemma ZdD {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
lemma Zjj {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [ZR, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
lemma ZdE {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← Zjj hv]
  rw [ZaL, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
lemma Zbb {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
lemma ZcH (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (ZU N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [ZU, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := ZcH N m x hx
    change x * (1 + ZU N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (ZU N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * ZU N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + ZU N m * x * 2 ^ N < 2 ^ N + ZU N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = ZU N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * ZU N m + 1) * 2 ^ N := by rw [Nat.mul_comm (ZU N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
lemma ZcI (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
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
      exact ZcI N m x hx i' j (by omega) hj
def Zai (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif ZcG w m then blkM else 0) (Nat.mul (Zai blkM pow2N w ms) pow2N)
lemma Zjk (N w : Nat) : ∀ P : List Nat,
    Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, Zai, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := Zjk N w ps
    simp only [List.map_cons, Zai, List.length_cons, Nat.succ_mul, ZaK]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
lemma Zjl (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, Zai, Zal, ZaK]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact Zjl N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def ZO (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif ZcG w m then 1 else 0) (Nat.mul (ZO w ms) 2)
lemma ZbZ (w : Nat) : ∀ Q : List Nat, ZO w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, ZO, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := ZbZ w qs
    simp only [List.map_cons, ZO, List.length_cons, Nat.pow_succ, ZaK]
    change ((bif w.testBit q then 1 else 0) ||| (ZO w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
lemma ZdF (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (ZO w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, ZO, Zal, ZaK]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (ZO w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (ZO w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show ZO w (qs.map (Nat.pow 2)) * 2 = ZO w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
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
      change (ZO w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show ZO w (qs.map (Nat.pow 2)) * 2 = ZO w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact ZdF w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
lemma Zgm {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ZC uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := Zbb hlt hne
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
  · obtain ⟨v, hv, hvp, hvq⟩ := ZcD run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZD]; exact hpi.2) (by rw [ZD]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [ZD] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := ZaZ run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZD, ZD, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [ZD, ZD]; exact hw0 x hx
def Zcj : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: Zcj 15 [x] xs
  | n + 1, acc, x :: xs => Zcj n (x :: acc) xs
def Ze (l : List α) : List (List α) := Zcj 16 [] l
lemma Zpb {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ Zcj k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold Zcj at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold Zcj at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold Zcj at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
lemma Zpc {l b : List α} {x : α} (hb : b ∈ Ze l) (hx : x ∈ b) : x ∈ l := by
  rcases Zpb hb hx with h | h
  · cases h
  · exact h
def Zbw (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
lemma ZcJ {l : List α} {i : Nat} {x : α} (h : Zbw (Ze l) i = some x) : x ∈ l := by
  unfold Zbw at h
  cases hb : nth (Ze l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact Zpc (ZbB hb) (ZbB h)
abbrev ZI := List ZQ × List KwD × List (List Nat) × List Nat × List Nat
def ZI.cuts (t : ZI) : List ZQ := t.1
def ZI.kws (t : ZI) : List KwD := t.2.1
def ZI.perms (t : ZI) : List (List Nat) := t.2.2.1
def ZI.mts (t : ZI) : List Nat := t.2.2.2.1
def ZI.xts (t : ZI) : List Nat := t.2.2.2.2
def Zec (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List ZQ)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match Zbw cuts i with
    | some c => Zgk u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match Zbw kwms (Nat.sub i n0) with
      | some q => Zpa (Zab rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), Zbw nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := Zab rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => ZP w s) else kd.all (fun w => ZP (Zbe l w) s))
    | _, _ => false
def ZS : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match ZS ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def Zbx (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZQ)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if Zec u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def Zaa (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZQ)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match Zbx u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match Zbx u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match Zbx u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  Zbx u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def ZaA (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZQ)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZP z0 s then some hs
      else Zaa true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || ZP z1 s then some hs1
      else Zaa true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || ZP z2 s then some hs2
      else Zaa true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || ZP z3 s then some hs3
    else Zaa true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZP z0 s then some hs
      else Zaa false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || ZP z1 s then some hs1
    else Zaa false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def ZdQ (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZQ)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => ZdQ u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def Zgn (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZQ)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match ZdQ u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => Zgn u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def Zxe (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := Zai blkM pow2N w PM
  let vw := Nat.mul (ZO w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def ZkN (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZQ)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(ZP T s)) then none
  else
    let winfo := s.map (Zxe u blkM pow2N repM allM PM QM)
    Zgn u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (ZS winfo) 0 hs
def ZbL (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZQ)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match ZkN u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => ZbL u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev ZF (u : Bool) (R : List Nat) (T : Nat) (t : ZI) : Prop :=
  (∀ c ∈ t.cuts, ZbY u R T c) ∧ t.kws.all (ZkM T) = true ∧ t.perms.all (Zii T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def Zed (T : Nat) (t : ZI) : Bool :=
  t.kws.all (ZkM T) && t.perms.all (Zii T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
lemma Zz {u R T t} (hc : ∀ c ∈ t.cuts, ZbY u R T c) (h : Zed T t = true) : ZF u R T t := by
  simp only [Zed, ZoR, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
lemma ZkO {u R T t k next o rest a b ja jb i} (ht : ZF u R T t)
    (hn : ∀ s ∈ next, ZC u (W T) k (s.map W).toFinset)
    (ho4 : Zcg u o = true) (nk : (Zac rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zab rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : Zec u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Ze t.cuts) (Ze (t.kws.map Zw)) t.perms (Ze next) rest a b (nb o a b) ja jb i = true) :
    ZC u (W T) k (Zac rest a b (nb o a b) ja jb).toFinset := by
  unfold Zec at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : Zbw (Ze next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ Zab rest a b (nb o a b) ja jb, ZP (Zbe l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (ZbB hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [Zii, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← Zch]
          apply ZkL l hsym
          have hsub : (((Zab rest a b (nb o a b) ja jb).map (Zbe l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((Zab rest a b (nb o a b) ja jb).map (Zbe l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (Zbe l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, ZoZ l hlt5 he⟩
            exact hgen _ (Zhh nk)
          have hcard : (s.map W).toFinset.card ≤ (((Zab rest a b (nb o a b) ja jb).map (Zbe l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (ZcJ hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : Zbw (Ze (t.kws.map Zw)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← Zch]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (ZcJ hg)
          have hqok : ZkM T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (Zab rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [ZdZ]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [Zac, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact Zrb (Zhh nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : Zbw (Ze t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact ZoY (ht.1 q (ZcJ hg)) ho4 nk hi
def ZaV (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ZJ (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
lemma Zee (u : Bool) (P Q : List Nat) : ZJ u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
lemma ZW {u P Q m1 m2 l1 l2} (h1 : ZJ u P Q m1 l1) (h2 : ZJ u P Q m2 l2) :
    ZJ u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [Zal, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
lemma ZaB {u P Q x} (hx : ZaV u P Q x) : ZJ u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
lemma Ztw (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (ZO w (Q.map (Nat.pow 2))) (ZU Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    ZaV u P Q (w, Zai (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (Zai (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (Zai (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (ZO w (Q.map (Nat.pow 2))) (ZU N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := Zjk N w P
  have hvw : vw < 2 ^ (M * N) := ZcH N M (ZO w (Q.map (Nat.pow 2))) (ZbZ w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact ZdD
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := Zjl N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [ZcI N M (ZO w (Q.map (Nat.pow 2))) (ZbZ w Q) i j hi hj, ZdF w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, ZdE hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, ZR, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, ZaU, etu, etv']
    simp only [↓reduceIte]
lemma Zhk (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, ZaV u P Q x) →
    ZJ u P Q ((ZS ws).headD 0) (ws.map Prod.fst)
  | [], _ => Zee u P Q
  | x :: xs, hxs => by
    have ih := Zhk u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := ZaB (hxs x (List.mem_cons_self ..))
    unfold ZS
    cases hs : ZS xs with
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
lemma Zef {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ZJ u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
lemma Zeg {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ZJ u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ ZdD
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [ZR, ZdE hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [ZaU, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
lemma Zav (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (Zac rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [Zac, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
lemma Zck {u : Bool} {R : List Nat} {T0 : Nat} {t : ZI} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : ZF u R T0 t) (hn : ∀ sx ∈ next, ZC u (W T0) k (sx.map W).toFinset)
    (ho4 : Zcg u o = true) (nk : (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zab (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : ZJ u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : Zbx u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Ze t.cuts) (Ze (t.kws.map Zw)) t.perms (Ze next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    ZC u (W T0) k (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold Zbx at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : Zec u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Ze t.cuts) (Ze (t.kws.map Zw)) t.perms (Ze next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact ZkO ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact Zgm ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
lemma Zjm {u : Bool} {R : List Nat} {T0 : Nat} {t : ZI} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : ZF u R T0 t) (hn : ∀ sx ∈ next, ZC u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : ZJ u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : ZJ u t.mts t.xts kaM [a]) (hkb : ZJ u t.mts t.xts kbM [b])
    (hkz : ZJ u t.mts t.xts kz [nb o a b])
    (hchk : Zaa u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Ze t.cuts) (Ze (t.kws.map Zw)) t.perms (Ze next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    ZC u (W T0) k (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : Zcg u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [Zcg, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (Zac (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := ZaF jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, ZaF ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases Zay hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases Zay h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ Zab (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases ZkJ hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold Zaa at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := Ze t.cuts
  set kwms := Ze (t.kws.map Zw)
  set nx := Ze next
  set m0 := Nat.lor kRest kz
  cases h1 : Zbx u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : Zbx u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : Zbx u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact Zck ht hn opk nk sub rlen_eq hfit (ZW hkR hkz) (Zav (prefWs ++ bsWs) a b z false false) hchk
        · exact Zck ht hn opk nk sub rlen_eq hfit (by have h := ZW (ZW hkR hkz) hkb; rwa [List.append_assoc] at h) (Zav (prefWs ++ bsWs) a b z false true) h3
        · exact Zck ht hn opk nk sub rlen_eq hfit (by have h := ZW (ZW hkR hkz) hka; rwa [List.append_assoc] at h) (Zav (prefWs ++ bsWs) a b z true false) h2
        · exact Zck ht hn opk nk sub rlen_eq hfit (by have h := ZW (ZW hkR hkz) (ZW hka hkb); rwa [List.append_assoc] at h) (Zav (prefWs ++ bsWs) a b z true true) h1
lemma ZjZ {u : Bool} {R : List Nat} {T : Nat} {t : ZI} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : ZF u R T t) (hn : ∀ sx ∈ next, ZC u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : ZaV u t.mts t.xts (a, ua, va, kaM)) (hb : ZaV u t.mts t.xts (b, ub, vb, kbM))
    (hkR : ZJ u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : ZaA u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Ze t.cuts) (Ze (t.kws.map Zw)) t.perms (Ze next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    ZC u (W T) k (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    Zjm ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (ZaB ha) (ZaB hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold ZaA at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZP (Nat.land a b) s then some hs
        else Zaa false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Ze t.cuts) (Ze (t.kws.map Zw)) t.perms (Ze next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := Zau hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZP (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := Zef (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [ZR, ZR, Zal, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ZR, ZR]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := Zau hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZP (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := Zef (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [ZR, Zal, ZR, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [Zal, Zal]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZP (Nat.land a b) s then some hs
        else Zaa true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Ze t.cuts) (Ze (t.kws.map Zw)) t.perms (Ze next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZP (Nat.lor a b) s then some hs1
          else Zaa true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (Ze t.cuts) (Ze (t.kws.map Zw)) t.perms (Ze next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZP (Nat.xor a (Nat.land a b)) s then some hs2
            else Zaa true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (Ze t.cuts) (Ze (t.kws.map Zw)) t.perms (Ze next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := Zau hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZP (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := Zeg (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [ZR, ZR]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := Zau hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZP (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := Zeg (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [Zal, Zal]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := Zau hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZP (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := Zeg (u := true) (z := nb 2 a b) (@Zbf ua ub _ ha.1) (@Zbf va vb _ ha.2.1) (fun i j hi hj => by
              rw [ZaL, ZaL, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [ZaU, ZR, ZaU, ZR]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := Zau hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || ZP (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := Zeg (u := true) (z := nb 3 a b) (@Zbf ub ua _ hb.1) (@Zbf vb va _ hb.2.1) (fun i j hi hj => by
              rw [ZaL, ZaL, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [ZaU, ZR, ZaU, ZR]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
lemma Zkv {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZQ)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaV u P Q x) → ZJ u P Q prefK prefWs →
    ZdQ u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (ZS ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      ZJ u P Q kRest (pW ++ bW) ∧
      ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaV u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, ZaV u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := Zhk u P Q tl htl
      unfold ZdQ at hgo
      cases hst : ZS tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZS l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZS; cases ZS tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZS (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZS; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ZJ u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := ZW hkP hsf_cov
        cases hpk_eq : ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : ZJ u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZW (ZaB hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : ZdQ u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (ZS tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
lemma Ztx {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZQ)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaV u P Q x) → ZJ u P Q prefK prefWs →
    Zgn u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (ZS ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZJ u P Q kRest (pW ++ bW) ∧
        ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZJ u P Q kRest (pW ++ bW) ∧
        ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaV u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, ZaV u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold Zgn at hgo
      cases hst : ZS tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZS l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZS; cases ZS tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZS (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZS; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : ZdQ u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : ZdQ u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (ZS tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := Zkv tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := Zkv tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : ZJ u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZW (ZaB hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : Zgn u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (ZS tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
lemma Zxf {u R T E t k next s hs hs_out} (hB : Zv T R E = true) (ht : ZF u R T t)
    (hn : ∀ sx ∈ next, ZC u (W T) k (sx.map W).toFinset)
    (h : ZkN u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Ze t.cuts) (Ze (t.kws.map Zw)) t.perms (Ze next) s hs = some hs_out) :
    ZC u (W T) (k + 1) (s.map W).toFinset := by
  have b := ZbJ hB
  unfold ZkN at h
  dsimp only at h
  cases hpre : asc s && !(ZP T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := Zhi ha
    have lt := (Zjd ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := ZcZ (lt x hx) b.1 e; subst this
      have : ZP x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (Zxe u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (ZU t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, ZaV u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact Ztw u t.mts t.xts (lt w hw)
    apply ZoT ndW hTm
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
    have hgo' : Zgn u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (Ze t.cuts) (Ze (t.kws.map Zw)) t.perms (Ze next)
        s [] winfo s (ZS winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := Ztx winfo s [] 0 hs hs_out hfst.symm hwinfo (Zee u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        ZaV u t.mts t.xts (p1, u1, v1, k1) → ZaV u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ZJ u t.mts t.xts kRest (pW ++ bW) →
        ZaA u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Ze t.cuts) (Ze (t.kws.map Zw)) t.perms (Ze next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ZC u (W T) k (Zac (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact ZjZ ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold Zak at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (Zgh d a c) fits
      have e : (Zak (s.map W) (W a) (W c) d ka kb).toFinset = (Zac (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold Zak Zac; rw [Zgh]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold Zak at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := ZoK hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [Zgh]; exact (ZiY hd _ _).symm) fits
      have e : (Zak (s.map W) (W a) (W c) d ka kb).toFinset = (Zac (pW ++ bW) c a (nb (Zcb d) c a) kb ka).toFinset := by
        unfold Zak Zac; rw [Zgh, ZiY hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
lemma ZcK {u R T E t k next} (hB : Zv T R E = true) (ht : ZF u R T t)
    (hn : ∀ sx ∈ next, ZC u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    ZbL u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Ze t.cuts) (Ze (t.kws.map Zw)) t.perms (Ze next) Ws hs = true →
    Zq u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold ZbL at hl
    cases h1 : ZkN u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (Ze t.cuts) (Ze (t.kws.map Zw)) t.perms (Ze next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact Zxf hB ht hn h1
      · exact ZcK hB ht hn ss hs' hl st hst
def Zpd (t : ZI) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ZU t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ZE (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : ZI)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List ZQ)) (kwms : List (List KwM)) : Prop :=
  Zv T R E = true ∧ ZF u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = ZU t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = Ze t.cuts ∧ kwms = Ze (t.kws.map Zw)
lemma Zu {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : Zv T R E = true) (ht : ZF u R T t)
    (hc : Zpd t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    ZE u R T E t n0 n1 blkM M N pow2N repM allM PM QM (Ze t.cuts) (Ze (t.kws.map Zw)) := by
  simp only [Zpd, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
lemma Zi {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : ZE u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : Zq u T k next) (hnl : nl = next.length) (hnx : nx = Ze next)
    (h : ZbL u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    Zq u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact ZcK hB ht hI Wpart hs h
def Zeh (cs : List (List Nat)) (i : Nat) : Nat :=
  match Zbw cs i with | some v => v | none => 0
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
def Zgo (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => Zgo v n (v :: acc)
def Zby (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := Zeh pal b
      Zby pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := Zeh pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        Zby pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            Zby pal prev n rest2 (Zgo prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else Zby pal prev n rest (Zgo prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := Zeh pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            Zby pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            Zby pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            Zby pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            Zby pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def Zb (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  Zby pal 0 tokens (Zjn ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ZX : List Sig := Zah [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (ZX.getD i.val zero)
lemma Zty : List.ofFn (fun i : Fin 6 => ZX.getD i.val zero) = ZX := rfl
lemma sampled (r : Row) : List.ofFn (sample r) = ZX.map (bit r) := by rw [← Zty, List.map_ofFn]; rfl
lemma Zpe : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
lemma Zhl (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (ZD r (xN 0)).trans (Zbt 0 r)
  | ⟨1, _⟩ => exact (ZD r (xN 1)).trans (Zbt 1 r)
  | ⟨2, _⟩ => exact (ZD r (xN 2)).trans (Zbt 2 r)
  | ⟨3, _⟩ => exact (ZD r (xN 3)).trans (Zbt 3 r)
  | ⟨4, _⟩ => exact (ZD r (xN 4)).trans (Zbt 4 r)
  | ⟨5, _⟩ => exact (ZD r (xN 5)).trans (Zbt 5 r)
lemma Zpf (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (Zhl r)
  rw [he]; exact Zpe r
lemma Zjo (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [ZD]; simp only [fOf, Zpf]
lemma Zkw (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates ZX).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← ZoP, Zjb _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def Zij (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
lemma Zjp (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (Zij b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [Zhl]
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
lemma Zka (x : Fin 6 → Bool) :
    sample (Zij (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [Zjp]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
lemma Zkb {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates ZX).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates ZX).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← Zka x]
  change (C.wires (List.ofFn (sample (Zij (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← Zkw C h C.output (Zij (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', Zjo]
lemma Zpg (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
lemma ZaG (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact Zpg g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma Zbc (gs : List Gate)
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
private lemma Zei (gs : List Gate) (h : gs.countP ZK = 1) :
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
private lemma ZbM (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma ZbN (p q : Nat) (hle : p &&& q = p) :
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
private lemma Zej {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma Zbp (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
def ZkP (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
def ZH (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ ZH T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        ZH T n k (m - 1) (insert (neg a) U))
lemma ZH.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, ZH T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
lemma ZH.stop' {T : Sig} (n k m : Nat) (hp : proper T) : ZH T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
lemma ZH.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : ZH T n k m (insert (bin d a b) U)) :
    ZH T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZH.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : ZH T n k m (insert (neg a) U)) : ZH T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZH.mono {T : Sig} : ∀ {n k m S}, ZH T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → ZH T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
lemma ZH.proper_mem {T : Sig} {n k m S} (h : ZH T n k m S) : ∀ x ∈ S, proper x := by
  refine ZH.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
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
lemma ZH.size {T : Sig} {n k m S} (h : ZH T n k m S) : S.card ≤ k + 1 := by
  refine ZH.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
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
lemma ZH.diff {T : Sig} {n k m S} (h : ZH T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine ZH.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [Zat, Zat, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [Zaj, Zaj, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
lemma Zda {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [Zat] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
lemma ZH.markov {T : Sig} {n k m S} (h : ZH T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine ZH.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (Zda hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (Zda hd h12) (Zda hd h23) (Zda hd h34)⟩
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
        · rw [Zaj, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [Zaj, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this
noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (Zl f (observe s))
lemma ZaW (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (Zl f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
lemma ZcL (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (Zl f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
lemma Zar (f : Row → Row) (a : Sig) :
    Zl f (observe (neg a)) = inv (Zl f (observe a)) := by
  rw [Zkr]; rfl
lemma ZH.contract {T : Sig} {n k m S} (h : ZH T n k m S) (f : Row → Row)
    (nc : ¬ZA (Zl f (observe T))) :
    ∀ {roots : List (Zy Row)} {p bank}, ZG true roots p bank →
      (∀ s ∈ S, Zm true bank (Zl f (observe s))) →
      ∃ q next, ZG true roots q next ∧ Zm true next (Zl f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine ZH.ind (motive := fun k _ S => ∀ {roots : List (Zy Row)} {p bank}, ZG true roots p bank →
      (∀ s ∈ S, Zm true bank (Zl f (observe s))) →
      ∃ q next, ZG true roots q next ∧ Zm true next (Zl f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := ZdC roots d (Or.inl hd) hp ha hb
    rw [← Zbo, ← Zgf] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Zm true n1 (Zl f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [ZcL f hu] at le2
    have m1 := ZaW f a (insert b U)
    have m2 := ZaW f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Zm true bank (Zl f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [Zar]; exact ZaS rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [ZcL f hu, Zar, ZdO] at le2
    have m1 := ZaW f a U
    exact ⟨q, nx, r2, hT, by omega⟩
def ZaM (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
lemma Zek {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply Zan; intro r; rw [Zaj, ZD, ZD, ZaU]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
lemma Zdb {T Tp : Nat} (h : ZaM T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [ZaM, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, Zek])
lemma Zhm {T Tp : Nat} (h : ZaM T Tp = true) (f : Row → Row) {bank : List (Zy Row)}
    (ha : Zm true bank (Zl f (observe (W T)))) : Zm true bank (Zl f (observe (W Tp))) := by
  rcases Zdb h with e | e
  · rwa [← e]
  · rw [e, Zar] at ha
    have := ZaS rfl ha; rwa [ZaO] at this
lemma Zxg {T Tp : Nat} (h : ZaM T Tp = true) (f : Row → Row)
    (nc : ¬ZA (Zl f (observe (W Tp)))) : ¬ZA (Zl f (observe (W T))) := by
  rcases Zdb h with e | e
  · rwa [e]
  · rw [e, Zar]; intro hc; exact nc (ZaO (Zl f (observe (W Tp))) ▸ Zax hc)
def ZbF (k : Nat) (l : List Nat) (c : ZQ) : Bool :=
  match Zao true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma ZkQ (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
lemma Zrc {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : ZQ} (hc : ZbY true R Tp c) (hr : ZaM T Tp = true)
    (nd : (l.map W).Nodup) (h : ZbF k l c = true) : ∀ n m, ¬ZH (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold ZbF at h
  cases hr0 : Zao true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := Zbv dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Zm true bank (Zl f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (Zxg hr f nc) hreach hs
    have hb := lo q nx r2 (Zhm hr f hT)
    rw [ZkQ f nd] at le2
    have := Zkt dom l
    omega
def tbP (w r : Nat) : Bool := ZcG w (Nat.pow 2 r)
lemma Zph (w r : Nat) : tbP w r = w.testBit r := ZaK w r
def Zdc (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma Zjr {T k m p q : Nat} {l : List Nat} (h : Zdc T m p q l = true) :
    ∀ n, ¬ZH (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [Zdc, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, Zph] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, tp⟩, tq⟩, hl⟩ := h
  let r : Row := ⟨p, hp⟩
  let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (ZD r T).trans tp
  have ts : bit s (W T) = false := (ZD s T).trans tq
  cases hm : Nat.beq m 0
  · obtain ⟨v, hv, hne⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have c := hl x hx
    simp only [hm, Bool.cond_false, beq_iff_eq] at c
    exact hne (by rw [ZD, ZD]; exact c)
  · have lr : LeS (l.map W).toFinset r s := by
      intro e he hre
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have c := hl x hx
      simp only [hm, Bool.cond_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rw [ZD] at hre ⊢
      rcases c with c | c
      · change x.testBit p = true at hre; rw [c] at hre; exact Bool.noConfusion hre
      · exact c
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def Zcc (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
lemma Zhn {T k m c : Nat} {l : List Nat} (h : Zcc T m c l = true) :
    ∀ n, ¬ZH (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [Zcc, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, Zph, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, t1⟩, t2⟩, t3⟩, t4⟩, hl⟩ := h
  have l64 : ∀ x, x % 64 < 64 := fun x => Nat.mod_lt _ (by omega)
  let r1 : Row := ⟨c % 64, l64 _⟩
  let r2 : Row := ⟨c / 64 % 64, l64 _⟩
  let r3 : Row := ⟨c / 4096 % 64, l64 _⟩
  let r4 : Row := ⟨c / 262144 % 64, l64 _⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [ZD] at hre ⊢; exact hij x hx hre
  have imp : ∀ {a b : Bool}, (a = false ∨ b = true) → a = true → b = true := by
    intro a b h ha; rcases h with h | h
    · rw [ha] at h; exact Bool.noConfusion h
    · exact h
  exact (run.markov).2 hm r1 r2 r3 r4
    (le r1 r2 fun x hx => imp (hl x hx).1.1) (le r2 r3 fun x hx => imp (hl x hx).1.2) (le r3 r4 fun x hx => imp (hl x hx).2)
    ((ZD _ _).trans t1) ((ZD _ _).trans t2) ((ZD _ _).trans t3) ((ZD _ _).trans t4)
def ZkR (T p q : Nat) : Bool := Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q)
def Zik (m p q : Nat) (l : List Nat) : Bool :=
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma Zrd {T m p q : Nat} {l : List Nat} (h1 : ZkR T p q = true) (h2 : Zik m p q l = true) :
    Zdc T m p q l = true := by
  unfold Zdc; unfold ZkR at h1; unfold Zik at h2; rw [h1, h2]; rfl
def Zjs (T c : Nat) : Bool :=
  tbP T (c % 64) && !(tbP T (c / 64 % 64)) && tbP T (c / 4096 % 64) && !(tbP T (c / 262144 % 64))
def Zel (m c : Nat) (l : List Nat) : Bool :=
  Nat.ble m 1 && l.all (fun e => (!(tbP e (c % 64)) || tbP e (c / 64 % 64)) && (!(tbP e (c / 64 % 64)) || tbP e (c / 4096 % 64)) &&
    (!(tbP e (c / 4096 % 64)) || tbP e (c / 262144 % 64)))
lemma Zpi {T m c : Nat} {l : List Nat} (h1 : Zjs T c = true) (h2 : Zel m c l = true) :
    Zcc T m c l = true := by
  unfold Zjs at h1; unfold Zel at h2; unfold Zcc
  simp only [Bool.and_eq_true] at h1 h2 ⊢
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  exact ⟨⟨⟨⟨⟨b1, a1⟩, a2⟩, a3⟩, a4⟩, b2⟩
def ZaX (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: ZaX w xs
def Zdd (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || ZP z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def Zde (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif ZP z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def Zbl (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then Zdd s k m a b (ZaX b (ZaX a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => Zde s k m a (ZaX a s)) else [])
abbrev Zj := List Nat × Nat × Nat
def Zbd (T : Nat) (cuts : List ZQ) (D : List Zj) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => ZbF k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => ZP x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then Zdc T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => Zcc T m c kid
  | none => false
def Zdf (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then Zik m (c / 64) (c % 64) kid else Zel m (c - 4096) kid)
def Zdg (T : Nat) (CP : List Nat) : Bool :=
  CP.all (fun c => bif Nat.blt c 4096 then ZkR T (c / 64) (c % 64) else Zjs T (c - 4096))
def Zap (T : Nat) (cuts : List ZQ) (D : List Zj) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || Zdf T CP kid m then Zap T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif Zbd T cuts D CH kid k m h then Zap T cuts D CH CP ks hs' else none
def Zcl (T : Nat) (cuts : List ZQ) (D : List Zj) (CH CP : List Nat) (e : Zj) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZP T e.1) then Zap T cuts D CH CP (Zbl e.1 e.2.1 e.2.2) hs else none
def ZcX (T : Nat) (cuts : List ZQ) (D : List Zj) (CH CP : List Nat) : List Zj → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match Zcl T cuts D CH CP e hs with
    | none => false
    | some hs' => ZcX T cuts D CH CP es hs'
def ZsA (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else Zeh WS (c % B - 1) :: ZsA WS B f (c / B)
def Zo (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List Zj :=
  cs.map (fun c => (ZsA WS B 16 (c / 4), t - c % 4, c % 4))
def unW (n : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => n % 18446744073709551616 :: unW (n / 18446744073709551616) f
def unB (b x : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => x % 2 ^ b :: unB b (x / 2 ^ b) f
def Zn (nc nD : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | p, h :: hs =>
    bif Nat.ble 1048576 h then (nc + (p + (h - 1048576) - 128)) :: Zn nc nD (p + (h - 1048576) - 128) hs
    else h :: Zn nc nD (bif Nat.ble nc h && Nat.blt h (nc + nD) then h - nc else p) hs
def ZsB (T : Nat) (e : Zj) : Prop := ∀ n, ¬ZH (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def Zd (T : Nat) (D : List Zj) : Prop := ∀ e ∈ D, ZsB T e
lemma Zem (T : Nat) : Zd T [] := fun _ h => by cases h
lemma Za {T D1 D2} (h1 : Zd T D1) (h2 : Zd T D2) : Zd T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
lemma ZbG {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    Zap T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || Zdf T CP x.1 x.2.2) = true ∨
      ∃ h, Zbd T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold Zap at hc
    cases he : (Nat.blt (k + 1) kid.length || Zdf T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : Zbd T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact ZbG ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact ZbG ks hs r hc x hx
lemma Zre {R : List Nat} {Tp T : Nat} {cuts : List ZQ} {D : List Zj} {CH CP : List Nat}
    (hraw : ZaM T Tp = true) (hcuts : ∀ x ∈ cuts, ZbY true R Tp x) (hD : Zd T D) (hH : Zdg T CP = true)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || Zdf T CP kid m) = true ∨ ∃ h, Zbd T cuts D CH kid k m h = true) :
    ∀ n, ¬ZH (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, hcm, hc⟩ := List.any_eq_true.mp h
      have hh := List.all_eq_true.mp hH c hcm
      cases hb : Nat.blt c 4096
      · rw [hb] at hc hh; exact Zhn (Zpi hh hc) n run
      · rw [hb] at hc hh; exact Zjr (Zrd hh hc) n run
  unfold Zbd at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact Zhn h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact Zjr h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (ZbB hn)
        have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have := hsub x hx
          simp only [ZP, List.any_eq_true] at this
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
      exact Zrc (hcuts c (ZbB hn)) hraw nd h n m run
lemma Zcm {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (ZaX w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := Zcm hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [ZaX, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (ZcZ (h x (List.mem_cons_self ..)) hw h')
      simp only [ZaX, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
lemma Zjt (w : Nat) : ∀ (l : List Nat), ∀ x ∈ ZaX w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold ZaX at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (Zjt w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
lemma Zpj {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
lemma Zkx {z : Nat} {s : List Nat} (h : z ∈ s) : ZP z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
lemma Zrf (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
lemma Zju {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : ZP z s = false := by
  cases hm1 : ZP z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)
lemma ZkS {R : List Nat} {Tp T : Nat} {cuts : List ZQ} {D : List Zj} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaM T Tp = true) (hcuts : ∀ x ∈ cuts, ZbY true R Tp x) (hD : Zd T D) (hH : Zdg T CP = true)
    {e : Zj} {hs r : List Nat} (h : Zcl T cuts D CH CP e hs = some r) : ZsB T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold Zcl at h
  cases hst : (asc s && !(ZP T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := Zhi hasc
  have s64 := (Zjd hasc).2
  have allk := ZbG _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ Zbl s k m, (x.1.map W).Nodup → ∀ n, ¬ZH (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => Zre hraw hcuts hD hH nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcZ (s64 a ha) hT ea] at ha
    rw [Zkx ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcZ (s64 a ha) hT ea] at ha
    rw [Zkx ha] at hTs; exact Bool.noConfusion hTs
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
        rw [Zgh]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, Zpj hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := ZaX y (ZaX x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := Zcm (s64 x hx) s s64'
        have h2 := Zcm (s64 y hy) (ZaX x s) (fun t ht => s64 t (Zjt _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ Zbl s k m := by
        unfold Zbl
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold Zdd
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || ZP (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, ZoS])⟩, Zju hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, Zcf, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [Zbk (swnd.erase _), Zbk swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (ZcZ (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, ZaP, ZaP, restS, Zeq]
        congr 1
        exact ZaJ (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, ZaF ka _ _ (ZaF kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases Zay hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases Zay hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases Zay hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := Zek.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := ZaX a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := Zcm (s64 a ha) s s64'
    have kmem : kid ∈ Zbl s k m := by
      unfold Zbl
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold Zde
      dsimp only; rw [Zju hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, Zcf, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, ZaP, Zbk swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact Zrf (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, ZaF ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases Zay hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
lemma Zjv {R : List Nat} {Tp T : Nat} {cuts : List ZQ} {D : List Zj} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaM T Tp = true) (hcuts : ∀ x ∈ cuts, ZbY true R Tp x) (hD : Zd T D) (hH : Zdg T CP = true) :
    ∀ (D' : List Zj) (hs : List Nat), ZcX T cuts D CH CP D' hs = true → Zd T D'
  | [], _, _ => Zem T
  | e :: es, hs, h => by
    unfold ZcX at h
    cases hst : Zcl T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ZkS hT hraw hcuts hD hH hst
      · exact Zjv hT hraw hcuts hD hH es hs' h x hx
lemma ZdG {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
lemma ZkT (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (ZK g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (ZK g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : ZK g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => ZbI a)
    have r := ZqX false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold ZaI represented at r; rw [ZbI] at r
      exact absurd hp (r.resolve_left hn)
    · rw [ZbI] at eq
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
      have pa := Zce hp
      exact ⟨w.getD i zero, ZdG rfl pa.1, pa, rfl⟩
lemma Zrg {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, ZH T n (gs.countP (fun g => !ZK g)) (gs.countP ZK) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, ZH.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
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
      rcases ZkT w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply ZH.two' hd pa pb hab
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
        · apply ZH.one' pa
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
lemma Zkc {T p0 p1 p2 p3 : Nat} (hnm : ZkP T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP ZK := by
  classical
  simp only [ZkP, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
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
      rw [correct]; unfold fOf; have := Zpe ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP ZK) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, ZK g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        ZaG C.gates (Zbc C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (ZbN p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP ZK = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := Zei C.gates h1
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
        ZaG pre (Zbc pre lgpre hpre) (x p0) (x p1) rfl (ZbN p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        ZaG pre (Zbc pre lgpre hpre) (x p1) (x p2) rfl (ZbN p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        ZaG pre (Zbc pre lgpre hpre) (x p2) (x p3) rfl (ZbN p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [ZbM, ZbM]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [ZbM, ZbM]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := Zbp g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := Zbp g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := Zej l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply ZaG post (Zbc post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := Zbp g hgop hpre01 hv1
        have hstep01 := Zej l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply ZaG post (Zbc post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
lemma ZdX {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : ZaM T Tp = true) (hnm : ZkP T p0 p1 p2 p3 = true)
    (hB : Zv Tp [0, 1, 2, 3, 4, 5] E = true) (hf : ZN true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : Zd T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := Zkc hnm C legal correct
  have hsum := Zjq C.gates
  have b := ZbJ hB
  have hT64 : T < 2 ^ 64 := by simp only [ZaM, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases Zdb hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply Zce; rw [ZiZ]; exact b.2.2.2.2.2
  have goalEq : (execute C.gates ZX).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (Zkw C legal C.output r).trans ((correct (sample r)).trans (Zjo T r).symm)
  obtain ⟨n, S, run, sub⟩ := Zrg C.gates ZX legal pT (ZdG goalEq pT.1)
  have eqS : S = ZX.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases Zdb hraw with e | e
        · rwa [e]
        · rw [e, Zaj, Zaj]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP ZK
  · have nc : ¬ZA (Zl id (observe (W T))) := Zba pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (ZG.start (u := true) (roots := ZX.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (Zhm hraw id hT)
    omega
  · have m2 : C.gates.countP ZK = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = ZX.toFinset := by
      simp only [ZX, Zah, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
noncomputable def Zgp (p : Nat → Bool) (l : List Nat) : Bool := List.rec true (fun h _ r => p h && r) l
lemma Zdh (p : Nat → Bool) : ∀ l, Zgp p l = l.all p
  | [] => rfl
  | h :: t => by show (p h && Zgp p t) = _; rw [Zdh p t]; rfl
noncomputable def ZdR (z : Nat) (l : List Nat) : Bool := List.rec false (fun x _ r => Nat.beq x z || r) l
lemma Zcd (z : Nat) : ∀ l, ZdR z l = ZP z l
  | [] => rfl
  | h :: t => by show (Nat.beq h z || ZdR z t) = _; rw [Zcd z t]; unfold ZP; rfl
noncomputable def Zca {α : Type} (l : List α) : Nat := List.rec 0 (fun _ _ r => r + 1) l
lemma Zdi {α : Type} : ∀ l : List α, Zca l = l.length
  | [] => rfl
  | _ :: t => by show Zca t + 1 = _; rw [Zdi t]; rfl
noncomputable def Zjw {α : Type} (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none) (fun x _ r n => bif Nat.beq n 0 then some x else r (n - 1)) l
lemma Zky {α : Type} : ∀ (l : List α) (n : Nat), Zjw l n = nth l n
  | [], _ => rfl
  | x :: t, 0 => rfl
  | x :: t, n + 1 => by
    show (bif Nat.beq (n + 1) 0 then some x else Zjw t (n + 1 - 1)) = _
    rw [show Nat.beq (n + 1) 0 = false from rfl, Nat.add_sub_cancel, Zky t n]; rfl
abbrev ZbH := List (List Nat × Nat × Nat)
noncomputable def Zgq (l1 l2 : ZbH) : ZbH := List.rec l2 (fun h _ r => h :: r) l1
lemma Zdj (l2 : ZbH) : ∀ l1, Zgq l1 l2 = l1 ++ l2
  | [] => rfl
  | h :: t => by show h :: Zgq t l2 = _; rw [Zdj l2 t]; rfl
noncomputable def fmR (f : Nat → ZbH) (l : List Nat) : ZbH := List.rec [] (fun h _ r => Zgq (f h) r) l
lemma Zpk (f : Nat → ZbH) : ∀ l, fmR f l = l.flatMap f
  | [] => rfl
  | h :: t => by show Zgq (f h) (fmR f t) = _; rw [Zdj, Zpk f t, List.flatMap_cons]
noncomputable def Zjx (w : Nat) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun x xs r => bif Nat.beq x w then xs else x :: r) l
lemma Zkz (w : Nat) : ∀ l, Zjx w l = ZaX w l
  | [] => rfl
  | x :: t => by show (bif Nat.beq x w then t else x :: Zjx w t) = _; rw [Zkz w t]; rfl
noncomputable def Zrh (s : List Nat) (k m a b : Nat) (rest : List Nat) : ZbH :=
  Zgq (let z := Nat.land a b
    bif Nat.beq z 0 || Nat.beq z full || ZdR z s then [] else
    [(z :: a :: b :: rest, k - 1, m), (z :: a :: rest, k - 1, m), (z :: b :: rest, k - 1, m), (z :: rest, k - 1, m)])
   (let z := Nat.lor a b
    bif Nat.beq z 0 || Nat.beq z full || ZdR z s then [] else
    [(z :: a :: b :: rest, k - 1, m), (z :: a :: rest, k - 1, m), (z :: b :: rest, k - 1, m), (z :: rest, k - 1, m)])
lemma Ztz (s : List Nat) (k m a b : Nat) (rest : List Nat) : Zrh s k m a b rest = Zdd s k m a b rest := by
  unfold Zrh Zdd
  have e10 : Nat.beq 1 0 = false := rfl
  simp only [e10, Zdj, Zcd, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, nb, kept, List.append_nil,
    Nat.beq_refl, Bool.false_eq_true, cond_true, cond_false, ite_true, ite_false, List.cons_append, List.nil_append]
noncomputable def Zri (s : List Nat) (k m a : Nat) (rest : List Nat) : ZbH :=
  let z := Nat.xor a full
  bif ZdR z s then [] else [(z :: a :: rest, k, m - 1), (z :: rest, k, m - 1)]
lemma ZtA (s : List Nat) (k m a : Nat) (rest : List Nat) : Zri s k m a rest = Zde s k m a rest := by
  unfold Zri Zde
  simp only [Zcd, List.map_cons, List.map_nil, kept, ite_true, Bool.false_eq_true, ite_false]
noncomputable def ZkU (s : List Nat) (k m : Nat) : ZbH :=
  Zgq (bif Nat.blt 0 k then fmR (fun a => fmR (fun b =>
      bif Nat.blt a b then Zrh s k m a b (Zjx b (Zjx a s)) else []) s) s else [])
  (bif Nat.blt 0 m then fmR (fun a => Zri s k m a (Zjx a s)) s else [])
lemma Zrj (s : List Nat) (k m : Nat) : ZkU s k m = Zbl s k m := by
  unfold ZkU Zbl
  simp only [Zdj, Zpk, Zkz, Ztz, ZtA]
noncomputable def Zrk (p : Nat → Bool) (l : List Nat) : Bool := List.rec false (fun h _ r => p h || r) l
lemma ZkA (p : Nat → Bool) : ∀ l, Zrk p l = l.any p
  | [] => rfl
  | h :: t => by show (p h || Zrk p t) = _; rw [ZkA p t]; rfl
noncomputable def Zil (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  Zrk (fun c => bif Nat.blt c 4096 then
      (bif Nat.beq m 0 then Zgp (fun e => !(tbP e (c / 64)) || tbP e (c % 64)) kid else Zgp (fun e => !(xor (tbP e (c / 64)) (tbP e (c % 64)))) kid)
    else Nat.ble m 1 && Zgp (fun e => (!(tbP e ((c - 4096) % 64)) || tbP e ((c - 4096) / 64 % 64)) &&
      (!(tbP e ((c - 4096) / 64 % 64)) || tbP e ((c - 4096) / 4096 % 64)) &&
      (!(tbP e ((c - 4096) / 4096 % 64)) || tbP e ((c - 4096) / 262144 % 64))) kid) CP
lemma ZtB (x y : Bool) : (!(xor x y)) = (x == y) := by cases x <;> cases y <;> rfl
lemma Zjy (T : Nat) (CP kid : List Nat) (m : Nat) : Zil CP kid m = Zdf T CP kid m := by
  unfold Zil Zdf Zik Zel; rw [ZkA]; congr 1; funext c
  cases Nat.blt c 4096
  · simp only [Bool.cond_false, Zdh]
  · cases Nat.beq m 0 <;> simp only [Bool.cond_true, Bool.cond_false, Zdh, ZtB]
noncomputable def avR (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ r => (Nat.beq x m || (u && Nat.beq x (Nat.xor d m))) || r) P
lemma Zpl (u : Bool) (d : Nat) (m : Nat) : ∀ P, avR u d P m = avD u d P m
  | [] => rfl
  | x :: t => by
    show ((Nat.beq x m || (u && Nat.beq x (Nat.xor d m))) || avR u d t m) = _
    rw [Zpl u d m t]; unfold avD; rfl
noncomputable def Zim (u : Bool) (d : Nat) (P : List Nat) (l : List Nat) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun acc => some acc) (fun v _ r acc =>
    bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then r (Nat.add acc 1)
    else bif avR u d P (Nat.land v d) then r acc else none) l
lemma ZdS (u : Bool) (d : Nat) (P : List Nat) : ∀ (l : List Nat) (acc : Nat), Zim u d P l acc = Zao u d P l acc
  | [], _ => rfl
  | v :: vs, acc => by
    show (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then Zim u d P vs (Nat.add acc 1)
      else bif avR u d P (Nat.land v d) then Zim u d P vs acc else none) = _
    rw [Zao, Zpl, ZdS u d P vs, ZdS u d P vs]
    cases (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) <;> cases avD u d P (Nat.land v d) <;> rfl
noncomputable def Zjz (k : Nat) (l : List Nat) (c : ZQ) : Bool :=
  match Zim true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma Zpm (k : Nat) (l : List Nat) (c : ZQ) : Zjz k l c = ZbF k l c := by
  unfold Zjz ZbF; rw [ZdS]
noncomputable def Zin (T : Nat) (cuts : List ZQ) (D : List Zj) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h (Zca cuts) then (match Zjw cuts h with | some c => Zjz k kid c | none => false) else
  let h1 := h - Zca cuts
  bif Nat.blt h1 (Zca D) then (match Zjw D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq (Zca e.1) (Zca kid) && Zgp (fun x => ZdR x e.1) kid
    | none => false) else
  let h2 := h1 - Zca D
  bif Nat.blt h2 4096 then Zdc T m (h2 / 64) (h2 % 64) kid else
  match Zjw CH (h2 - 4096) with
  | some c => Zcc T m c kid
  | none => false
lemma Zrl (T : Nat) (cuts : List ZQ) (D : List Zj) (CH : List Nat) (kid : List Nat) (k m h : Nat) :
    Zin T cuts D CH kid k m h = Zbd T cuts D CH kid k m h := by
  unfold Zin Zbd; simp only [Zdi, Zky, Zdh, Zcd, Zpm]
noncomputable def Zen (T : Nat) (cuts : List ZQ) (D : List Zj) (CH CP : List Nat) (ks : ZbH) : List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → Option (List Nat)) (fun hs => some hs) (fun x _ r hs =>
    bif Nat.blt (x.2.1 + 1) (Zca x.1) || Zil CP x.1 x.2.2 then r hs else
    match hs with
    | [] => none
    | h :: hs' => bif Zin T cuts D CH x.1 x.2.1 x.2.2 h then r hs' else none) ks
lemma ZcM (T : Nat) (cuts : List ZQ) (D : List Zj) (CH CP : List Nat) :
    ∀ (ks : ZbH) (hs : List Nat), Zen T cuts D CH CP ks hs = Zap T cuts D CH CP ks hs
  | [], _ => rfl
  | (kid, k, m) :: ks, hs => by
    show (bif Nat.blt (k + 1) (Zca kid) || Zil CP kid m then Zen T cuts D CH CP ks hs else
      match hs with
      | [] => none
      | h :: hs' => bif Zin T cuts D CH kid k m h then Zen T cuts D CH CP ks hs' else none) = _
    cases hs with
    | nil => rw [Zap.eq_2, Zdi, Zjy T]; simp only [ZcM T cuts D CH CP ks]
    | cons h hs' => rw [Zap.eq_3, Zdi, Zjy T]; simp only [Zrl, ZcM T cuts D CH CP ks]
noncomputable def stR (T : Nat) (cuts : List ZQ) (D : List Zj) (CH CP : List Nat) (e : Zj) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZdR T e.1) then Zen T cuts D CH CP (ZkU e.1 e.2.1 e.2.2) hs else none
noncomputable def Zeo (T : Nat) (cuts : List ZQ) (D : List Zj) (CH CP : List Nat) (D' : List Zj) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true) (fun e _ r hs =>
    match stR T cuts D CH CP e hs with
    | none => false
    | some hs' => r hs') D'
lemma ZjA (T : Nat) (cuts : List ZQ) (D : List Zj) (CH CP : List Nat) :
    ∀ (D' : List Zj) (hs : List Nat), Zeo T cuts D CH CP D' hs = ZcX T cuts D CH CP D' hs
  | [], _ => rfl
  | e :: es, hs => by
    have hst : stR T cuts D CH CP e hs = Zcl T cuts D CH CP e hs := by
      unfold stR Zcl; rw [Zcd, Zrj, ZcM]
    show (match stR T cuts D CH CP e hs with
      | none => false
      | some hs' => Zeo T cuts D CH CP es hs') = _
    rw [hst, ZcX]
    cases Zcl T cuts D CH CP e hs with
    | none => rfl
    | some hs' => exact ZjA T cuts D CH CP es hs'
lemma ZjB {R : List Nat} {Tp T : Nat} {cuts : List ZQ} {D : List Zj} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaM T Tp = true) (hcuts : ∀ x ∈ cuts, ZbY true R Tp x) (hD : Zd T D) (hH : Zdg T CP = true)
    (D' : List Zj) (hs : List Nat) (h : Zeo T cuts D CH CP D' hs = true) : Zd T D' :=
  Zjv hT hraw hcuts hD hH D' hs (by rw [← ZjA]; exact h)
def w0 : Nat := 0xffff0000ffff0000
def w1 : Nat := 0xff00ff00ff00ff00
def w2 : Nat := 0xffffffff00000000
def w3 : Nat := 0xf0f0f0f0f0f0f0f0
def w4 : Nat := 0xcccccccccccccccc
def w5 : Nat := 0xaaaaaaaaaaaaaaaa
def w6 : Nat := 0xfcfcfcfcfcfcfcfc
def w7 : Nat := 0xffffffffcccccccc
def w8 : Nat := 0xaaaa0000aaaa0000
def w9 : Nat := 0x5555ffff5555ffff
def w10 : Nat := 0xff00ff33ff33ff
def w11 : Nat := 0xffccffcccccccccc
def w12 : Nat := 0xffffffffff00ff00
def w13 : Nat := 0xff00ff00cc00cc00
def w14 : Nat := 0xffffff00ffffff00
def w15 : Nat := 0xff00ff0000000000
def w16 : Nat := 0xffffffffffff0000
def w17 : Nat := 0xf000f000f000f000
def w18 : Nat := 0xfffcfffcfcfcfcfc
def w19 : Nat := 0xf0f0f000f0f0f000
def w20 : Nat := 0xffccffccffccffcc
def w21 : Nat := 0xaaaaaaaa88888888
def w22 : Nat := 0xfcfcfcfccccccccc
def w23 : Nat := 0xfffffffff000f000
def w24 : Nat := 0xaaaaaa00aaaaaa00
def w25 : Nat := 0x555555ff555555ff
def w26 : Nat := 0xf0f0f0f000000000
def w27 : Nat := 0xfc00fc00fc00fc00
def w28 : Nat := 0xff000000ff000000
def w29 : Nat := 0xfcfcfc00fcfcfc00
def w30 : Nat := 0xfffffffff0f0f0f0
def w31 : Nat := 0xffff0000cccc0000
def w32 : Nat := 0xf0f00000f0f00000
def w33 : Nat := 0x5555ffff4444cccc
def w34 : Nat := 0xffff000000000000
def w35 : Nat := 0x5555ffff5500ff00
def w36 : Nat := 0xaaaaaaaaaa00aa00
def w37 : Nat := 0xffffffffffccffcc
def w38 : Nat := 0xfcfcfcfc00000000
def w39 : Nat := 0xfff0fff0f0f0f0f0
def w40 : Nat := 0xffffff00cccccc00
def w41 : Nat := 0xffffff00ffffff
def w42 : Nat := 0xffffff00ffff0000
def w43 : Nat := 0xffffff0000000000
def w44 : Nat := 0xfcfcfcccfcfcfccc
def w45 : Nat := 0xff00ff00ff000000
def w46 : Nat := 0xfffffffff0f00000
def w47 : Nat := 0xffffccccffffcccc
def w48 : Nat := 0xffffffffaaaa0000
def w49 : Nat := 0xfff0fff0fcf0fcf0
def w50 : Nat := 0xaaaaaaaaaaaa0000
def w51 : Nat := 0x55ff000055ff0000
def w52 : Nat := 0xffffff00ff00ff00
def w53 : Nat := 0xff00ff00ffffff
def w54 : Nat := 0xfff0fff0fff0fff0
def w55 : Nat := 0xaa00aa00aa00aa00
def w56 : Nat := 0xfffffffffc00fc00
def w57 : Nat := 0xfcfc0000fcfc0000
def w58 : Nat := 0xffffffffffffcccc
def w59 : Nat := 0xff00ff33003300
def w60 : Nat := 0xffffffffff000000
def w61 : Nat := 0xffffffcccccccccc
def w62 : Nat := 0xddddffffcccccccc
def w63 : Nat := 0xff00ff00000000
def w64 : Nat := 0x55ff55ff55ff55ff
def w65 : Nat := 0xfc00fc00cc00cc00
def w66 : Nat := 0xffff0000ffff3300
def w67 : Nat := 0xaaaa8888aaaa8888
def w68 : Nat := 0xff00ff00f000f000
def w69 : Nat := 0x5555ffff00000000
def w70 : Nat := 0xfffcfffcff00ff00
def w71 : Nat := 0xffaaff00ffaaff00
def w72 : Nat := 0xffffff00ffffcc00
def w73 : Nat := 0xfffffffffcfc0000
def w74 : Nat := 0xffccffcc00000000
def w75 : Nat := 0xffffaa00ffffaa00
def w76 : Nat := 0xfffff000fffff000
def w77 : Nat := 0x5555777755557777
def w78 : Nat := 0xff00ff00fc00fc00
def w79 : Nat := 0xfffc0000fcfc0000
def w80 : Nat := 0xa0a0a0a0a0a0a0a0
def w81 : Nat := 0xf0f0f0f0c0c0c0c0
def w82 : Nat := 0xfffffffff0f0f000
def w83 : Nat := 0xfcfcfcfcfc00fc00
def w84 : Nat := 0xf000f030f030f0
def w85 : Nat := 0xff000000ff0000
def w86 : Nat := 0xaaaaaaaa00000000
def w87 : Nat := 0xfffff0f0fffff0f0
def w88 : Nat := 0xf0f0f0f0f000f000
def w89 : Nat := 0xfcccfcccfcccfccc
def w90 : Nat := 0xfff0ff00fff0ff00
def w91 : Nat := 0xfff0fff0ff00ff00
def w92 : Nat := 0xffffffffffffff00
def w93 : Nat := 0xffffff00ffccff00
def w94 : Nat := 0xffff0000f0f00000
def w95 : Nat := 0xffff0000ff000000
def w96 : Nat := 0x5500ff005500ff00
def w97 : Nat := 0xfffffc00fffffc00
def w98 : Nat := 0xfffffcfcffff0000
def w99 : Nat := 0x33003300
def w100 : Nat := 0x5555ffff55550000
def w101 : Nat := 0xfc00fc30fc30fc
def w102 : Nat := 0xff00ff33cc33cc
def w103 : Nat := 0xccfcccfcfcfcfcfc
def w104 : Nat := 0xfdfdfffffcfcfcfc
def w105 : Nat := 0xf0f0c0c0f0f0c0c
def w106 : Nat := 0xff000000ff00
def w107 : Nat := 0xcccccc00cccccc00
def w108 : Nat := 0xff00f000ff00f000
def w109 : Nat := 0xffcc0000ffcc0000
def w110 : Nat := 0xffffcccccccccccc
def w111 : Nat := 0xfffff0f0ffff0000
def w112 : Nat := 0xffffffffaa00aa00
def w113 : Nat := 0xff00ff00aa000000
def w114 : Nat := 0xff00ff00ff00cc00
def w115 : Nat := 0xfff0ff00f0f00000
def w116 : Nat := 0xfffcff00fffcff00
def w117 : Nat := 0xff00ff00ff33ff
def w118 : Nat := 0xf000f000f000f0
def w119 : Nat := 0xf0c0f0c0f0c0f0c0
def w120 : Nat := 0xff00ff00
def w121 : Nat := 0xfafaf0f0fafaf0f0
def w122 : Nat := 0xaaaaa0a0aaaaa0a0
def w123 : Nat := 0xfff0fff000000000
def w124 : Nat := 0xfffff0f000000000
def w125 : Nat := 0x55555f5f55555f5f
def w126 : Nat := 0xff00ff00f0000000
def w127 : Nat := 0xfffcfffccccccccc
def w128 : Nat := 0xf5f5fffff0f0f0f0
def w129 : Nat := 0x5555ffff5400fc00
def w130 : Nat := 0xf000f000f000f00
def w131 : Nat := 0xffff0000ffff00
def w132 : Nat := 0x3333330033333300
def w133 : Nat := 0xccccffffcccccccc
def w134 : Nat := 0xfcfcccccfcfccccc
def w135 : Nat := 0xffaaffaaff00ff00
def w136 : Nat := 0xffffffccffffffcc
def w137 : Nat := 0xfff00000fff00000
def w138 : Nat := 0x33ffff0033ffff
def w139 : Nat := 0xf0a0f000f0a0f000
def w140 : Nat := 0xfaaaf000faaaf000
def w141 : Nat := 0xfafaf0f0aaaa0000
def w142 : Nat := 0xffaaff00aaaa0000
def w143 : Nat := 0xffffffffffaaff00
def w144 : Nat := 0xaaaaaa00aaaa0000
def w145 : Nat := 0xfcfcfcfcfcfc0000
def w146 : Nat := 0xffffff00f0f0f000
def w147 : Nat := 0xfffffffffcccfccc
def w148 : Nat := 0xfc00fc0000000000
def w149 : Nat := 0xf0c0f0c0c0c0c0c0
def w150 : Nat := 0xffcc0000cccc0000
def w151 : Nat := 0xf00ff0f0fffff
def w152 : Nat := 0xff00ff00cc00cc
def w153 : Nat := 0xff00ff0fffffff
def w154 : Nat := 0xff00ff55ffffff
def w155 : Nat := 0xffffff00cccccc
def w156 : Nat := 0x555555ff5555ffff
def w157 : Nat := 0xfffcf0f0fcfcf0f0
def w158 : Nat := 0x5555ffff5544ffcc
def w159 : Nat := 0xfffcff00fcfcfc00
def w160 : Nat := 0xafaaafaaafaaafaa
def w161 : Nat := 0xaa88aa88aa88aa88
def w162 : Nat := 0xaaaa0000aaaa
def w163 : Nat := 0xaa00aa00aa00aa
def w164 : Nat := 0xffcc0000ffcc
def w165 : Nat := 0xa0a08080a0a0808
def w166 : Nat := 0xcccc0000cccc
def w167 : Nat := 0xaaa0aaa0aaa0aaa
def w168 : Nat := 0x30003030303030
def w169 : Nat := 0xf0f0f0f0f0f00000
def w170 : Nat := 0xffccccccffcccccc
def w171 : Nat := 0xfffffffffff0fff0
def w172 : Nat := 0x5050f0f05050f0f0
def w173 : Nat := 0xfa00f000fa00f000
def w174 : Nat := 0xfafaf0f000000000
def w175 : Nat := 0xffaaff0000000000
def w176 : Nat := 0xaaaaaaaaaa88aa88
def w177 : Nat := 0xf0f0f0f0f0f0f000
def w178 : Nat := 0xfffcfffcffccffcc
def w179 : Nat := 0x33ffff3333ffff
def w180 : Nat := 0x5500ff5555ffff
def w181 : Nat := 0xff000033ff0000
def w182 : Nat := 0x55ff55ff55ff0000
def w183 : Nat := 0xfffffffffa00f000
def w184 : Nat := 0xaaaaaa0088888800
def w185 : Nat := 0xfffcff00fcfc0000
def w186 : Nat := 0x300ff0303ffff
def w187 : Nat := 0x3ffff0303ffff
def w188 : Nat := 0xff000033ff3300
def w189 : Nat := 0x555555ff777777ff
def w190 : Nat := 0xf5f5fffff4f4fcfc
def w191 : Nat := 0x5555ffff5555cccc
def w192 : Nat := 0xdd00ff00cc00cc00
def w193 : Nat := 0xddccffcccccccccc
def w194 : Nat := 0xaaaa0000aaaa2200
def w195 : Nat := 0xaaaa0000bbaa3300
def w196 : Nat := 0x5555ffff5555ddff

def ZdT : Nat := 7378697629483820646
def ZjC : List Nat := [0,1]
def Zxh : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
lemma Zcn : Zv ZdT ZjC Zxh = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zxi : List ZB := []
lemma ZtC : ∀ p ∈ Zxi, Zc true ZjC ZdT p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBF : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZkV : ZI := (ZBF.map (ZL true Zxi),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAe : ZF true ZjC ZdT ZkV := Zz (Zs ZtC (by decide +kernel)) (by decide +kernel)
def ZAf : List Nat := [2,4]
def ZAg : List Nat := [1,8]
def Zxj := Ze ZkV.cuts
def Zxk := Ze (ZkV.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxl : ZE true ZjC ZdT Zxh ZkV 0 0 3 2 2 4 5 15 ZAf ZAg Zxj Zxk := Zu Zcn ZAe (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBG : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjD : List (List Nat) := [[w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxm : Zq true ZdT 2 ZjD := Zi (nl := 0) (nx := []) (Zb ZBG 0 []) Zxl (Zp true ZdT 1) rfl rfl (by decide +kernel)
def ZCS := Ze ZjD
set_option maxRecDepth 16384 in
lemma ZCT : 1 = ZjD.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZdU : ZN true ZjC ZdT 3 := Zr Zcn Zxm (by decide +kernel)

def ZcN : Nat := 13744632839234567870
def Zgr : List Nat := [0,1,2]
def Zxn : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zgs : Zv ZcN Zgr Zxn = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zxo : Zc true Zgr ZcN (85,3,[1,2],false) := Zh (w := 0) Zgs Zcn ZdU (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrm : List ZB := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtD : ∀ p ∈ Zrm, Zc true Zgr ZcN p := by
  intro p hp
  simp only [Zrm, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zxo
set_option maxRecDepth 16384 in
def ZBH : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkW : ZI := (ZBH.map (ZL true Zrm),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAh : ZF true Zgr ZcN ZkW := Zz (Zs ZtD (by decide +kernel)) (by decide +kernel)
def ZAi : List Nat := [2,4,8,16,32,128]
def ZAj : List Nat := [1,64]
def Zxp := Ze ZkW.cuts
def Zxq := Ze (ZkW.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxr : ZE true Zgr ZcN Zxn ZkW 1 1 3 6 2 4 1365 4095 ZAi ZAj Zxp Zxq := Zu Zgs ZAh (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBI : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjE : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxs : Zq true ZcN 3 ZjE := Zi (nl := 0) (nx := []) (Zb ZBI 2 [480]) Zxr (Zp true ZcN 2) rfl rfl (by decide +kernel)
def ZCU := Ze ZjE
set_option maxRecDepth 16384 in
lemma ZCV : 1 = ZjE.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrn : ZN true Zgr ZcN 4 := Zr Zgs Zxs (by decide +kernel)

def ZcO : Nat := 3182967604875373612
def Zgt : List Nat := [0,1,2]
def Zxt : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zco : Zv ZcO Zgt Zxt = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zxu : Zc true Zgt ZcO (170,3,[1,2],false) := Zh (w := 1) Zco Zcn ZdU (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zro : List ZB := [(170,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtE : ∀ p ∈ Zro, Zc true Zgt ZcO p := by
  intro p hp
  simp only [Zro, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zxu
set_option maxRecDepth 16384 in
def ZBJ : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkX : ZI := (ZBJ.map (ZL true Zro),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAk : ZF true Zgt ZcO ZkX := Zz (Zs ZtE (by decide +kernel)) (by decide +kernel)
def ZAl : List Nat := [4,8,32]
def ZAm : List Nat := [1,2,16,64,128]
def Zxv := Ze ZkX.cuts
def Zxw := Ze (ZkX.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxx : ZE true Zgt ZcO Zxt ZkX 1 1 31 3 5 32 1057 32767 ZAl ZAm Zxv Zxw := Zu Zco ZAk (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBK : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjF : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxy : Zq true ZcO 3 ZjF := Zi (nl := 0) (nx := []) (Zb ZBK 2 [480]) Zxx (Zp true ZcO 2) rfl rfl (by decide +kernel)
def ZCW := Ze ZjF
set_option maxRecDepth 16384 in
lemma ZCX : 1 = ZjF.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zgu : ZN true Zgt ZcO 4 := Zr Zco Zxy (by decide +kernel)

def ZdV : Nat := 12442509728149187756
def ZjG : List Nat := [0,1,2]
def Zxz : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma ZaC : Zv ZdV ZjG Zxz = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZxA : List ZB := []
lemma ZtF : ∀ p ∈ ZxA, Zc true ZjG ZdV p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBL : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZkY : ZI := (ZBL.map (ZL true ZxA),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAn : ZF true ZjG ZdV ZkY := Zz (Zs ZtF (by decide +kernel)) (by decide +kernel)
def ZAo : List Nat := [4,8,32,128]
def ZAp : List Nat := [1,2,16,64]
def ZxB := Ze ZkY.cuts
def ZxC := Ze (ZkY.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxD : ZE true ZjG ZdV Zxz ZkY 0 0 15 4 4 16 4369 65535 ZAo ZAp ZxB ZxC := Zu ZaC ZAn (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBM : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjH : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxE : Zq true ZdV 2 ZjH := Zi (nl := 0) (nx := []) (Zb ZBM 0 []) ZxD (Zp true ZdV 1) rfl rfl (by decide +kernel)
def ZCY := Ze ZjH
set_option maxRecDepth 16384 in
lemma ZCZ : 1 = ZjH.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZaQ : ZN true ZjG ZdV 3 := Zr ZaC ZxE (by decide +kernel)

def Zbq : Nat := 12463902152801692920
def ZcP : List Nat := [0,1,2,3]
def ZxF : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zcp : Zv Zbq ZcP ZxF = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZxG : Zc true ZcP Zbq (52428,4,[0,2,3],false) := Zh (w := 2) Zcp Zgs Zrn (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxH : Zc true ZcP Zbq (21845,4,[1,2,3],false) := Zh (w := 0) Zcp Zco Zgu (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxI : Zc true ZcP Zbq (65280,3,[0,1,2],false) := Zh (w := 8) Zcp ZaC ZaQ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrp : List ZB := [(52428,4,[0,2,3],false),(21845,4,[1,2,3],false),(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtG : ∀ p ∈ Zrp, Zc true ZcP Zbq p := by
  intro p hp
  simp only [Zrp, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ZxG
  · exact ZxH
  · exact ZxI
set_option maxRecDepth 16384 in
def ZBN : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[]),(1,[]),(1,[(2,0,1)]),(2,[])]
set_option maxRecDepth 16384 in
def ZkZ : ZI := (ZBN.map (ZL true Zrp),[],[[]],[3,4,5,6,7,10,11,13,15],[0,1,2,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAq : ZF true ZcP Zbq ZkZ := Zz (Zs ZtG (by decide +kernel)) (by decide +kernel)
def ZAr : List Nat := [8,16,32,64,128,1024,2048,8192,32768]
def ZAs : List Nat := [1,2,4,256,512,4096,16384]
def ZxJ := Ze ZkZ.cuts
def ZxK := Ze (ZkZ.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjI : ZE true ZcP Zbq ZxF ZkZ 5 5 127 9 7 128 72624976668147841 9223372036854775807 ZAr ZAs ZxJ ZxK := Zu Zcp ZAq (by decide +kernel)
set_option maxRecDepth 16384 in
def Zrq : List (List Nat) := [[2,1,0,3,6,5,4,7]]
set_option maxRecDepth 16384 in
def ZjJ : List (List Nat) := [[0xccc0ccc0ccc0ccc,w5,w3,w1],[w160,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxL : Zq true Zbq 3 ZjJ := Zi (nl := 0) (nx := []) (Zb Zrq 0 []) ZjI (Zp true Zbq 2) rfl rfl (by decide +kernel)
def ZxM := Ze ZjJ
set_option maxRecDepth 16384 in
lemma ZxN : 2 = ZjJ.length := rfl
set_option maxRecDepth 16384 in
def ZjK : List (List Nat) := [[0xc0c0c0c0c0c0c0c,w5,w3,w1],[w130,w5,w4,w3,w1],[w5,w4,w17,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxO : Zq true Zbq 4 ZjK := Zi (nl := 2) (nx := ZxM) (Zb Zrq 8 [0x51043322]) ZjI ZxL ZxN rfl (by decide +kernel)
def ZxP := Ze ZjK
set_option maxRecDepth 16384 in
lemma ZxQ : 3 = ZjK.length := rfl
set_option maxRecDepth 16384 in
def ZjL : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxR : Zq true Zbq 5 ZjL := Zi (nl := 3) (nx := ZxP) (Zb Zrq 11 [0x46672e151e1be0]) ZjI ZxO ZxQ rfl (by decide +kernel)
def ZDa := Ze ZjL
set_option maxRecDepth 16384 in
lemma ZDb : 1 = ZjL.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zla : ZN true ZcP Zbq 6 := Zr Zcp ZxR (by decide +kernel)

def ZcQ : Nat := 12298480628364278520
def Zgv : List Nat := [0,1,2,3,4]
def ZxS : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
lemma Zlb : Zv ZcQ Zgv ZxS = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZxT : Zc true Zgv ZcQ (16711935,6,[0,1,2,4],false) := Zh (w := 0) Zlb Zcp Zla (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrr : List ZB := [(16711935,6,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtH : ∀ p ∈ Zrr, Zc true Zgv ZcQ p := by
  intro p hp
  simp only [Zrr, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZxT
set_option maxRecDepth 16384 in
def ZBO : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zlc : ZI := (ZBO.map (ZL true Zrr),[],[[]],[3,4,5,6,7,9,11,12,13,14,15,18,19,21,23,25,27,29,31],[0,1,2,8,10,16,17,20,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAt : ZF true Zgv ZcQ Zlc := Zz (Zs ZtH (by decide +kernel)) (by decide +kernel)
def ZAu : List Nat := [8,16,32,64,128,512,2048,4096,8192,16384,32768,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def ZAv : List Nat := [1,2,4,256,1024,65536,131072,1048576,4194304,16777216,67108864,268435456,1073741824]
def ZxU := Ze Zlc.cuts
def ZxV := Ze (Zlc.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxW : ZE true Zgv ZcQ ZxS Zlc 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) ZAu ZAv ZxU ZxV := Zu Zlb ZAt (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBP : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjM : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxX : Zq true ZcQ 6 ZjM := Zi (nl := 0) (nx := []) (Zb ZBP 2 [126944]) ZxW (Zp true ZcQ 5) rfl rfl (by decide +kernel)
def ZDc := Ze ZjM
set_option maxRecDepth 16384 in
lemma ZDd : 1 = ZjM.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBQ : ZN true Zgv ZcQ 7 := Zr Zlb ZxX (by decide +kernel)

def ZcR : Nat := 4485090715960753726
def Zgw : List Nat := [0,1,2]
def ZxY : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zgx : Zv ZcR Zgw ZxY = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZxZ : Zc true Zgw ZcR (85,3,[1,2],false) := Zh (w := 0) Zgx Zcn ZdU (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrs : List ZB := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtI : ∀ p ∈ Zrs, Zc true Zgw ZcR p := by
  intro p hp
  simp only [Zrs, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZxZ
set_option maxRecDepth 16384 in
def ZBR : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zld : ZI := (ZBR.map (ZL true Zrs),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAw : ZF true Zgw ZcR Zld := Zz (Zs ZtI (by decide +kernel)) (by decide +kernel)
def ZAx : List Nat := [2,4,8,16,32]
def ZAy : List Nat := [1,64,128]
def Zya := Ze Zld.cuts
def Zyb := Ze (Zld.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyc : ZE true Zgw ZcR ZxY Zld 1 1 7 5 3 8 4681 32767 ZAx ZAy Zya Zyb := Zu Zgx ZAw (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBS : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjN : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyd : Zq true ZcR 3 ZjN := Zi (nl := 0) (nx := []) (Zb ZBS 2 [480]) Zyc (Zp true ZcR 2) rfl rfl (by decide +kernel)
def ZDe := Ze ZjN
set_option maxRecDepth 16384 in
lemma ZDf : 1 = ZjN.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrt : ZN true Zgw ZcR 4 := Zr Zgx Zyd (by decide +kernel)

def Zbr : Nat := 3457128415553531898
def ZcS : List Nat := [0,1,2,3]
def Zye : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
lemma ZcT : Zv Zbr ZcS Zye = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zyf : Zc true ZcS Zbr (13107,4,[0,2,3],false) := Zh (w := 0) ZcT Zgs Zrn (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zyg : Zc true ZcS Zbr (52428,4,[0,2,3],false) := Zh (w := 2) ZcT Zgx Zrt (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zyh : Zc true ZcS Zbr (4369,3,[2,3],false) := Zh (w := 0) ZcT Zcn ZdU (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zru : List ZB := [(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(4369,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtJ : ∀ p ∈ Zru, Zc true ZcS Zbr p := by
  intro p hp
  simp only [Zru, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Zyf
  · exact Zyg
  · exact Zyh
set_option maxRecDepth 16384 in
def ZBT : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def Zle : ZI := (ZBT.map (ZL true Zru),[],[[]],[1,3,4,5,6,7,8,9,10,11,13],[0,2,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAz : ZF true ZcS Zbr Zle := Zz (Zs ZtJ (by decide +kernel)) (by decide +kernel)
def ZAA : List Nat := [2,8,16,32,64,128,256,512,1024,2048,8192]
def ZAB : List Nat := [1,4,4096,16384,32768]
def Zyi := Ze Zle.cuts
def Zyj := Ze (Zle.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjO : ZE true ZcS Zbr Zye Zle 3 3 31 11 5 32 1162219258676257 36028797018963967 ZAA ZAB Zyi Zyj := Zu ZcT ZAz (by decide +kernel)
set_option maxRecDepth 16384 in
def Zrv : List (List Nat) := [[2,0,1,3,4,5,6]]
set_option maxRecDepth 16384 in
def ZjP : List (List Nat) := [[w5,w4,w17,w54],[0xaafaaafaaafaaafa,w4,w3,w1],[w160,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyk : Zq true Zbr 3 ZjP := Zi (nl := 0) (nx := []) (Zb Zrv 0 []) ZjO (Zp true Zbr 2) rfl rfl (by decide +kernel)
def Zyl := Ze ZjP
set_option maxRecDepth 16384 in
lemma Zym : 3 = ZjP.length := rfl
set_option maxRecDepth 16384 in
def ZjQ : List (List Nat) := [[w118,w5,w4,w3,w1],[w130,w5,w4,w3,w1],[w5,w4,w17,w3,w1],[w5,w4,w3,w1,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyn : Zq true Zbr 4 ZjQ := Zi (nl := 3) (nx := Zyl) (Zb Zrv 14 [0x32132112051204]) ZjO Zyk Zym rfl (by decide +kernel)
def Zyo := Ze ZjQ
set_option maxRecDepth 16384 in
lemma Zyp : 4 = ZjQ.length := rfl
set_option maxRecDepth 16384 in
def ZjR : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyq : Zq true Zbr 5 ZjR := Zi (nl := 4) (nx := Zyo) (Zb Zrv 11 [0x436521e12201fe0]) ZjO Zyn Zyp rfl (by decide +kernel)
def ZDg := Ze ZjR
set_option maxRecDepth 16384 in
lemma ZDh : 1 = ZjR.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrw : ZN true ZcS Zbr 6 := Zr ZcT Zyq (by decide +kernel)

def ZcU : Nat := 264567709162532590
def Zgy : List Nat := [0,1,2,3,4]
def Zyr : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,19,27),(4,0,16)]
set_option maxHeartbeats 0 in
lemma Zlf : Zv ZcU Zgy Zyr = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zys : Zc true Zgy ZcU (252645135,6,[0,3,1,4],false) := Zh (w := 0) Zlf ZcT Zrw (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrx : List ZB := [(252645135,6,[0,3,1,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtK : ∀ p ∈ Zrx, Zc true Zgy ZcU p := by
  intro p hp
  simp only [Zrx, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zys
set_option maxRecDepth 16384 in
def ZBU : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zlg : ZI := (ZBU.map (ZL true Zrx),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,16,17,19,21,23,24,25],[0,4,8,12,18,20,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAC : ZF true Zgy ZcU Zlg := Zz (Zs ZtK (by decide +kernel)) (by decide +kernel)
def ZAD : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384,32768,65536,131072,524288,2097152,8388608,16777216,33554432]
def ZAE : List Nat := [1,16,256,4096,262144,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zyt := Ze Zlg.cuts
def Zyu := Ze (Zlg.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyv : ZE true Zgy ZcU Zyr Zlg 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) ZAD ZAE Zyt Zyu := Zu Zlf ZAC (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBV : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjS : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyw : Zq true ZcU 6 ZjS := Zi (nl := 0) (nx := []) (Zb ZBV 2 [126944]) Zyv (Zp true ZcU 5) rfl rfl (by decide +kernel)
def ZDi := Ze ZjS
set_option maxRecDepth 16384 in
lemma ZDj : 1 = ZjS.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBW : ZN true Zgy ZcU 7 := Zr Zlf Zyw (by decide +kernel)

def Zbs : Nat := 772379121664133816
def ZcV : List Nat := [0,1,2,3]
def Zyx : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZcW : Zv Zbs ZcV Zyx = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zyy : Zc true ZcV Zbs (13107,4,[0,2,3],false) := Zh (w := 0) ZcW Zco Zgu (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zyz : Zc true ZcV Zbs (43690,4,[1,2,3],false) := Zh (w := 1) ZcW Zgx Zrt (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZyA : Zc true ZcV Zbs (255,3,[0,2,1],false) := Zh (w := 0) ZcW ZaC ZaQ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zry : List ZB := [(13107,4,[0,2,3],false),(43690,4,[1,2,3],false),(255,3,[0,2,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtL : ∀ p ∈ Zry, Zc true ZcV Zbs p := by
  intro p hp
  simp only [Zry, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Zyy
  · exact Zyz
  · exact ZyA
set_option maxRecDepth 16384 in
def ZBX : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,2)]),(2,[])]
set_option maxRecDepth 16384 in
def Zlh : ZI := (ZBX.map (ZL true Zry),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAF : ZF true ZcV Zbs Zlh := Zz (Zs ZtL (by decide +kernel)) (by decide +kernel)
def ZAG : List Nat := [8,16,32,128,512,2048]
def ZAH : List Nat := [1,2,4,64,256,1024,4096,8192,16384,32768]
def ZyB := Ze Zlh.cuts
def ZyC := Ze (Zlh.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjT : ZE true ZcV Zbs Zyx Zlh 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 ZAG ZAH ZyB ZyC := Zu ZcW ZAF (by decide +kernel)
set_option maxRecDepth 16384 in
def Zrz : List (List Nat) := [[1,0,4,2,3,5,6]]
set_option maxRecDepth 16384 in
def ZjU : List (List Nat) := [[w118,w5,w3,w20],[w161,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyD : Zq true Zbs 3 ZjU := Zi (nl := 0) (nx := []) (Zb Zrz 0 []) ZjT (Zp true Zbs 2) rfl rfl (by decide +kernel)
def ZyE := Ze ZjU
set_option maxRecDepth 16384 in
lemma ZyF : 2 = ZjU.length := rfl
set_option maxRecDepth 16384 in
def ZjV : List (List Nat) := [[w118,w5,w4,w3,w1],[w5,w4,w3,w1,w54],[w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyG : Zq true Zbs 4 ZjV := Zi (nl := 2) (nx := ZyE) (Zb Zrz 9 [0x112435332]) ZjT ZyD ZyF rfl (by decide +kernel)
def ZyH := Ze ZjV
set_option maxRecDepth 16384 in
lemma ZyI : 3 = ZjV.length := rfl
set_option maxRecDepth 16384 in
def ZjW : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyJ : Zq true Zbs 5 ZjW := Zi (nl := 3) (nx := ZyH) (Zb Zrz 11 [0x42540e163e19e0]) ZjT ZyG ZyI rfl (by decide +kernel)
def ZDk := Ze ZjW
set_option maxRecDepth 16384 in
lemma ZDl : 1 = ZjW.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrA : ZN true ZcV Zbs 6 := Zr ZcW ZyJ (by decide +kernel)

def Zcq : Nat := 182961526633267850
def Zep : List Nat := [0,1,2,3]
def ZsC : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
lemma Zio : Zv Zcq Zep ZsC = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZsD : List ZB := []
lemma ZrB : ∀ p ∈ ZsD, Zc true Zep Zcq p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAI : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zip : ZI := (ZAI.map (ZL true ZsD),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyK : ZF true Zep Zcq Zip := Zz (Zs ZrB (by decide +kernel)) (by decide +kernel)
def ZyL : List Nat := [2,8,128,512]
def ZyM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def ZtM := Ze Zip.cuts
def ZtN := Ze (Zip.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtO : ZE true Zep Zcq ZsC Zip 0 0 4095 4 12 4096 68736258049 281474976710655 ZyL ZyM ZtM ZtN := Zu Zio ZyK (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAJ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgz : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtP : Zq true Zcq 3 Zgz := Zi (nl := 0) (nx := []) (Zb ZAJ 0 []) ZtO (Zp true Zcq 2) rfl rfl (by decide +kernel)
def ZBY := Ze Zgz
set_option maxRecDepth 16384 in
lemma ZBZ : 1 = Zgz.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsE : ZN true Zep Zcq 4 := Zr Zio ZtP (by decide +kernel)

def Zcr : Nat := 787579002338282222
def Zer : List Nat := [0,1,2,3]
def ZsF : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zbz : Zv Zcr Zer ZsF = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZsG : List ZB := []
lemma ZrC : ∀ p ∈ ZsG, Zc true Zer Zcr p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAK : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Ziq : ZI := (ZAK.map (ZL true ZsG),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyN : ZF true Zer Zcr Ziq := Zz (Zs ZrC (by decide +kernel)) (by decide +kernel)
def ZyO : List Nat := [2,4,8,32,64,128,512,2048]
def ZyP : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def ZtQ := Ze Ziq.cuts
def ZtR := Ze (Ziq.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtS : ZE true Zer Zcr ZsF Ziq 0 0 255 8 8 256 72340172838076673 18446744073709551615 ZyO ZyP ZtQ ZtR := Zu Zbz ZyN (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAL : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgA : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtT : Zq true Zcr 3 ZgA := Zi (nl := 0) (nx := []) (Zb ZAL 0 []) ZtS (Zp true Zcr 2) rfl rfl (by decide +kernel)
def ZCa := Ze ZgA
set_option maxRecDepth 16384 in
lemma ZCb : 1 = ZgA.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zcs : ZN true Zer Zcr 4 := Zr Zbz ZtT (by decide +kernel)

def Zct : Nat := 12172289627275438316
def Zes : List Nat := [0,1,2,3]
def ZsH : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zir : Zv Zct Zes ZsH = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZsI : List ZB := []
lemma ZrD : ∀ p ∈ ZsI, Zc true Zes Zct p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAM : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zis : ZI := (ZAM.map (ZL true ZsI),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyQ : ZF true Zes Zct Zis := Zz (Zs ZrD (by decide +kernel)) (by decide +kernel)
def ZyR : List Nat := [4,8,32,64,128,2048,8192,32768]
def ZyS : List Nat := [1,2,16,256,512,1024,4096,16384]
def ZtU := Ze Zis.cuts
def ZtV := Ze (Zis.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtW : ZE true Zes Zct ZsH Zis 0 0 255 8 8 256 72340172838076673 18446744073709551615 ZyR ZyS ZtU ZtV := Zu Zir ZyQ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAN : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgB : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtX : Zq true Zct 3 ZgB := Zi (nl := 0) (nx := []) (Zb ZAN 0 []) ZtW (Zp true Zct 2) rfl rfl (by decide +kernel)
def ZCc := Ze ZgB
set_option maxRecDepth 16384 in
lemma ZCd : 1 = ZgB.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsJ : ZN true Zes Zct 4 := Zr Zir ZtX (by decide +kernel)

def Zaw : Nat := 47526355761944824
def ZaY : List Nat := [0,1,2,3,4]
def ZsK : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,4,20)]
set_option maxHeartbeats 0 in
lemma Zbg : Zv Zaw ZaY ZsK = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtY : Zc true ZaY Zaw (858993459,4,[2,0,4,3],false) := Zh (w := 0) Zbg Zio ZsE (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtZ : Zc true ZaY Zaw (3435973836,4,[0,2,3,4],false) := Zh (w := 2) Zbg Zbz Zcs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zua : Zc true ZaY Zaw (2863311530,4,[1,2,4,3],false) := Zh (w := 1) Zbg Zbz Zcs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zub : Zc true ZaY Zaw (808464432,3,[3,4,0],true) := Zh (w := 4) Zbg ZaC ZaQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuc : Zc true ZaY Zaw (16711935,4,[0,2,1,4],false) := Zh (w := 0) Zbg Zir ZsJ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zud : Zc true ZaY Zaw (65280,3,[1,2,0],false) := Zh (w := 8) Zbg ZaC ZaQ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zli : List ZB := [(858993459,4,[2,0,4,3],false),(3435973836,4,[0,2,3,4],false),(2863311530,4,[1,2,4,3],false),(808464432,3,[3,4,0],true),(16711935,4,[0,2,1,4],false),(65280,3,[1,2,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrE : ∀ p ∈ Zli, Zc true ZaY Zaw p := by
  intro p hp
  simp only [Zli, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZtY
  · exact ZtZ
  · exact Zua
  · exact Zub
  · exact Zuc
  · exact Zud
set_option maxRecDepth 16384 in
def ZAO : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
set_option maxRecDepth 16384 in
def Zit : ZI := (ZAO.map (ZL true Zli),[],[[]],[3,4,5,6,7,11,12,14,15,19,21,23],[0,1,2,8,9,10,13,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyT : ZF true ZaY Zaw Zit := Zz (Zs ZrE (by decide +kernel)) (by decide +kernel)
def ZyU : List Nat := [8,16,32,64,128,2048,4096,16384,32768,524288,2097152,8388608]
def ZyV : List Nat := [1,2,4,256,512,1024,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zue := Ze Zit.cuts
def Zuf := Ze (Zit.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkB : ZE true ZaY Zaw ZsK Zit 6 6 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) ZyU ZyV Zue Zuf := Zu Zbg ZyT (by decide +kernel)
set_option maxRecDepth 16384 in
def ZsL : List (List Nat) := [[5,2,3,1,4,0,10,9,11,12,8,6,7]]
set_option maxRecDepth 16384 in
def ZgC : List (List Nat) := [[w162,w5,w4,w3,w1,w0],[0xf0f00000f0f0,w5,w4,w3,w1,w0],[w163,w5,w4,w3,w0],[0x2222222222222222,w5,w3,w1,w0],[0x8888888888888888,w5,w3,w1,w0],[w80,w5,w4,w3,w1,w0],[w55,w5,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zug : Zq true Zaw 5 ZgC := Zi (nl := 0) (nx := []) (Zb ZsL 27 [0x311335500e100440,0x1144142111e23]) ZkB (Zp true Zaw 4) rfl rfl (by decide +kernel)
def Zuh := Ze ZgC
set_option maxRecDepth 16384 in
lemma Zui : 7 = ZgC.length := rfl
set_option maxRecDepth 16384 in
def ZgD : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuj : Zq true Zaw 6 ZgD := Zi (nl := 7) (nx := Zuh) (Zb ZsL 38 [0x1a00941228573365,0x435353002e210b10,0x2e01b20400]) ZkB Zug Zui rfl (by decide +kernel)
def ZCe := Ze ZgD
set_option maxRecDepth 16384 in
lemma ZCf : 1 = ZgD.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsM : ZN true ZaY Zaw 7 := Zr Zbg Zuj (by decide +kernel)

def ZbO : Nat := 201539158568338124
def Zdk : List Nat := [0,1,2,3]
def ZsN : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zdl : Zv ZbO Zdk ZsN = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zuk : Zc true Zdk ZbO (3855,4,[0,1,3],false) := Zh (w := 0) Zdl Zco Zgu (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlj : List ZB := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrF : ∀ p ∈ Zlj, Zc true Zdk ZbO p := by
  intro p hp
  simp only [Zlj, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zuk
set_option maxRecDepth 16384 in
def ZAP : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Ziu : ZI := (ZAP.map (ZL true Zlj),[],[[]],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyW : ZF true Zdk ZbO Ziu := Zz (Zs ZrF (by decide +kernel)) (by decide +kernel)
def ZyX : List Nat := [4,8,64,128,512]
def ZyY : List Nat := [1,2,16,32,256,1024,2048,4096,8192,16384,32768]
def Zul := Ze Ziu.cuts
def Zum := Ze (Ziu.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zun : ZE true Zdk ZbO ZsN Ziu 1 1 2047 5 11 2048 17600780175361 36028797018963967 ZyX ZyY Zul Zum := Zu Zdl ZyW (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAQ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgE : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuo : Zq true ZbO 4 ZgE := Zi (nl := 0) (nx := []) (Zb ZAQ 2 [2784]) Zun (Zp true ZbO 3) rfl rfl (by decide +kernel)
def ZCg := Ze ZgE
set_option maxRecDepth 16384 in
lemma ZCh : 1 = ZgE.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zlk : ZN true Zdk ZbO 5 := Zr Zdl Zuo (by decide +kernel)

def Zcu : Nat := 3093457196460944110
def Zet : List Nat := [0,1,2,3]
def ZsO : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zeu : Zv Zcu Zet ZsO = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZsP : List ZB := []
lemma ZrG : ∀ p ∈ ZsP, Zc true Zet Zcu p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAR : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Ziv : ZI := (ZAR.map (ZL true ZsP),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyZ : ZF true Zet Zcu Ziv := Zz (Zs ZrG (by decide +kernel)) (by decide +kernel)
def Zza : List Nat := [2,4,8,32,64,128,512,2048,8192]
def Zzb : List Nat := [1,16,256,1024,4096,16384,32768]
def Zup := Ze Ziv.cuts
def Zuq := Ze (Ziv.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zur : ZE true Zet Zcu ZsO Ziv 0 0 127 9 7 128 72624976668147841 9223372036854775807 Zza Zzb Zup Zuq := Zu Zeu ZyZ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAS : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgF : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zus : Zq true Zcu 3 ZgF := Zi (nl := 0) (nx := []) (Zb ZAS 0 []) Zur (Zp true Zcu 2) rfl rfl (by decide +kernel)
def ZCi := Ze ZgF
set_option maxRecDepth 16384 in
lemma ZCj : 1 = ZgF.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zll : ZN true Zet Zcu 4 := Zr Zeu Zus (by decide +kernel)

def Zcv : Nat := 211109453807616750
def Zev : List Nat := [0,1,2,3]
def ZsQ : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Ziw : Zv Zcv Zev ZsQ = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZsR : List ZB := []
lemma ZrH : ∀ p ∈ ZsR, Zc true Zev Zcv p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAT : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zix : ZI := (ZAT.map (ZL true ZsR),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzc : ZF true Zev Zcv Zix := Zz (Zs ZrH (by decide +kernel)) (by decide +kernel)
def Zzd : List Nat := [2,4,8,32,64,128,512]
def Zze : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def Zut := Ze Zix.cuts
def Zuu := Ze (Zix.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuv : ZE true Zev Zcv ZsQ Zix 0 0 511 7 9 512 18049651735527937 9223372036854775807 Zzd Zze Zut Zuu := Zu Ziw Zzc (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAU : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgG : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuw : Zq true Zcv 3 ZgG := Zi (nl := 0) (nx := []) (Zb ZAU 0 []) Zuv (Zp true Zcv 2) rfl rfl (by decide +kernel)
def ZCk := Ze ZgG
set_option maxRecDepth 16384 in
lemma ZCl : 1 = ZgG.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsS : ZN true Zev Zcv 4 := Zr Ziw Zuw (by decide +kernel)

def ZbA : Nat := 211386599457357566
def Zcw : List Nat := [0,1,2,3,4]
def ZsT : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,4,20)]
set_option maxHeartbeats 0 in
lemma Zdm : Zv ZbA Zcw ZsT = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zux : Zc true Zcw ZbA (858993459,4,[0,2,3,4],false) := Zh (w := 0) Zdm Zeu Zll (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuy : Zc true Zcw ZbA (4294901760,4,[0,1,2,3],false) := Zh (w := 16) Zdm Ziw ZsS (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlm : List ZB := [(858993459,4,[0,2,3,4],false),(4294901760,4,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrI : ∀ p ∈ Zlm, Zc true Zcw ZbA p := by
  intro p hp
  simp only [Zlm, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Zux
  · exact Zuy
set_option maxRecDepth 16384 in
def ZAV : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def Ziy : ZI := (ZAV.map (ZL true Zlm),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,25],[0,8,16,20,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzf : ZF true Zcw ZbA Ziy := Zz (Zs ZrI (by decide +kernel)) (by decide +kernel)
def Zzg : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432]
def Zzh : List Nat := [1,256,65536,1048576,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zuz := Ze Ziy.cuts
def ZuA := Ze (Ziy.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuB : ZE true Zcw ZbA ZsT Ziy 2 2 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) Zzg Zzh Zuz ZuA := Zu Zdm Zzf (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAW : List (List Nat) := [[0,1]]
set_option maxRecDepth 16384 in
def ZgH : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuC : Zq true ZbA 5 ZgH := Zi (nl := 0) (nx := []) (Zb ZAW 4 [70112]) ZuB (Zp true ZbA 4) rfl rfl (by decide +kernel)
def ZCm := Ze ZgH
set_option maxRecDepth 16384 in
lemma ZCn : 1 = ZgH.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsU : ZN true Zcw ZbA 6 := Zr Zdm ZuC (by decide +kernel)

def Zcx : Nat := 3327647950551526958
def Zew : List Nat := [0,1,2]
def ZsV : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
lemma ZaN : Zv Zcx Zew ZsV = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZsW : List ZB := []
lemma ZrJ : ∀ p ∈ ZsW, Zc true Zew Zcx p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAX : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Ziz : ZI := (ZAX.map (ZL true ZsW),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzi : ZF true Zew Zcx Ziz := Zz (Zs ZrJ (by decide +kernel)) (by decide +kernel)
def Zzj : List Nat := [2,4,8,32]
def Zzk : List Nat := [1,16,64,128]
def ZuD := Ze Ziz.cuts
def ZuE := Ze (Ziz.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuF : ZE true Zew Zcx ZsV Ziz 0 0 15 4 4 16 4369 65535 Zzj Zzk ZuD ZuE := Zu ZaN Zzi (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAY : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgI : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuG : Zq true Zcx 2 ZgI := Zi (nl := 0) (nx := []) (Zb ZAY 0 []) ZuF (Zp true Zcx 1) rfl rfl (by decide +kernel)
def ZCo := Ze ZgI
set_option maxRecDepth 16384 in
lemma ZCp : 1 = ZgI.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zbh : ZN true Zew Zcx 3 := Zr ZaN ZuG (by decide +kernel)

def Zbi : Nat := 776882790012029640
def Zcy : List Nat := [0,1,2,3]
def ZsX : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zcz : Zv Zbi Zcy ZsX = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuH : Zc true Zcy Zbi (43690,3,[1,3,2],false) := Zh (w := 1) Zcz ZaN Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuI : Zc true Zcy Zbi (52428,3,[0,2,3],false) := Zh (w := 2) Zcz ZaN Zbh (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zln : List ZB := [(43690,3,[1,3,2],false),(52428,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrK : ∀ p ∈ Zln, Zc true Zcy Zbi p := by
  intro p hp
  simp only [Zln, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ZuH
  · exact ZuI
set_option maxRecDepth 16384 in
def ZAZ : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def ZiA : ZI := (ZAZ.map (ZL true Zln),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzl : ZF true Zcy Zbi ZiA := Zz (Zs ZrK (by decide +kernel)) (by decide +kernel)
def Zzm : List Nat := [8,64,128,512,2048]
def Zzn : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def ZuJ := Ze ZiA.cuts
def ZuK := Ze (ZiA.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkC : ZE true Zcy Zbi ZsX ZiA 2 2 2047 5 11 2048 17600780175361 36028797018963967 Zzm Zzn ZuJ ZuK := Zu Zcz Zzl (by decide +kernel)
set_option maxRecDepth 16384 in
def ZsY : List (List Nat) := [[0,3,1,2]]
set_option maxRecDepth 16384 in
def ZgJ : List (List Nat) := [[0xcc00cc00cc00cc,w5,w3,w1],[0xa0a0a0a0a0a0a0a,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuL : Zq true Zbi 3 ZgJ := Zi (nl := 0) (nx := []) (Zb ZsY 0 []) ZkC (Zp true Zbi 2) rfl rfl (by decide +kernel)
def ZuM := Ze ZgJ
set_option maxRecDepth 16384 in
lemma ZuN : 2 = ZgJ.length := rfl
set_option maxRecDepth 16384 in
def ZgK : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuO : Zq true Zbi 4 ZgK := Zi (nl := 2) (nx := ZuM) (Zb ZsY 4 [12816]) ZkC ZuL ZuN rfl (by decide +kernel)
def ZCq := Ze ZgK
set_option maxRecDepth 16384 in
lemma ZCr : 1 = ZgK.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zlo : ZN true Zcy Zbi 5 := Zr Zcz ZuO (by decide +kernel)

def ZbP : Nat := 768647447918069960
def Zdn : List Nat := [0,1,2,3,4]
def ZsZ : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,21,29),(4,1,17)]
set_option maxHeartbeats 0 in
lemma ZiB : Zv ZbP Zdn ZsZ = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuP : Zc true Zdn ZbP (4278255360,5,[0,1,2,4],false) := Zh (w := 8) ZiB Zcz Zlo (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlp : List ZB := [(4278255360,5,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrL : ∀ p ∈ Zlp, Zc true Zdn ZbP p := by
  intro p hp
  simp only [Zlp, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuP
set_option maxRecDepth 16384 in
def ZBa : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiC : ZI := (ZBa.map (ZL true Zlp),[],[[]],[3,6,7,11,14,15,17,19,21,23,25,27],[0,1,2,4,5,8,9,10,12,13,16,18,20,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzo : ZF true Zdn ZbP ZiC := Zz (Zs ZrL (by decide +kernel)) (by decide +kernel)
def Zzp : List Nat := [8,64,128,2048,16384,32768,131072,524288,2097152,8388608,33554432,134217728]
def Zzq : List Nat := [1,2,4,16,32,256,512,1024,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def ZuQ := Ze ZiC.cuts
def ZuR := Ze (ZiC.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuS : ZE true Zdn ZbP ZsZ ZiC 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) Zzp Zzq ZuQ ZuR := Zu ZiB Zzo (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBb : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgL : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuT : Zq true ZbP 5 ZgL := Zi (nl := 0) (nx := []) (Zb ZBb 2 [1504]) ZuS (Zp true ZbP 4) rfl rfl (by decide +kernel)
def ZCs := Ze ZgL
set_option maxRecDepth 16384 in
lemma ZCt : 1 = ZgL.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBc : ZN true Zdn ZbP 6 := Zr ZiB ZuT (by decide +kernel)

def ZbQ : Nat := 215613122155512574
def Zdo : List Nat := [0,1,2,3]
def Zta : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZiD : Zv ZbQ Zdo Zta = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuU : Zc true Zdo ZbQ (3855,3,[0,1,3],false) := Zh (w := 0) ZiD ZaN Zbh (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlq : List ZB := [(3855,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrM : ∀ p ∈ Zlq, Zc true Zdo ZbQ p := by
  intro p hp
  simp only [Zlq, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuU
set_option maxRecDepth 16384 in
def ZBd : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiE : ZI := (ZBd.map (ZL true Zlq),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzr : ZF true Zdo ZbQ ZiE := Zz (Zs ZrM (by decide +kernel)) (by decide +kernel)
def Zzs : List Nat := [2,4,8,16,32,64,128,512]
def Zzt : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def ZuV := Ze ZiE.cuts
def ZuW := Ze (ZiE.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuX : ZE true Zdo ZbQ Zta ZiE 1 1 255 8 8 256 72340172838076673 18446744073709551615 Zzs Zzt ZuV ZuW := Zu ZiD Zzr (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBe : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgM : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuY : Zq true ZbQ 3 ZgM := Zi (nl := 0) (nx := []) (Zb ZBe 1 [0]) ZuX (Zp true ZbQ 2) rfl rfl (by decide +kernel)
def ZCu := Ze ZgM
set_option maxRecDepth 16384 in
lemma ZCv : 1 = ZgM.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBf : ZN true Zdo ZbQ 4 := Zr ZiD ZuY (by decide +kernel)

def ZbR : Nat := 283168147373949934
def Zdp : List Nat := [0,1,2,3]
def Ztb : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zex : Zv ZbR Zdp Ztb = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuZ : Zc true Zdp ZbR (3855,4,[0,1,3],false) := Zh (w := 0) Zex Zgx Zrt (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlr : List ZB := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrN : ∀ p ∈ Zlr, Zc true Zdp ZbR p := by
  intro p hp
  simp only [Zlr, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuZ
set_option maxRecDepth 16384 in
def ZBg : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiF : ZI := (ZBg.map (ZL true Zlr),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzu : ZF true Zdp ZbR ZiF := Zz (Zs ZrN (by decide +kernel)) (by decide +kernel)
def Zzv : List Nat := [2,4,8,32,64,128,256,512]
def Zzw : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def Zva := Ze ZiF.cuts
def Zvb := Ze (ZiF.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvc : ZE true Zdp ZbR Ztb ZiF 1 1 255 8 8 256 72340172838076673 18446744073709551615 Zzv Zzw Zva Zvb := Zu Zex Zzu (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBh : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgN : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvd : Zq true ZbR 4 ZgN := Zi (nl := 0) (nx := []) (Zb ZBh 2 [1504]) Zvc (Zp true ZbR 3) rfl rfl (by decide +kernel)
def ZCw := Ze ZgN
set_option maxRecDepth 16384 in
lemma ZCx : 1 = ZgN.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztc : ZN true Zdp ZbR 5 := Zr Zex Zvd (by decide +kernel)

def ZbS : Nat := 1880844493789993498
def Zdq : List Nat := [0,1,2]
def Ztd : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZiG : Zv ZbS Zdq Ztd = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zve : Zc true Zdq ZbS (51,3,[0,2],false) := Zh (w := 0) ZiG Zcn ZdU (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zls : List ZB := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrO : ∀ p ∈ Zls, Zc true Zdq ZbS p := by
  intro p hp
  simp only [Zls, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zve
set_option maxRecDepth 16384 in
def ZBi : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiH : ZI := (ZBi.map (ZL true Zls),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzx : ZF true Zdq ZbS ZiH := Zz (Zs ZrO (by decide +kernel)) (by decide +kernel)
def Zzy : List Nat := [2,8,16]
def Zzz : List Nat := [1,4,32,64,128]
def Zvf := Ze ZiH.cuts
def Zvg := Ze (ZiH.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvh : ZE true Zdq ZbS Ztd ZiH 1 1 31 3 5 32 1057 32767 Zzy Zzz Zvf Zvg := Zu ZiG Zzx (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBj : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgO : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvi : Zq true ZbS 3 ZgO := Zi (nl := 0) (nx := []) (Zb ZBj 2 [480]) Zvh (Zp true ZbS 2) rfl rfl (by decide +kernel)
def ZCy := Ze ZgO
set_option maxRecDepth 16384 in
lemma ZCz : 1 = ZgO.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBk : ZN true Zdq ZbS 4 := Zr ZiG Zvi (by decide +kernel)

def ZbT : Nat := 17213583384201326306
def Zdr : List Nat := [0,1,2,3]
def Zte : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zey : Zv ZbT Zdr Zte = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvj : Zc true Zdr ZbT (255,3,[2,0,1],false) := Zh (w := 0) Zey ZaC ZaQ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlt : List ZB := [(255,3,[2,0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrP : ∀ p ∈ Zlt, Zc true Zdr ZbT p := by
  intro p hp
  simp only [Zlt, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zvj
set_option maxRecDepth 16384 in
def ZBl : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiI : ZI := (ZBl.map (ZL true Zlt),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzA : ZF true Zdr ZbT ZiI := Zz (Zs ZrP (by decide +kernel)) (by decide +kernel)
def ZzB : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def ZzC : List Nat := [1,4,8,16,256,4096]
def Zvk := Ze ZiI.cuts
def Zvl := Ze (ZiI.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvm : ZE true Zdr ZbT Zte ZiI 1 1 63 10 6 64 18300341342965825 1152921504606846975 ZzB ZzC Zvk Zvl := Zu Zey ZzA (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBm : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgP : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvn : Zq true ZbT 3 ZgP := Zi (nl := 0) (nx := []) (Zb ZBm 1 [0]) Zvm (Zp true ZbT 2) rfl rfl (by decide +kernel)
def ZCA := Ze ZgP
set_option maxRecDepth 16384 in
lemma ZCB : 1 = ZgP.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztf : ZN true Zdr ZbT 4 := Zr Zey Zvn (by decide +kernel)

def Zad : Nat := 3091586179857352
def Zam : List Nat := [0,1,2,3,4]
def Ztg : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
lemma Zas : Zv Zad Zam Ztg = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvo : Zc true Zam Zad (858993459,5,[0,3,2,4],false) := Zh (w := 0) Zas Zdl Zlk (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvp : Zc true Zam Zad (2863311530,5,[1,3,2,4],false) := Zh (w := 1) Zas Zex Ztc (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvq : Zc true Zam Zad (50529027,4,[0,3,4],false) := Zh (w := 0) Zas Zco Zgu (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvr : Zc true Zam Zad (252645135,6,[0,1,3,4],false) := Zh (w := 0) Zas ZcW ZrA (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvs : Zc true Zam Zad (572662306,4,[3,2,4],false) := Zh (w := 1) Zas ZiG ZBk (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvt : Zc true Zam Zad (16711935,5,[0,1,2,4],false) := Zh (w := 0) Zas Zcz Zlo (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvu : Zc true Zam Zad (65535,4,[3,1,0,2],false) := Zh (w := 0) Zas Zey Ztf (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvv : Zc true Zam Zad (21845,3,[2,3,1],false) := Zh (w := 0) Zas ZaC ZaQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvw : Zc true Zam Zad (3855,3,[0,3,1],false) := Zh (w := 0) Zas ZaC ZaQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvx : Zc true Zam Zad (3435973836,4,[0,2,3,4],false) := Zh (w := 2) Zas Ziw ZsS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrQ : Zc true Zam Zad (13369548,3,[0,2,4],false) := Zh (w := 2) Zas ZaN Zbh (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlu : List ZB := [(858993459,5,[0,3,2,4],false),(2863311530,5,[1,3,2,4],false),(50529027,4,[0,3,4],false),(252645135,6,[0,1,3,4],false),(572662306,4,[3,2,4],false),(16711935,5,[0,1,2,4],false),(65535,4,[3,1,0,2],false),(21845,3,[2,3,1],false),(3855,3,[0,3,1],false),(3435973836,4,[0,2,3,4],false),(13369548,3,[0,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrR : ∀ p ∈ Zlu, Zc true Zam Zad p := by
  intro p hp
  simp only [Zlu, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zvo
  · exact Zvp
  · exact Zvq
  · exact Zvr
  · exact Zvs
  · exact Zvt
  · exact Zvu
  · exact Zvv
  · exact Zvw
  · exact Zvx
  · exact ZrQ
set_option maxRecDepth 16384 in
def ZBn : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[]),(1,[]),(2,[]),(3,[(1,1,3)]),(3,[(1,2,3)]),(3,[(3,2,3)]),(4,[]),(3,[]),(5,[]),(3,[(2,0,2)]),(6,[]),(7,[]),(8,[]),(9,[]),(3,[(2,0,3)]),(1,[(3,2,3)]),(2,[(0,0,2)]),(4,[(3,1,2)]),(10,[]),(3,[(1,1,3),(0,0,4)]),(3,[(1,1,3),(3,0,4)]),(5,[(2,1,3)])]
set_option maxRecDepth 16384 in
def ZiJ : ZI := (ZBn.map (ZL true Zlu),[],[[]],[3,6,7,8,9,11,12,13,14,15,17,19],[0,1,2,4,5,10,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzD : ZF true Zam Zad ZiJ := Zz (Zs ZrR (by decide +kernel)) (by decide +kernel)
def ZzE : List Nat := [8,64,128,256,512,2048,4096,8192,16384,32768,131072,524288]
def ZzF : List Nat := [1,2,4,16,32,1024,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zvy := Ze ZiJ.cuts
def Zvz := Ze (ZiJ.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zds : ZE true Zam Zad Ztg ZiJ 23 23 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) ZzE ZzF Zvy Zvz := Zu Zas ZzD (by decide +kernel)
set_option maxRecDepth 16384 in
def ZiK : List (List Nat) := [[12,7,3,13,19,14,4,1,9,8,2,5,15,23,25,24],[10,20,21,26,17,32,6,30,27,0,31,29,28,18,16,34],[22,35,36,33,11]]
set_option maxRecDepth 16384 in
def ZgQ : List (List Nat) := [[w164,w85,w5,w4,w3],[0x505040405050404,w105,w1,w0,w47],[w165,w105,w4,w1,w0],[w165,w105,w1,w0,w47]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvA : Zq true Zad 4 ZgQ := Zi (nl := 0) (nx := []) (Zb ZiK 2 [31595]) Zds (Zp true Zad 3) rfl rfl (by decide +kernel)
def ZvB := Ze ZgQ
set_option maxRecDepth 16384 in
lemma ZvC : 4 = ZgQ.length := rfl
set_option maxRecDepth 16384 in
def ZgR : List (List Nat) := [[w166,w5,w3,w1,w0,w14],[w85,w5,w4,w3,w20,w0],[w5,w3,w1,w0,w47,w14],[w164,w5,w4,w3,w1,w0],[w105,w5,w4,w1,w0],[w105,w5,w1,w0,w47],[0x5555444455554444,w3,w1,w0,w47],[w67,w4,w3,w1,w0],[w67,w3,w1,w0,w47],[w5,w4,w3,w1,0xff00ffaaff00ffaa,w0],[w5,w4,w3,w1,w71,w0],[w5,w4,0xf0f0fafaf0f0fafa,w1,w0],[w5,0xccffccccccffcccc,w3,w1,w0],[w5,0xeeeecccceeeecccc,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvD : Zq true Zad 5 ZgR := Zi (nl := 4) (nx := ZvB) (Zb ZiK 63 [0x25662c3b2b5112b1,0xb7b221e4224b8b25,0x9b9b00112e40e17,0x3c01b1155116b6b0,0xe3551550e3552e0,1877]) Zds ZvA ZvC rfl (by decide +kernel)
def ZvE := Ze ZgR
set_option maxRecDepth 16384 in
lemma ZvF : 14 = ZgR.length := rfl
set_option maxRecDepth 16384 in
def ZgS : List (List Nat) := [[w162,w5,w4,w3,w1,w0],[w166,w5,w3,w1,w0],[w163,w5,w4,w3,w1,w0],[w85,w5,w4,w3,w1,w0],[0x3333000033330000,w5,w4,w3,w1,w0],[w8,w5,w4,w3,w1,w0],[w5,w4,w3,w1,w20,w0],[w5,w4,w3,w1,w0,w47],[w5,w4,w3,w1,w0,w14],[w5,w3,w1,w0,w47]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvG : Zq true Zad 6 ZgS := Zi (nl := 14) (nx := ZvE) (Zb ZiK 184 [0x1e1b4c1b000e10e0,0xde74e0100ea80ab0,0x5c2b05e25e13e26,0xaa2e0aa1e5b0e11e,0x6c57e0110aa1e0,0x84bbbbb0e81e30e2,0xe41e30e62e0881e0,0x31e17c11e0112e31,0xe14e02e189c8c2e,0x4b86e21e52e23e12,0x3e1cb5122e108b50,0x52e21e31e71e41e2,0xe00b0bebeb1e4db,0x83e0b51512b3b101,0xe010103e6880e00e,0x3b01cae60c155fb2,0xe11e404]) Zds ZvD ZvF rfl (by decide +kernel)
def ZvH := Ze ZgS
set_option maxRecDepth 16384 in
lemma ZvI : 10 = ZgS.length := rfl
set_option maxRecDepth 16384 in
def ZgT : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvJ : Zq true Zad 7 ZgT := Zi (nl := 10) (nx := ZvH) (Zb ZiK 30 [0x2ba1ca3ba83e91e1,0xb7abcb7870c1e211,0x8b8fb85e9db4]) Zds ZvG ZvI rfl (by decide +kernel)
def ZCC := Ze ZgT
set_option maxRecDepth 16384 in
lemma ZCD : 1 = ZgT.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zth : ZN true Zam Zad 8 := Zr Zas ZvJ (by decide +kernel)

def ZcA : Nat := 10000958525046164170
def Zez : List Nat := [0,1,2,3]
def Zti : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
lemma ZiL : Zv ZcA Zez Zti = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Ztj : List ZB := []
lemma ZrS : ∀ p ∈ Ztj, Zc true Zez ZcA p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBo : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiM : ZI := (ZBo.map (ZL true Ztj),[],[[]],[1,3,6,7,9,11,15],[0,2,4,5,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzG : ZF true Zez ZcA ZiM := Zz (Zs ZrS (by decide +kernel)) (by decide +kernel)
def ZzH : List Nat := [2,8,64,128,512,2048,32768]
def ZzI : List Nat := [1,4,16,32,256,1024,4096,8192,16384]
def ZvK := Ze ZiM.cuts
def ZvL := Ze (ZiM.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvM : ZE true Zez ZcA Zti ZiM 0 0 511 7 9 512 18049651735527937 9223372036854775807 ZzH ZzI ZvK ZvL := Zu ZiL ZzG (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBp : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgU : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvN : Zq true ZcA 3 ZgU := Zi (nl := 0) (nx := []) (Zb ZBp 0 []) ZvM (Zp true ZcA 2) rfl rfl (by decide +kernel)
def ZCE := Ze ZgU
set_option maxRecDepth 16384 in
lemma ZCF : 1 = ZgU.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztk : ZN true Zez ZcA 4 := Zr ZiL ZvN (by decide +kernel)

def ZcB : Nat := 12460524401540771052
def ZeA : List Nat := [0,1,2,3]
def Ztl : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
lemma Zdt : Zv ZcB ZeA Ztl = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Ztm : List ZB := []
lemma ZrT : ∀ p ∈ Ztm, Zc true ZeA ZcB p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBq : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiN : ZI := (ZBq.map (ZL true Ztm),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzJ : ZF true ZeA ZcB ZiN := Zz (Zs ZrT (by decide +kernel)) (by decide +kernel)
def ZzK : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def ZzL : List Nat := [1,2,16,256,512,4096,16384]
def ZvO := Ze ZiN.cuts
def ZvP := Ze (ZiN.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvQ : ZE true ZeA ZcB Ztl ZiN 0 0 127 9 7 128 72624976668147841 9223372036854775807 ZzK ZzL ZvO ZvP := Zu Zdt ZzJ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBr : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgV : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvR : Zq true ZcB 3 ZgV := Zi (nl := 0) (nx := []) (Zb ZBr 0 []) ZvQ (Zp true ZcB 2) rfl rfl (by decide +kernel)
def ZCG := Ze ZgV
set_option maxRecDepth 16384 in
lemma ZCH : 1 = ZgV.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZiO : ZN true ZeA ZcB 4 := Zr Zdt ZvR (by decide +kernel)

def ZbU : Nat := 777445748555516618
def Zdu : List Nat := [0,1,2,3]
def Ztn : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
lemma Zdv : Zv ZbU Zdu Ztn = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvS : Zc true Zdu ZbU (255,3,[1,0,2],false) := Zh (w := 0) Zdv ZaC ZaQ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlv : List ZB := [(255,3,[1,0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrU : ∀ p ∈ Zlv, Zc true Zdu ZbU p := by
  intro p hp
  simp only [Zlv, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZvS
set_option maxRecDepth 16384 in
def ZBs : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiP : ZI := (ZBs.map (ZL true Zlv),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzM : ZF true Zdu ZbU ZiP := Zz (Zs ZrU (by decide +kernel)) (by decide +kernel)
def ZzN : List Nat := [2,8,64,128,512,2048]
def ZzO : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
def ZvT := Ze ZiP.cuts
def ZvU := Ze (ZiP.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvV : ZE true Zdu ZbU Ztn ZiP 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 ZzN ZzO ZvT ZvU := Zu Zdv ZzM (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBt : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgW : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvW : Zq true ZbU 3 ZgW := Zi (nl := 0) (nx := []) (Zb ZBt 1 [0]) ZvV (Zp true ZbU 2) rfl rfl (by decide +kernel)
def ZCI := Ze ZgW
set_option maxRecDepth 16384 in
lemma ZCJ : 1 = ZgW.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zlw : ZN true Zdu ZbU 4 := Zr Zdv ZvW (by decide +kernel)

def ZV : Nat := 772590502774622968
def Zae : List Nat := [0,1,2,3,4]
def Zto : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
lemma Zag : Zv ZV Zae Zto = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvX : Zc true Zae ZV (13107,4,[0,2,3],false) := Zh (w := 0) Zag Zco Zgu (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvY : Zc true Zae ZV (1431655765,4,[2,1,3,4],false) := Zh (w := 0) Zag Zio ZsE (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvZ : Zc true Zae ZV (4042322160,4,[3,4,1,0],true) := Zh (w := 4) Zag ZiL Ztk (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwa : Zc true Zae ZV (43690,4,[1,2,3],false) := Zh (w := 1) Zag Zgs Zrn (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwb : Zc true Zae ZV (16711935,4,[0,2,1,4],false) := Zh (w := 0) Zag Zdt ZiO (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwc : Zc true Zae ZV (4278255360,4,[0,1,2,4],false) := Zh (w := 8) Zag Zdv Zlw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwd : Zc true Zae ZV (858980352,4,[0,2,3],false) := Zh (w := 16) Zag Zco Zgu (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwe : Zc true Zae ZV (8738,3,[2,3],false) := Zh (w := 1) Zag Zcn ZdU (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwf : Zc true Zae ZV (2863311530,6,[1,4,2,3],false) := Zh (w := 1) Zag ZcT Zrw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwg : Zc true Zae ZV (3435973836,4,[0,2,3,4],false) := Zh (w := 2) Zag Zeu Zll (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrV : Zc true Zae ZV (1347440720,3,[4,3,1],true) := Zh (w := 4) Zag ZaC ZaQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrW : Zc true Zae ZV (4294901760,6,[0,1,2,3],false) := Zh (w := 16) Zag ZcW ZrA (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrX : Zc true Zae ZV (16711680,3,[0,2,1],false) := Zh (w := 16) Zag ZaC ZaQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrY : Zc true Zae ZV (3422604288,3,[0,2,4],false) := Zh (w := 10) Zag ZaN Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrZ : Zc true Zae ZV (65535,6,[1,0,2,3],false) := Zh (w := 0) Zag Zcp Zla (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsa : Zc true Zae ZV (65280,3,[1,0,2],false) := Zh (w := 8) Zag ZaC ZaQ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlx : List ZB := [(13107,4,[0,2,3],false),(1431655765,4,[2,1,3,4],false),(4042322160,4,[3,4,1,0],true),(43690,4,[1,2,3],false),(16711935,4,[0,2,1,4],false),(4278255360,4,[0,1,2,4],false),(858980352,4,[0,2,3],false),(8738,3,[2,3],false),(2863311530,6,[1,4,2,3],false),(3435973836,4,[0,2,3,4],false),(1347440720,3,[4,3,1],true),(4294901760,6,[0,1,2,3],false),(16711680,3,[0,2,1],false),(3422604288,3,[0,2,4],false),(65535,6,[1,0,2,3],false),(65280,3,[1,0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsb : ∀ p ∈ Zlx, Zc true Zae ZV p := by
  intro p hp
  simp only [Zlx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZvX
  · exact ZvY
  · exact ZvZ
  · exact Zwa
  · exact Zwb
  · exact Zwc
  · exact Zwd
  · exact Zwe
  · exact Zwf
  · exact Zwg
  · exact ZrV
  · exact ZrW
  · exact ZrX
  · exact ZrY
  · exact ZrZ
  · exact Zsa
set_option maxRecDepth 16384 in
def ZBu : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(6,[(2,0,1)]),(10,[]),(11,[(1,1,3)]),(12,[]),(13,[]),(14,[]),(11,[]),(14,[(0,2,3),(2,1,4)]),(14,[(0,2,3)]),(15,[]),(11,[(2,2,3)]),(14,[(3,2,3)])]
set_option maxRecDepth 16384 in
def ZiQ : ZI := (ZBu.map (ZL true Zlx),[],[[]],[3,4,5,6,7,9,11,14,15,19,20,21,23,25,27],[0,1,2,8,10,12,13,16,17,18,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzP : ZF true Zae ZV ZiQ := Zz (Zs Zsb (by decide +kernel)) (by decide +kernel)
def ZzQ : List Nat := [8,16,32,64,128,512,2048,16384,32768,524288,1048576,2097152,8388608,33554432,134217728]
def ZzR : List Nat := [1,2,4,256,1024,4096,8192,65536,131072,262144,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def Zwh := Ze ZiQ.cuts
def Zwi := Ze (ZiQ.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zdw : ZE true Zae ZV Zto ZiQ 22 22 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) ZzQ ZzR Zwh Zwi := Zu Zag ZzP (by decide +kernel)
set_option maxRecDepth 16384 in
def ZiR : List (List Nat) := [[7,6,0,2,9,14,11,5,13,4,8,19,15,16,22,1],[21,3,28,24,26,23,18,25,12,27,17,10,20,29]]
set_option maxRecDepth 16384 in
def ZgX : List (List Nat) := [[w167,w4,w3,w20,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwj : Zq true ZV 4 ZgX := Zi (nl := 0) (nx := []) (Zb ZiR 1 [8]) Zdw (Zp true ZV 3) rfl rfl (by decide +kernel)
def Zwk := Ze ZgX
set_option maxRecDepth 16384 in
lemma Zwl : 1 = ZgX.length := rfl
set_option maxRecDepth 16384 in
def ZgY : List (List Nat) := [[w5,w4,w17,w3,w20,w0],[w167,w4,w3,w1,w0],[0x8a8a8a8a8a8a8a8a,w4,w3,w1,w0],[w161,w4,w3,w1,w0],[w5,0xc0f0c0f0c0f0c0f0,w4,w3,w1,w0],[w5,w4,w119,w3,w1,w0],[w5,0xcfcccfcccfcccfcc,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwm : Zq true ZV 5 ZgY := Zi (nl := 1) (nx := Zwk) (Zb ZiR 28 [0x668fb93b4b4b863b,0x12121e600660c0e0,0x1e31e4]) Zdw Zwj Zwl rfl (by decide +kernel)
def Zwn := Ze ZgY
set_option maxRecDepth 16384 in
lemma Zwo : 7 = ZgY.length := rfl
set_option maxRecDepth 16384 in
def ZgZ : List (List Nat) := [[w118,w5,w4,w3,w1,w0],[w130,w5,w4,w3,w1,w0],[0x3030303030303030,w5,w4,w3,w1,w0],[0x3300330033003300,w5,w4,w3,w1,w0],[w5,w4,w17,w3,w1,w0],[w5,w4,w3,w6,w1,w0],[w5,w4,w3,w1,w20,w0],[w5,w4,w3,w1,w54,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwp : Zq true ZV 6 ZgZ := Zi (nl := 7) (nx := Zwn) (Zb ZiR 169 [0x63e0b92e54b6b6b7,0xb43e61c0b0b33e56,0xe5b111e80e322337,0x48b042e033730e81,0x2443e02e1977920e,0x19b330e41e011e24,0x90e12592e53e04e,0x3b9242699ab94b09,0x8bb0e933e8788bb9,0x23377912e23234e0,0x443e0cb70e01e10e,0x7eb73bdbdb2e40e7,0x51e61e11e22e1237,0x33220e71e30e733e,529]) Zdw Zwm Zwo rfl (by decide +kernel)
def Zwq := Ze ZgZ
set_option maxRecDepth 16384 in
lemma Zwr : 8 = ZgZ.length := rfl
set_option maxRecDepth 16384 in
def Zha : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zws : Zq true ZV 7 Zha := Zi (nl := 8) (nx := Zwq) (Zb ZiR 22 [0xbcb27b28b2eb2dea,0xbab3b2c9b2b2b1e1,0x3e2b1e1]) Zdw Zwp Zwr rfl (by decide +kernel)
def ZCK := Ze Zha
set_option maxRecDepth 16384 in
lemma ZCL : 1 = Zha.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztp : ZN true Zae ZV 8 := Zr Zag Zws (by decide +kernel)

def ZbV : Nat := 17213583418561064682
def Zdx : List Nat := [0,1,2,3,4]
def Ztq : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
lemma ZiS : Zv ZbV Zdx Ztq = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwt : Zc true Zdx ZbV (4294901760,4,[0,1,2,3],false) := Zh (w := 16) ZiS Zey Ztf (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zly : List ZB := [(4294901760,4,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsc : ∀ p ∈ Zly, Zc true Zdx ZbV p := by
  intro p hp
  simp only [Zly, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zwt
set_option maxRecDepth 16384 in
def ZBv : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,2,3)])]
set_option maxRecDepth 16384 in
def ZiT : ZI := (ZBv.map (ZL true Zly),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,17,21,22,23,25,26,27,29,30,31],[0,2,4,8,12,16,18,19,20,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzS : ZF true Zdx ZbV ZiT := Zz (Zs Zsc (by decide +kernel)) (by decide +kernel)
def ZzT : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384,32768,131072,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def ZzU : List Nat := [1,4,16,256,4096,65536,262144,524288,1048576,16777216,268435456]
def Zwu := Ze ZiT.cuts
def Zwv := Ze (ZiT.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zww : ZE true Zdx ZbV Ztq ZiT 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) ZzT ZzU Zwu Zwv := Zu ZiS ZzS (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBw : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhb : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwx : Zq true ZbV 4 Zhb := Zi (nl := 0) (nx := []) (Zb ZBw 1 [0]) Zww (Zp true ZbV 3) rfl rfl (by decide +kernel)
def ZCM := Ze Zhb
set_option maxRecDepth 16384 in
lemma ZCN : 1 = Zhb.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBx : ZN true Zdx ZbV 5 := Zr ZiS Zwx (by decide +kernel)

def ZbW : Nat := 3381691970726276846
def Zdy : List Nat := [0,1,2,3]
def Ztr : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
lemma ZiU : Zv ZbW Zdy Ztr = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwy : Zc true Zdy ZbW (65280,3,[0,1,2],false) := Zh (w := 8) ZiU ZaN Zbh (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlz : List ZB := [(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsd : ∀ p ∈ Zlz, Zc true Zdy ZbW p := by
  intro p hp
  simp only [Zlz, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zwy
set_option maxRecDepth 16384 in
def ZBy : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiV : ZI := (ZBy.map (ZL true Zlz),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzV : ZF true Zdy ZbW ZiV := Zz (Zs Zsd (by decide +kernel)) (by decide +kernel)
def ZzW : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def ZzX : List Nat := [1,16,256,4096,16384,32768]
def Zwz := Ze ZiV.cuts
def ZwA := Ze (ZiV.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwB : ZE true Zdy ZbW Ztr ZiV 1 1 63 10 6 64 18300341342965825 1152921504606846975 ZzW ZzX Zwz ZwA := Zu ZiU ZzV (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBz : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhc : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwC : Zq true ZbW 3 Zhc := Zi (nl := 0) (nx := []) (Zb ZBz 1 [0]) ZwB (Zp true ZbW 2) rfl rfl (by decide +kernel)
def ZCO := Ze Zhc
set_option maxRecDepth 16384 in
lemma ZCP : 1 = Zhc.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBA : ZN true Zdy ZbW 4 := Zr ZiU ZwC (by decide +kernel)

def ZbX : Nat := 9838901514780462284
def Zdz : List Nat := [0,1,2,3,4]
def Zts : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,17,21),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
lemma ZiW : Zv ZbX Zdz Zts = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwD : Zc true Zdz ZbX (16711935,4,[1,0,4,2],false) := Zh (w := 0) ZiW ZiL Ztk (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlA : List ZB := [(16711935,4,[1,0,4,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zse : ∀ p ∈ ZlA, Zc true Zdz ZbX p := by
  intro p hp
  simp only [ZlA, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZwD
set_option maxRecDepth 16384 in
def ZBB : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiX : ZI := (ZBB.map (ZL true ZlA),[],[[]],[2,3,6,7,10,11,14,15,17,19,23,27,31],[0,1,4,5,8,9,12,13,16,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzY : ZF true Zdz ZbX ZiX := Zz (Zs Zse (by decide +kernel)) (by decide +kernel)
def ZzZ : List Nat := [4,8,64,128,1024,2048,16384,32768,131072,524288,8388608,134217728,2147483648]
def ZAa : List Nat := [1,2,16,32,256,512,4096,8192,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def ZwE := Ze ZiX.cuts
def ZwF := Ze (ZiX.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwG : ZE true Zdz ZbX Zts ZiX 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) ZzZ ZAa ZwE ZwF := Zu ZiW ZzY (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBC : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhd : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwH : Zq true ZbX 4 Zhd := Zi (nl := 0) (nx := []) (Zb ZBC 1 [0]) ZwG (Zp true ZbX 3) rfl rfl (by decide +kernel)
def ZCQ := Ze Zhd
set_option maxRecDepth 16384 in
lemma ZCR : 1 = Zhd.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBD : ZN true Zdz ZbX 5 := Zr ZiW ZwH (by decide +kernel)

def stop_T : Nat := 6196109759511015424
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,26,27),(1,12,14),(2,8,12),(3,4,12),(4,2,18),(5,0,32)]
set_option maxHeartbeats 0 in
lemma stop_B : Zv stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma stop_s_0 : Zc true stop_R stop_T (6148914691236517205,7,[4,2,5,1,3],false) := Zh (w := 0) stop_B Zlb ZBQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_1 : Zc true stop_R stop_T (1229782938247303441,6,[4,2,5,3],false) := Zh (w := 0) stop_B Zcp Zla (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_2 : Zc true stop_R stop_T (17361641481138401520,7,[4,5,1,0,3],false) := Zh (w := 4) stop_B Zlf ZBW (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_3 : Zc true stop_R stop_T (2459565876494606882,6,[2,4,5,3],false) := Zh (w := 1) stop_B ZcW ZrA (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_4 : Zc true stop_R stop_T (1085102592571150095,7,[4,1,5,0,3],false) := Zh (w := 0) stop_B Zbg ZsM (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_5 : Zc true stop_R stop_T (93823560602965,5,[2,5,1,3],false) := Zh (w := 0) stop_B Zdl Zlk (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_6 : Zc true stop_R stop_T (18446462603027742720,6,[2,1,5,3,0],false) := Zh (w := 16) stop_B Zdm ZsU (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_7 : Zc true stop_R stop_T (4294967295,6,[4,2,3,0,1],false) := Zh (w := 0) stop_B ZiB ZBc (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_8 : Zc true stop_R stop_T (18374686483949813760,4,[2,1,5,0],false) := Zh (w := 24) stop_B ZiD ZBf (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_9 : Zc true stop_R stop_T (12297829382473034410,8,[2,4,1,5,3],false) := Zh (w := 1) stop_B Zas Zth (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_10 : Zc true stop_R stop_T (3689348814741910323,8,[2,4,5,3,0],false) := Zh (w := 0) stop_B Zag Ztp (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_11 : Zc true stop_R stop_T (71777214294589695,5,[5,4,1,2,0],false) := Zh (w := 0) stop_B ZiS ZBx (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_12 : Zc true stop_R stop_T (187647121205930,5,[2,5,1,3],false) := Zh (w := 1) stop_B Zdl Zlk (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_13 : Zc true stop_R stop_T (3689292520605548544,4,[2,5,3,0],false) := Zh (w := 16) stop_B Zeu Zll (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_14 : Zc true stop_R stop_T (868082074056920076,4,[4,5,0,3],false) := Zh (w := 2) stop_B Zbz Zcs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_15 : Zc true stop_R stop_T (4294901760,4,[2,1,0,3],false) := Zh (w := 16) stop_B ZiU ZBA (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_16 : Zc true stop_R stop_T (4278255360,4,[2,4,1,0],false) := Zh (w := 8) stop_B Zdv Zlw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_17 : Zc true stop_R stop_T (1085086035472220160,4,[1,5,3,0],false) := Zh (w := 16) stop_B Zbz Zcs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_18 : Zc true stop_R stop_T (3674993371882992384,4,[2,4,5,0],false) := Zh (w := 8) stop_B Zdv Zlw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_19 : Zc true stop_R stop_T (14355442858917939,4,[2,5,4,0],false) := Zh (w := 0) stop_B Zdt ZiO (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_20 : Zc true stop_R stop_T (4222189076152335,4,[1,5,4,0],false) := Zh (w := 0) stop_B Zdt ZiO (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_21 : Zc true stop_R stop_T (18446744069414584320,5,[0,3,1,2,4],true) := Zh (w := 32) stop_B ZiW ZBD (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List ZB := [(6148914691236517205,7,[4,2,5,1,3],false),(1229782938247303441,6,[4,2,5,3],false),(17361641481138401520,7,[4,5,1,0,3],false),(2459565876494606882,6,[2,4,5,3],false),(1085102592571150095,7,[4,1,5,0,3],false),(93823560602965,5,[2,5,1,3],false),(18446462603027742720,6,[2,1,5,3,0],false),(4294967295,6,[4,2,3,0,1],false),(18374686483949813760,4,[2,1,5,0],false),(12297829382473034410,8,[2,4,1,5,3],false),(3689348814741910323,8,[2,4,5,3,0],false),(71777214294589695,5,[5,4,1,2,0],false),(187647121205930,5,[2,5,1,3],false),(3689292520605548544,4,[2,5,3,0],false),(868082074056920076,4,[4,5,0,3],false),(4294901760,4,[2,1,0,3],false),(4278255360,4,[2,4,1,0],false),(1085086035472220160,4,[1,5,3,0],false),(3674993371882992384,4,[2,4,5,0],false),(14355442858917939,4,[2,5,4,0],false),(4222189076152335,4,[1,5,4,0],false),(18446744069414584320,5,[0,3,1,2,4],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_Z_ok : ∀ p ∈ stop_Z, Zc true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(0,0,3)]),(2,[(0,0,3)]),(5,[]),(6,[]),(0,[(0,2,4)]),(3,[(0,2,3)]),(1,[(0,2,3)]),(7,[(0,0,3)]),(8,[(1,1,2)]),(0,[(3,2,4)]),(0,[(2,2,4)]),(8,[]),(0,[(1,2,4)]),(1,[(1,2,3)]),(1,[(3,2,3)]),(3,[(3,2,3)]),(1,[(2,2,3)]),(9,[]),(10,[]),(4,[]),(2,[(0,0,4)]),(10,[(0,1,3)]),(4,[(0,0,4)]),(10,[(0,1,3),(1,2,5)]),(7,[]),(10,[(0,1,3),(1,1,3)]),(10,[(0,1,3),(1,1,3),(3,5,6)]),(11,[]),(12,[]),(2,[(1,0,4)]),(3,[(1,1,3)]),(9,[(1,1,4)]),(10,[(1,1,3)]),(0,[(1,0,4),(3,3,5)]),(4,[(1,0,4),(3,1,5)]),(2,[(1,0,4),(3,2,5)]),(6,[(2,0,1)]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(10,[(1,1,3),(3,2,5)]),(10,[(3,1,3)]),(10,[(3,1,3),(1,2,5)]),(2,[(3,0,4)]),(18,[]),(10,[(2,1,3)]),(10,[(2,1,3),(1,2,5)]),(2,[(2,0,4),(1,1,5)]),(9,[(2,1,4)]),(2,[(2,0,4)]),(4,[(2,0,4)]),(9,[(0,3,4)]),(2,[(0,1,4)]),(10,[(0,2,3)]),(4,[(0,2,4)]),(9,[(0,3,4),(1,2,5)]),(9,[(0,3,4),(1,2,5),(1,0,6)]),(19,[]),(2,[(3,1,2)]),(9,[(0,3,4),(1,2,5),(2,0,6)]),(2,[(0,1,4),(1,2,5)]),(20,[]),(10,[(3,2,3)]),(2,[(1,1,4)]),(3,[(1,2,3)]),(9,[(1,3,4)]),(4,[(1,2,4),(0,3,5)]),(2,[(1,1,4),(0,3,5)]),(10,[(1,2,3)]),(4,[(1,2,4)]),(21,[]),(9,[(3,3,4)]),(2,[(3,1,4)]),(10,[(2,2,3)]),(2,[(2,1,4)]),(9,[(2,3,4)]),(4,[(2,2,4)]),(2,[(0,0,1)]),(10,[(0,1,2)]),(4,[(0,0,2)]),(2,[(1,0,1)]),(10,[(1,1,2)]),(10,[(2,1,2)]),(2,[(2,0,1)]),(4,[(2,0,2)]),(10,[(3,1,2)]),(2,[(3,0,1),(1,2,5)]),(0,[(3,0,2),(1,3,5)]),(12,[(1,1,2)]),(2,[(3,0,1)])]
set_option maxRecDepth 16384 in
def stop_t : ZI := (stop_C.map (ZL true stop_Z),[],[[]],[12,13,18,19,20,21,22,23,26,28,29,30,32,33,34,35,36,37,38,39,48,50,51,52,53,54,55,56,58,60,62],[0,1,2,3,4,5,6,7,8,9,10,11,14,15,16,17,24,25,27,31,40,41,42,43,44,45,46,47,49,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_tp : ZF true stop_R stop_T stop_t := Zz (Zs stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4096,8192,262144,524288,1048576,2097152,4194304,8388608,67108864,268435456,536870912,1073741824,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,281474976710656,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,16384,32768,65536,131072,16777216,33554432,134217728,2147483648,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,562949953421312,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := Ze stop_t.cuts
def stop_K16 := Ze (stop_t.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_cfg : ZE true stop_R stop_T stop_E stop_t 96 96 8589934591 31 33 8589934592 (ofL [8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824,68719476744,4398046511616,281474976743424,18014398511579136,134217728,8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := Zu stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[6,15,7,28,44,63,43,42,50,67,45,71,35,87,47,91],[1,77,81,57,41,68,79,59,36,74,25,84,5,4,88,51],[61,21,17,76,0,22,32,11,31,10,18,20,2,3,23,96],[39,9,34,48,52,27,97,16,12,37,78,49,75,69,8,98],[99,46,89,55,54,80,26,40,104,103,101,102,100,90,56,82],[29,70,92,105,106,95,24,85,33,86,30,19,13,53,94,60],[108,107,65,62,64,14,38,72,73,93,66,113,111,116,119,114],[110,117,118,120,58,83,115,109,112]]
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := [[w168,w8,w1,w11,w0,w2],[w8,w1,w11,w18,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_5 : Zq true stop_T 5 stop_d_5 := Zi (nl := 0) (nx := []) (Zb stop_P 0 []) stop_cfg (Zp true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := Ze stop_d_5
set_option maxRecDepth 16384 in
lemma stop_n_5 : 2 = stop_d_5.length := rfl
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := [[0xff00ffff00ff00,w5,w4,w3,w1,w0],[w131,w5,w4,w3,w1,w2],[w8,w3,w1,w11,w0,w2],[w5,w3,w1,w11,w0,w12],[w168,w5,w1,w11,w0,w2],[0x303030003030300,w132,w5,w1,w0,w2],[0x3030000030303030,w5,w133,w1,w0,w2],[0x3030300030303000,w132,w5,w1,w0,w2],[w35,w4,w3,w1,w0,w2],[w5,w133,0xfcfcfffffcfcfcfc,w1,w0,w2],[w5,w1,w11,w18,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_6 : Zq true stop_T 6 stop_d_6 := Zi (nl := 2) (nx := stop_x_5) (Zb stop_P 63 [0xec6d6df1ff1f8811,0xe740e53edd4dbdec,0x9b9b3e70e572f4d1,0xf5d5d1e9b779b9b7,0x9b111e7c2d2d1ec0,0x2fbd1e79b779b70e,0x92f770e570e58]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := Ze stop_d_6
set_option maxRecDepth 16384 in
lemma stop_n_6 : 11 = stop_d_6.length := rfl
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := [[w120,w5,w4,w3,w1,w0,w12],[w120,w63,w5,w4,w3,w1,w0],[w120,w8,w4,w3,w1,w0,w2],[w106,w85,w5,w4,w3,w1,w2],[w63,w8,w4,w3,w1,w0,w2],[w8,w4,w3,w15,w1,w0,w2],[w8,w4,w3,w1,w0,w2,w12],[w5,w4,w3,w28,w1,w14,w2],[w5,w4,w3,w15,w1,w0,w12],[0xffffff00,w5,w4,w3,w1,w0,w2],[0xff00ff00ff00,w5,w4,w3,w1,w0,w2],[0xff00ff00ff0000,w5,w4,w3,w1,w0,w2],[w132,w5,w3,w1,w0,w2],[w36,w4,w3,w1,w0,w2,w12],[w5,w4,w3,0xff000000ff00ff00,w1,w0,w2],[w5,w4,w3,0xff00ff000000ff00,w1,w0,w2],[w5,w4,w3,w45,w1,w0,w2],[w5,w4,w3,w1,0xff00ff00ffffff00,w0,w2],[w5,w4,w3,w1,0xff00ffffff00ff00,w0,w2],[w5,w4,w3,w1,w0,w52,w2],[w5,w4,w3,w1,w0,w2,0xffffffff0000ff00],[w5,w4,w3,w1,w0,w2,0xffffffff00ff0000],[w5,w4,w3,w1,w0,w2,w60],[w5,w133,w3,w1,w0,w2],[w5,w3,w1,w11,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_7 : Zq true stop_T 7 stop_d_7 := Zi (nl := 11) (nx := stop_x_6) (Zb stop_P 471 [0x54d441e81e1332e5,0xc2c5efc10e51e11e,0xf110220cccc2c1c1,0x1cc11cc1efc02f02,0x5e0d882e11ebcbd1,0xc011222e12c1c1c1,0xcc0e11e0d1a2fccc,0x40fcc3eec6d2e30f,0xcc2c1ccc1c2c1eec,0xe1022012fcccc2c,0xcd0f13ecd1cd0ecc,0xf5e1cc11c112c5e7,0xd4e10e51f10e0112,0xd5e450f1e51e100b,0xe60f5b5b2d2d0114,0x60f5e22e41d1d2c0,0x3e92e51e01e160f,0xd00e40e51e01e40e,0xea1c1c1e85b5b6d6,0x41ea3e8110e42e10,0xde0fb2fed7d7ded4,0xb72e9b1177f0f5d5,0x11ed7d5d5ded9b79,0x1177ded7ded3e27d,0xe41e25d75d71e25d,0xf5e7c0e61f110e22,0x441e13e4d2f11c2,0x40e13e94e511dc11,0xe63e96e55e00e62e,0xe15e96e5116d1108,0xc5e85e0dc1e10040,0x6d1106e62e11c112,0x1e13e61c1175e811,0x12c3e8bcbc7e01e4,0xe61e41e0441e01c1,0xc1c0ea5e8d7d07d0,0xd5e06e601dcdc662,0xe42c1c422f22f5e9,0xc112c5ead2d1ce05,0x71f79b779b009e11,0x232f32f11e2f771f,0xb01f7781f771e32e,0x1f1170e32e9b7119,0xe5c5e31e10e32ea7,0xf75544dc5e5c40fa,0x1e3f2f667711f791,0x650e350f0e4662e5,385910]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := Ze stop_d_7
set_option maxRecDepth 16384 in
lemma stop_n_7 : 25 = stop_d_7.length := rfl
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := [[w120,w5,w4,w3,w1,w0,w2],[0xffff0000,w5,w4,w3,w1,w0,w2],[w106,w5,w4,w3,w1,w0,w2],[0xffff00000000,w5,w4,w3,w1,w0,w2],[w85,w5,w4,w3,w1,w0,w2],[w63,w5,w4,w3,w1,w0,w2],[w8,w4,w3,w1,w0,w2],[w5,w4,w3,w28,w1,w0,w2],[w5,w4,w3,w15,w1,w0,w2],[w5,w4,w3,w1,w34,w0,w2],[w5,w4,w3,w1,w0,w14,w2],[w5,w4,w3,w1,w0,w2,w12],[w5,w4,w3,w1,w0,w2,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_8 : Zq true stop_T 8 stop_d_8 := Zi (nl := 25) (nx := stop_x_7) (Zb stop_P 618 [0x1efd2cdc5eab5e6b,0x42dc240dc0e32c4,0x5e6b40fae6b0b4d4,0xc4fd9fd2e900feab,0x44d4344dc4dc48c8,0x2e3c8e048c8c33bd,0xe021f21f0e70f0e0,0xe022e013f0e003f0,0xf70f21f00fe3c04f,0xe038c8c31e070f21,0x1e231e00e38c8c31,0x25e3b9c9c1e22d2d,0x3e20e02c20e00f0e,0xf00f01e3b30e223f,0x2e2bcbc01100bc00,0xc11a00fe3bbc0bc0,0x50f2e26a00f2ead,0x22d2d1e22e6dc1dc,0x4b33f4b1e29c9c1e,0x3d3d1e21d1d1e23e,0x2e253f0e243f0e2,0x10bca1fa1f00e4b0,0x2fe4b1e32e2bcbc1,0x1e20e32eaa1f11a0,0xf0e02e4c8e0326e3,0x3e00e231f31f0e80,0xe90f02fe030e063f,0x80f1131f00fe4c2,0x50f2e0431f80f41e,0x35ebb5e7b0e02e40,0xb3341f41f0ea0f0e,0xae7b0e300e320e30,0x41f02febb5e7b11f,0x1e3a0f1141fa0f11,0xdbe9c2e3bd2e31e1,0xc1c2c1c2c04fe5b2,0x2201c2c1c2c1c222,0x2011f40f01ff0f0,0xc0e008fefb0cfe02,0x1f11b0f00b0fb0f1,0xb1fb0fb1fb0f1e0b,0xf030e073f3e00e2,0xe8b1e01dc1dc2e0e,0xf37ecb5e8bf0f03f,0x1d31c0e300fecb83,0x662e9333d342f42f,0xe320e3ab3e393f,0x6e3d0f4466dc0e3,0xf44c1f08fe0c0cfe,0x3e0c1fc1f1c0e0a3,0x3e33e091f0b3f4e3,0x2e2ce1b2e30e20e0,0x6fedb9e1b5b22e1b,0x2d1f11a1edb52f20,0x61d21c2e23d22c2e,0x3e2e0f0d1fad1f,0xb2281f0e235e21e4,0xb5bc3f7e0b01fae0,0xf1110f0afeeb5e0,0xf48c8c420f1110f2,0xf10f20f20f10f10,0x43d0f41e120f20f1,0x1210118c8c3e34d,0xfe1f01e2b4dab421,0xc02e2bcbc110bce1,0xd26d2e25b20038c8,0x2eae1f11a0afe2b2,0x1e11c2e22c238c8c,0x62f2e2d3f118c8c3,0x5e2300]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := Ze stop_d_8
set_option maxRecDepth 16384 in
lemma stop_n_8 : 13 = stop_d_8.length := rfl
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w5,w4,w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_9 : Zq true stop_T 9 stop_d_9 := Zi (nl := 13) (nx := stop_x_8) (Zb stop_P 31 [0xfeac5e6c01fae6c,0xd3d1d3d1d3d1d3d0,0xf91fe0f1d3d1d3d1,0xf0f4d62fd0f11f40,0x50fbd52f81f]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := Ze stop_d_9
set_option maxRecDepth 16384 in
lemma stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_L : ZN true stop_R stop_T 10 := Zr stop_B stop_l_9 (by decide +kernel)

def Zg : Nat := 6196109759511015424
set_option maxHeartbeats 0 in
lemma ZkD : Zg < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZkE : ZaM Zg stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwI : Zc true stop_R stop_T (3689348814741910323,8,[2,4,5,3,0],false) := Zh (w := 0) stop_B Zag Ztp (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwJ : Zc true stop_R stop_T (12297829382473034410,8,[2,4,1,5,3],false) := Zh (w := 1) stop_B Zas Zth (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwK : Zc true stop_R stop_T (17660905525264,3,[3,5],false) := Zh (w := 4) stop_B Zcn ZdU (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwL : Zc true stop_R stop_T (1229782938247303441,6,[4,2,5,3],false) := Zh (w := 0) stop_B Zcp Zla (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwM : Zc true stop_R stop_T (1085102592571150095,7,[4,1,5,0,3],false) := Zh (w := 0) stop_B Zbg ZsM (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwN : Zc true stop_R stop_T (11574427654092267680,5,[4,5,1,3],false) := Zh (w := 5) stop_B Zex Ztc (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwO : Zc true stop_R stop_T (4278190080,3,[2,1,0],false) := Zh (w := 24) stop_B ZaN Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwP : Zc true stop_R stop_T (2863311530,5,[2,4,1,3],false) := Zh (w := 1) stop_B Zcz Zlo (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwQ : Zc true stop_R stop_T (18446462603027742720,6,[2,1,5,3,0],false) := Zh (w := 16) stop_B Zdm ZsU (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwR : Zc true stop_R stop_T (1426085120,3,[4,2,1],false) := Zh (w := 8) stop_B ZaC ZaQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsf : Zc true stop_R stop_T (217020518463700992,3,[0,3,4],true) := Zh (w := 32) stop_B ZaC ZaQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsg : Zc true stop_R stop_T (868082074056920076,4,[4,5,0,3],false) := Zh (w := 2) stop_B Zbz Zcs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsh : Zc true stop_R stop_T (1085086035472220160,4,[1,5,3,0],false) := Zh (w := 16) stop_B Zbz Zcs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsi : Zc true stop_R stop_T (4222189076152335,4,[1,5,4,0],false) := Zh (w := 0) stop_B Zdt ZiO (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsj : Zc true stop_R stop_T (3472328296227680304,6,[4,0,3,5],false) := Zh (w := 4) stop_B ZcT Zrw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsk : Zc true stop_R stop_T (9570295239278626,3,[2,5,4],false) := Zh (w := 1) stop_B ZaC ZaQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsl : Zc true stop_R stop_T (2863267840,3,[2,1,3],false) := Zh (w := 17) stop_B ZaN Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsm : Zc true stop_R stop_T (361700864190383365,4,[4,5,1,3],false) := Zh (w := 0) stop_B Zir ZsJ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsn : Zc true stop_R stop_T (3674937296789962752,3,[2,5,0],false) := Zh (w := 24) stop_B ZaN Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zso : Zc true stop_R stop_T (13889313184910721216,4,[4,5,0,3],false) := Zh (w := 6) stop_B Zbz Zcs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsp : Zc true stop_R stop_T (2694881440,3,[4,3,1],false) := Zh (w := 5) stop_B ZaN Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsq : Zc true stop_R stop_T (1224997790627664128,3,[4,2,5],false) := Zh (w := 8) stop_B ZaC ZaQ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZlB : List ZB := [(3689348814741910323,8,[2,4,5,3,0],false),(12297829382473034410,8,[2,4,1,5,3],false),(17660905525264,3,[3,5],false),(1229782938247303441,6,[4,2,5,3],false),(1085102592571150095,7,[4,1,5,0,3],false),(11574427654092267680,5,[4,5,1,3],false),(4278190080,3,[2,1,0],false),(2863311530,5,[2,4,1,3],false),(18446462603027742720,6,[2,1,5,3,0],false),(1426085120,3,[4,2,1],false),(217020518463700992,3,[0,3,4],true),(868082074056920076,4,[4,5,0,3],false),(1085086035472220160,4,[1,5,3,0],false),(4222189076152335,4,[1,5,4,0],false),(3472328296227680304,6,[4,0,3,5],false),(9570295239278626,3,[2,5,4],false),(2863267840,3,[2,1,3],false),(361700864190383365,4,[4,5,1,3],false),(3674937296789962752,3,[2,5,0],false),(13889313184910721216,4,[4,5,0,3],false),(2694881440,3,[4,3,1],false),(1224997790627664128,3,[4,2,5],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsr : ∀ p ∈ ZlB, Zc true stop_R stop_T p := by
  intro p hp
  simp only [ZlB, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZwI
  · exact ZwJ
  · exact ZwK
  · exact ZwL
  · exact ZwM
  · exact ZwN
  · exact ZwO
  · exact ZwP
  · exact ZwQ
  · exact ZwR
  · exact Zsf
  · exact Zsg
  · exact Zsh
  · exact Zsi
  · exact Zsj
  · exact Zsk
  · exact Zsl
  · exact Zsm
  · exact Zsn
  · exact Zso
  · exact Zsp
  · exact Zsq
set_option maxRecDepth 16384 in
def ZBE : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(3,[(0,2,3)]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(3,[(1,2,3)]),(1,[(1,3,4)]),(14,[(1,2,3)]),(1,[(2,1,4)]),(1,[(2,1,4),(0,0,3),(1,2,6)]),(1,[(1,1,4),(0,0,5)]),(1,[(2,1,4),(1,3,4)]),(1,[(2,1,4),(1,3,5)]),(4,[(0,0,3)]),(1,[(0,0,4)]),(16,[]),(17,[]),(18,[]),(7,[(1,0,2)]),(1,[(1,1,4)]),(1,[(1,1,3)]),(1,[(1,0,2),(1,2,3)]),(19,[]),(20,[]),(14,[(0,2,3)]),(0,[(1,1,3),(0,0,5)]),(1,[(1,0,2)]),(21,[]),(1,[(1,0,2),(1,1,4),(1,2,3)]),(0,[(0,2,3),(1,1,3)]),(0,[(1,1,3),(0,2,5)]),(0,[(1,2,3)]),(0,[(0,2,3)]),(1,[(1,0,2),(1,1,4)]),(0,[(1,1,3)]),(1,[(1,0,2),(1,1,4),(0,5,6)]),(0,[(1,1,2)]),(1,[(1,2,4)]),(1,[(1,1,2)]),(1,[(1,2,3)]),(1,[(1,1,4),(1,2,3)]),(4,[(2,2,4)]),(1,[(0,0,4),(1,3,5)]),(4,[(0,0,2)]),(1,[(0,0,1)]),(1,[(0,0,1),(1,3,5)]),(1,[(0,1,4)])]
set_option maxRecDepth 16384 in
def ZdW : List ZQ := ZBE.map (ZL true ZlB)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZdH : ∀ x ∈ ZdW, ZbY true stop_R stop_T x := Zs Zsr (by decide +kernel)
set_option maxRecDepth 16384 in
def Zpn : List Nat := []
set_option maxRecDepth 16384 in
def Zpo : List Nat := [13042714,13042744,7185036,13042202,11222112,2671136,15678560,15174178,2670612,8250252,10625170,13042708,13043226,13043256,6765664,15174176,13042232,15062746,15154272,3719712,11149459,10625171,15678549,11149472,12214668,11151904,2760864,7156832,2670739,2760851,7289952,7158880,13044256,11149458,15678561,7185058,7186978,7187106,12976140,6633178,11484256,7152660,7185292,10616978,12016722,12016736,15705811,3985748,16239372,7185948,16771037,16769997,12532832,16211040,10959968,16638860,8222419,8246869,3719456,2695315,10685536,12215180,7156429,16741325,10616979,15678547,11083923,12182412,11415763,10891475,10891474,8246995,11684384,8246867,11690380,15677139,15154259,16742099,12214676,3721760,7289939,7198293,11149964,11166604,10625184,13077024,13042720,12982816,15154273,16073746,15025170,13042706,15706786,11584418,11850322,16111314,15174156,15062738,4055948,16239398,7309858,8250274,8251938,10979874,16727136,2963162,11149466,3719444,7185938,15706778,11951200,8234707,8221645,15678563,11415762,12444556,12214674,3719445,16239396,11584032,15677138,15678576,7289968,7158896,11484272,7185940,3986016,7156848,15678049,2760850,16239380,15174192,11850336,16077920,16107040,10886256,8338544,8223856,11418736,11117196,15058452,15154288,7289953,7158881,15678548,16107028,16107020,7185042]
set_option maxRecDepth 16384 in
def Zk : List (List Nat) := [[2,6,11,9,7,14,3,1048705,0,4,10,1,1377,8,12,16],[29,1773,1759,1848,4716,15,4873,2693,1048706,4822,1824,1381,1901,4710,2296,4046],[2661,2653,17,4498,1428,1899,1417,4786,1432,3693,5,2704,2279,4767,4707,1889],[2766,1048703,4097,1387,4735,3726,2484,1048707,4507,1550,2087,1767,2330,1438,27,3837],[2452,13,2817,4213,1168,1048708,1870,1639,25,1952,1468,1810,1048709,19,1940,2744],[1208,2783,1048710,44,1172,2293,4229,2421,1048702,1680,1564,4761,2347,1909,3744,2718],[1383,2492,30,1661,2874,3918,2444,1558,1048697,2108,1048701,3484,4512,2834,3969,1379],[2712,1818,2848,4004,1692,4540,2823,1413,3928,1048700,1048713,1048711,34,1048712,2311,2509],[4511,2539,4264,1048699,1174,4246,2488,1048714,2362,1170,1442,2522,2590,1533,2574,1614],[3979,1048698,2070,4058,1966,1062,1048696,1048694,4733,35,2573,4297,42,4734,4410,4557],[4708,4109,2344,1048720,4020,4524,4280,1431,2313,2769,3517,4499,1464,4420,1233,1482],[4489,1048717,1879,4290,2953,1452,4825,1048695,4359,2791,1921,1048715,41,2283,36,3709],[2441,43,1048723,1048718,1204,3717,1998,1960,1048704,1048729,1342,964,2244,1397,4842,1444],[3004,1048692,1048693,1048691,4506,2913,18,2556,1448,3777,2159,1048719,1356,1453,4501,1446],[2949,37,1048683,1048726,2102,2639,1166,4741,1823,1891,1875,39,966,2276,4721,1072],[1048687,1048684,1048688,2212,2460,1178,2669,46,3603,1048722,1048690,22,3043,4532,2084,4527],[1954,4720,2655,3094,48,1048716,1048731,1048728,1048745,4286,1000]]
set_option maxHeartbeats 0 in
lemma ZwS : Zdg Zg Zpn = true := by decide +kernel
lemma capStep {D D' : List Zj} (hD : Zd Zg D) (hs : List Nat) (h : Zeo Zg ZdW D Zpo Zpn D' hs = true) : Zd Zg D' := ZjB ZkD ZkE ZdH hD ZwS D' hs h
lemma capStepP (CP : List Nat) (hH : Zdg Zg CP = true) {D D' : List Zj} (hD : Zd Zg D) (hs : List Nat) (h : Zeo Zg ZdW D Zpo CP D' hs = true) : Zd Zg D' := ZjB ZkD ZkE ZdH hD hH D' hs h
set_option maxRecDepth 16384 in
def Zf : List (List Nat) := [[w0,w2,w1,w4,w3,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15],[w16,w17,w19,w21,w18,w22,w20,w23,w25,w24,w26,w27,w29,w30,w28,w31],[w33,w32,w37,w34,w35,w40,w38,w39,w36,w43,w42,w41,w44,w46,w49,w48],[w45,w50,w51,w53,w52,w56,w59,w57,w58,w55,w62,w61,w66,w65,w60,w64],[w47,w70,w69,w68,w54,w73,w72,w78,w79,w63,w76,w77,w71,w74,w67,w75],[w84,w82,w81,w83,w93,w88,w89,w90,w91,w92,w87,w80,w86,w99,w103,w101],[w102,w97,w96,w104,w100,w94,w98,w95,w117,w116,w113,w115,w114,w108,w112,w110],[w111,w107,w109,w129,w128,w125,w126,w127,w121,w123,w124,w122,w159,w156,w158,w157],[w151,w152,w153,w154,w155,w147,w148,w149,w150,w144,w106,w138,w139,w119,w140,w141],[w142,w143,w146,w145,w135,w137,w134,w136,w196,w194,w195,w188,w189,w191,w192,w193],[w186,w187,w179,w181,w131,w190,w183,w184,w85,w180,w172,w173,w174,w175,w182,w177],[w185,w176,w169,w171,w178,w170,0x300ff333333ff,0xfdfcfffcfcfcfcfc,0x5555557755557777,0x5555575755557777,0x5555777755007700,0xff55ffffff44ffcc,0xf555fffff000f000,0xd0d0f0f0c0c0c0c0,0x5577000077770000,0xffffff0055ff0000],[0xfffcff00cccccc00,0xfffffc00cccccc00,0xff00ff5fff5fff,0xff0fff00ffffff,0xffffff0000ff00,0x5500ff0000000000,0x555555ff55ff55ff,0x5555ff005555ff00,0xff55ffffff00ff00,0xffffffff5500ff00,0x5555ffff55ffffff,0x5577557777777777,0xffffffff55ff0000,0xaaaaa8a8aaaa8888,0xaaaaaa88aaaa8888,0xfffcffccf0f00000],[0xfffff000ccccc000,0xffffff00f0f00000,0xfcfcfcfcfcfcfc00,0xfff0ff00f0f0f000,0xfcfcfc00cccccc00,0xffccf0c0ccccc0c0,0xfaf8faf8f8f8f8f8,0xfffff000fffff,0xff33ff00ff33ff,0xffffff00000000,0xa8a8a8a888888888,0xaa88aa8888888888,0xaaaa0000aa000000,0xaaaaaa00aa00aa00,0xaaaaaaaaa000a000,0xaaaaaaaaaa000000],[0xfafafafafaf0faf0,0xaaaaaaaaaaa0aaa0,0xaaaaaaaaaaaaaa00,0xf0a0f0a0f000f000,0xf0f0f000f000f000,0xf0f0f0c0f0f0f0c0,0xfaaafaaaf000f000,0xfaf0faf0aa00aa00,0xff00f000ff000000,0xff00ff00a000a000,0xffffff00fffff000,0xffccffccffcc0000,0xffccffccffcccccc,0xfff0f0f0ff000000,0xfff0fff0fff00000,0xfffcffccfffcffcc],[0xffff0000f0000000,0xfffff000f000f000,0xfffff0f0ff00f000,0xffffff00fff0ff00,0xffffffccff00ff00,0xffffffccffccffcc,0xfffffff0ff00ff00,0xfffffffffcfccccc,0xffffffffff00cc00,0xffffffffff00f000,0xffffffffffcc0000,0xffffffffffcccccc,0xfffffffffff00000,0xfffffffffff0ff00,0xfcfc0000cccc0000,0xfffffcfcffffcccc],[0xffcccccccccccccc,0xffffffccffffcccc,0xff00000000000000,0xff00cc00ff00cc00,0xffa0ffa0ffa0ffa0,0xffffa0a0ffffa0a0,0xffffaaaaffff0000,0xffffcccc00000000,0xffffffffa0a0a0a0]]
def ZwT : List Zj := Zo Zf 512 3 (unB 30 0x2073a02c 1)
def ZwU : List Nat := [3600,2058,1413,2308,3598]
set_option maxHeartbeats 0 in
lemma ZwV : Zd Zg ZwT := capStepP ZwU (by decide +kernel) (Zem Zg) (Zn 59 0 0 (Zb Zk 0 (unW 0 0))) (by decide +kernel)
def ZwW : List Zj := Zo Zf 512 4 (unB 44 0x20e039d1087a070502cd802070502c6002070502c08021d0502c087a074c82c2002071282c0802071282c3402071082c08021d0c82c 10)
def ZwX : List Nat := [1368,1405,2097,3624,2371,2088,1725,3569,835,1351]
set_option maxHeartbeats 0 in
lemma Zhe : Zd Zg ZwW := capStepP ZwX (by decide +kernel) ZwV (Zn 59 1 0 (Zb Zk 2 (unW 0xd8fd8f 1))) (by decide +kernel)
def Zho : List Zj := Zo Zf 512 5 (unB 52 0x103c02070502c10040e1c0502c10040e120502c1004065f0502c10f40a040502cc0040a040502c100426040502c10f40a044c82c40040a041282c10040a041282c100406071082c68040a041082c103c02070c82c100426040c82c10040e0a05978 15)
def Zpp : List Nat := [2094,3647,1222,3608,1393,3628,838,1695,2055,1375,2097,1201,1284]
set_option maxHeartbeats 0 in
lemma Zpq : Zd Zg Zho := capStepP Zpp (by decide +kernel) Zhe (Zn 59 10 0 (Zb Zk 11 (unW 0xd1f7d1fdbdb0e7d8f7b5f24f 2))) (by decide +kernel)
def Zhp : List Zj := Zo Zf 512 5 (unB 51 0x2008380e254010010181ce88034020e038850010041c1d0ca002009f40c0b4004010e86816800802074d82d0010f40e9a05a0021e81c120b406c010382416806002070482d0010043a0905a4010a80c140b3410010382816680802070502c 15)
def Zpr : List Nat := [1951,3323,1296,3624,2371,2088,1375,3313,1351,3121,835,2545,1915,3096,841]
set_option maxHeartbeats 0 in
lemma Zps : Zd Zg Zhp := capStepP Zpr (by decide +kernel) Zhe (Zn 59 10 0 (Zb Zk 12 (unW 0xd2f24f7d8fe3fe3f0e7dbdb6ddb 2))) (by decide +kernel)
def Zhq : List Zj := Zo Zf 512 5 (unB 44 0x8920c24029d8020e0382960020e0382908020e0e82920020e03895 5)
def Zpt : List Nat := [3323,15682645,16642956,11153555,3624,2120,835,2417,1166,1725,2055]
set_option maxHeartbeats 0 in
lemma Zpu : Zd Zg Zhq := capStepP Zpt (by decide +kernel) Zhe (Zn 59 10 0 (Zb Zk 5 (unW 0xd1fcd7dbcd 1))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZwY : List Zj := (Zho ++ (Zhp ++ Zhq))
set_option maxRecDepth 16384 in
lemma ZaH : Zd Zg ZwY := (Za Zpq (Za Zps Zpu))
def Zhr : List Zj := Zo Zf 512 6 (unB 58 0x10040607030dd000010181c0c374040041c07030dd004010701c0c374040040e06058dd0040103818163740100406070a1a50040103818169c40100406140598100401018241660404004060625181802030202816510010040607032dd0040103824165e600814080a05978 15)
def Zpv : List Nat := [3903,3886,776,2375,2161,2056,3441,1243,3121,15178272,774,3608,1951,1688,1296,1284]
set_option maxHeartbeats 0 in
lemma Zpw : Zd Zg Zhr := capStepP Zpv (by decide +kernel) ZaH (Zn 59 35 0 (Zb Zk 15 (unW 0x5b29b5df2ee6dff501ef0e6df2e501ef08f7afd1f790001ffc5fc4f 4))) (by decide +kernel)
def Zhs : List Zj := Zo Zf 512 6 (unB 60 0x80100406070502c00100406070502c20080c1c070502c20083006050502c20080c0e050502c2008bc06040502cd040040a040502cd010040a040502c2078040a040502c20081424040502c20080c0a041082c2078040a040c82c0010040607031850010040a04049850040040607030dd 15)
def Zpx : List Nat := [1375,2119,3630,2161,1951,774,1296,2088,1284,3096,3441,15682656,841,3608,3121,1265]
set_option maxHeartbeats 0 in
lemma Zpy : Zd Zg Zhs := capStepP Zpx (by decide +kernel) ZaH (Zn 59 35 0 (Zb Zk 30 (unW 0xacf79f7767fa025dfa5bf6f6dfad8f11f84f7c4fcd69fc4ff2f65f11ff2ff3f6dcd6ddb8e4df0bf 5))) (by decide +kernel)
def Zht : List Zj := Zo Zf 512 6 (unB 52 0x1004065f0a02d103c02070d02d100426040d02d10040a044d82d10f40a044d02d10042a030482d682002070482d680802070482d103c02070482d10040e1c0482d10040e120482d1004065f0482d10f40a040482dc0040a040482d100426040482d 15)
def Zpz : List Nat := [1951,1296,15682672,3624,2503,3121,13046840,15178272,774,1934,778,2057,3441,1499,841,2161]
set_option maxHeartbeats 0 in
lemma ZpA : Zd Zg Zht := capStepP Zpz (by decide +kernel) ZaH (Zn 59 35 0 (Zb Zk 20 (unW 0xa60001ff790001ffa60001ff86f170001ff11f0e7e3f11fd2f24fd2f24f779facfc5f08f24f 5))) (by decide +kernel)
def Zhu : List Zj := Zo Zf 512 6 (unB 54 0x112c02070302d043d0081c0c0b4103c40070302d10012101c0c0b4100484070302d04013501c0c0b6300406070302d040f008b40c0b40008021d0302d040f008740c0b41004061d0302d0401070740c0b4103c025f0302d04010a80c280b4103c02070a02d 15)
def ZpB : List Nat := [1951,1816,2499,3624,15682656,15178272,2161,13046840,772,3313,778,3121,2056,2048,1934,1265]
set_option maxHeartbeats 0 in
lemma ZpC : Zd Zg Zhu := capStepP ZpB (by decide +kernel) ZaH (Zn 59 35 0 (Zb Zk 19 (unW 0x2e63df2663dfcd2ee4df22063df265fe501ef6d2e8f0601ef22 4))) (by decide +kernel)
def Zhv : List Zj := Zo Zf 512 6 (unB 51 0x4260080c0e19481e010701c32c008020316865801004061d0ca4010704c0819480203320ecc6e82002150302dd010042a0605a40f008540c0b40043d038181680d802070302d00c0040e0605a4550081c0c0b486a010381816918802070302d 15)
def ZpD : List Nat := [1951,3583,3884,2499,1296,2161,15178272,774,847,13046840,3313,792,2056,3121,1158,1499]
set_option maxHeartbeats 0 in
lemma ZpE : Zd Zg Zhv := capStepP ZpD (by decide +kernel) ZaH (Zn 59 35 0 (Zb Zk 27 (unW 0xa5df860001ffd8f0a3df2601efe8f8e4df860001fffc5dfb9cdf917df977df263dfcd2db1601ef2270e29f6df78fe501ef2 7))) (by decide +kernel)
def Zhw : List Zj := Zo Zf 512 6 (unB 52 0x40041c050209510041c050209510040607021d14008020332085882002030388568200203038851004060e03885100406070b085100406641d88568041c0502085085418030510d1098020303a7510042a0c019f910042a0c0186510f0020303865 15)
def ZpF : List Nat := [3583,15682645,16642956,11153555,772,3624,1883,1284,2502,841,3313,3096,2097,2220,3547]
set_option maxHeartbeats 0 in
lemma ZpG : Zd Zg Zhw := capStepP ZpF (by decide +kernel) ZaH (Zn 59 35 0 (Zb Zk 16 (unW 0x860001ffe8f860001ff771e0790001ff0960001ffccf0860001ffbcf02601ef 4))) (by decide +kernel)
def Zhx : List Zj := Zo Zf 512 6 (unB 53 0x5c010600c0a0a58008300605052112418030282908020c240141484010701c240a420080d70a0052100406644f82960020e028101484010704c080a480100406074f200200203039952004010181cfe80080080c0e254801004060712a4004060702895 15)
def ZpH : List Nat := [1243,11153555,16642956,15682645,1887,3625,2542,2311,847,841,3313,1691,3453,3608,1348,775]
set_option maxHeartbeats 0 in
lemma ZpI : Zd Zg Zhx := capStepP ZpH (by decide +kernel) ZaH (Zn 59 35 0 (Zb Zk 25 (unW 0x268df4e4df6bf688df790001ffce6df0960001ffccfa60001ff263df263dfe6cdf688df0e65dff8cdf668df73601ef688df0f8cdfd90001ff668df 8))) (by decide +kernel)
def Zhy : List Zj := Zo Zf 512 6 (unB 53 0x41524830060a42008bc180305210042a0c240290802150183814ec080080c0e0a5804004060705210f0020303829084c010181c149a08008380e0a4d010041c07052103c020e03829200401018b41490020080c3a0a42008380e1c052100406071f029 15)
def ZpJ : List Nat := [1887,15682645,16642956,3583,11153555,3625,2502,775,779,3121,2057,2089,841,3759,2545,1351]
set_option maxHeartbeats 0 in
lemma ZpK : Zd Zg Zhy := capStepP ZpJ (by decide +kernel) ZaH (Zn 59 35 0 (Zb Zk 24 (unW 0xd8f190001ff7bf0011fe3fc63df86f9f6df0fbfcdacffbf0af5bfd8f4601ef2601efebf6bf1a0001ff0 6))) (by decide +kernel)
def Zhz : List Zj := Zo Zf 512 6 (unB 53 0x8027d0701a00040107074350002248309009801b0041c0704c0060020e03826000401070741360010a830060a420085418030521005000c01829 9)
def ZpL : List Nat := [3327,772,3441,3088,8254348,3121,1806,2503,15682672,15158369,3625,841,1883]
set_option maxHeartbeats 0 in
lemma ZpM : Zd Zg Zhz := capStepP ZpL (by decide +kernel) ZaH (Zn 59 35 0 (Zb Zk 12 (unW 0x7d1fb5f6601ef5601ef88f89f88f89f88f89ff90001ff 3))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZwZ : List Zj := (((Zhr ++ Zhs) ++ (Zht ++ Zhu)) ++ ((Zhv ++ Zhw) ++ (Zhx ++ (Zhy ++ Zhz))))
set_option maxRecDepth 16384 in
lemma ZM : Zd Zg ZwZ := (Za (Za (Za Zpw Zpy) (Za ZpA ZpC)) (Za (Za ZpE ZpG) (Za ZpI (Za ZpK ZpM))))
def ZhA : List Zj := Zo Zf 512 7 (unB 61 0x80203038181660440f008100c0b28a20080c081405945100406040482ca28802030201904515001018100c4a28a200830060504a8df0080203020190288020302810128144010a8300606512200830060503289100406070201942880203028100ca140020081c0c0b2f2200814080905979 15)
def ZpN : List Nat := [3901,2438,776,3884,15682672,772,1887,3441,1243,2161,3096,3313,15178272,3608,3088,3121]
set_option maxHeartbeats 0 in
lemma ZpO : Zd Zg ZhA := capStepP ZpN (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 50 (unW 0x2457dff8f24b2cd2c3dfdcf260001ff2c3df0a0001ff457df0c5dfecf2c5dfac3df1bf5c01ef538dfcc5df4e3df4d3df7c01ef6c01efecf4d3df6c01ef5c01ef53edff8fdf8df77f040001ffdb01efcb01ef2204fab0001ff22ff3dfff3df26d160001ffc7f2c3dfdcf 14))) (by decide +kernel)
def ZhB : List Zj := Zo Zf 512 7 (unB 60 0x2008140806058dd20080c0a0404a0d8010040607030d120080c0a040a0d18010040607031a520080c0a040a1a520080c0e0605a0980080c0e060592920080c0e060592900080c0e060592980085c0a0605929200814080605a7120080c0e0605a91801004060605981001004060605981 15)
def ZpP : List Nat := [1951,3884,776,2503,2161,3121,3313,774,15178272,3608,13046840,1284,782,3088,1944,2056]
set_option maxHeartbeats 0 in
lemma ZpQ : Zd Zg ZhB := capStepP ZpP (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 55 (unW 0xd28df7c6fb16dfcc5dfc6f649df718dfecfcc5df2d8fecfcc5dfa0f06f716df50bfc6ff2f206fc6f25bff3df55704df506f0c3df2c6f0c3df7e37df22714df18f2db6d8c01ef5cb01ef11fff3df5cb01ef5cb01ef4b 11))) (by decide +kernel)
def ZhC : List Zj := Zo Zf 512 7 (unB 69 0x81e0102810120b40040102848080905b0020080c0a040502c001004060502028161004060e02810140b00000200814080630a0020080c0a04031850010041c0502018c2800802050201816614010010181408061ba0020080c0a04030dd0000040605020186e8020020e028100c374004010701408061ba008008140806058dd 15)
def ZpR : List Nat := [3901,1296,3624,3313,2056,1243,2161,837,2503,16774028,1691,774,1405,3441,1479,3121]
set_option maxHeartbeats 0 in
lemma ZpS : Zd Zg ZhC := capStepP ZpR (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 78 (unW 0xc7f65f1af86f2bf79ff2fa48df08f0c5df65f2afc4ff2fcc8df7709f09fb5f1afa455dfcde8f0ea1af4dedfac3dff2f7af457dfac3dfad1f6d08f09f26d2bfb16df09f2afdb214f3b2b16df0c5df09f70bf09f1af7fcf09f09f4bac01ef754b5b1af938dfcb8df1af796df72796df7c4f2 15))) (by decide +kernel)
def ZhD : List Zj := Zo Zf 512 7 (unB 62 0x20083006050a02d08020303814280b42008bc06040a02d081e0102810280b42078040a040d02d2004010181c120b400100406070482d0802030701c120b48010042e050482d08020c01814120b420080c0e050482d08022f01810120b4d040040a040482d8c040102810120b4d010040a040482d 15)
def ZpT : List Nat := [1951,15682672,3884,776,2503,772,8254348,13046802,3121,838,2056,3441,1154,2161,3088,1296]
set_option maxHeartbeats 0 in
lemma ZpU : Zd Zg ZhD := capStepP ZpT (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 52 (unW 0xd8f2457df72bcf2bf860001ff6d88f2bfc7feb5dfc4fabc01efc7fa75b74eedf2a0001ffaa5be3f457dfbc01efa60001ff69fa67fbc01ef2bf89f0c5df88fc7f4eedfc4f457df170001ff86f170001ff8afc6f65f170001ffdaddf5a0001ffc6f 13))) (by decide +kernel)
def ZhE : List Zj := Zo Zf 512 7 (unB 60 0xd040045e040302dd010045e040302d2078045e040302d0010f40a040302d00c0040a040302d22a8040a040302d21a8040a040302d2258040a040302d21e8040a040302d2078800a040302d00100426040302d20780426040302d80100406070a02d00100406070a02d20080c1c070a02d 15)
def ZpV : List Nat := [3901,1296,2438,3624,15682672,3313,772,15178272,2161,3096,16774028,1934,3121,3441,1691,1503]
set_option maxHeartbeats 0 in
lemma ZpW : Zd Zg ZhE := capStepP ZpV (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 81 (unW 0xc5df77509f72445df2e8f22df8df960001ff445dfcc01ef2fb01eff8f21af20a0001ff22104df160001ff1afc6fdb01ef2cb01ef7db2cc3df8efdf7209f2a90001ff760001ff19f22afbcf21af2eb3df22df8dfa60001ff1afdb01ef2cb01ef2c4ff2feb5dfeb3df2cccdf20bf7a0001ffcb8df09f09f2f79dfaa0bf2850001ffaea0001ff 17))) (by decide +kernel)
def ZhF : List Zj := Zo Zf 512 7 (unB 61 0x80203038580c0b50010181c4e0605a20080c0e270302d100406071c01816800401038700c0b62080085c0a0605ad040042e050302d6820020c0281816b40401060140c0b440f008300a0605a2078040e050302d100406380281816800401038480c0b50020080cbe0605a001004065f0302d 15)
def ZpX : List Nat := [3901,3624,15682657,772,1296,2438,16774028,2161,3096,3121,15178272,3313,1934,839,2113,1951]
set_option maxHeartbeats 0 in
lemma ZpY : Zd Zg ZhF := capStepP ZpX (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 67 (unW 0x2af667df7cb8df2af66fdfdb4d3df26dc5f2a0f22e8ff50001ffdb01ef2209f2c3df0c5df2afd2edf09f449dfc6f0c5dfd28df7c6fd28df7c6f4b3bcd22455df4d3df2a2a0f22e8fc5fdb01efcb01ef2eb5df2f2fcccdf2588f09f09f21a0001ff525 13))) (by decide +kernel)
def ZhG : List Zj := Zo Zf 512 7 (unB 62 0x103c02070302d001a010181c0c0b510400406070302d3410010181c0c0b790100406070302d4404010181c0c0b630100406070302d3404010181c0c0b420780406070302d088e010181c0c0b420088006070302d0802240181c0c0b4d040041c070302d3404010701c0c0b42078041c070302d 15)
def ZpZ : List Nat := [3773,1816,3624,15682672,2310,15178272,2161,774,3569,3096,16774028,3121,1282,841,1296,3088]
set_option maxHeartbeats 0 in
lemma Zqa : Zd Zg ZhG := capStepP ZpZ (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 67 (unW 0x2647df704f2647dfdf8df77fff3df04f4bd90001ffdb01ef65f5cb01ef19f5bdf8df5b5b509dfd1f5b525acc8df2a0bfd1fa667df2aacda77fd50001ff5b5fa18facc8dfa19f84f7a667df19f647dfd2f77f8b0001ff940001ff28b0001ffb50001ff18f5e60001ff2c0001ff 14))) (by decide +kernel)
def ZhH : List Zj := Zo Zf 512 7 (unB 63 0x81e01070140819690080203098103288010040613020650401018b426040ca0004010600c0ab9400080203028ecc6800100406750218d10020080c0e0642a0004030281012a5410040a12020250888010042a030302d000200854060605a001a080081c0c0b4003404010381816880103c02070302d 15)
def Zqb : List Nat := [3121,782,1674,841,2438,3323,1951,3313,1284,3884,772,2161,13048352,1296,3096,1917]
set_option maxHeartbeats 0 in
lemma Zqc : Zd Zg ZhH := capStepP Zqb (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 139 (unW 0xc40001ff645dff2f796dfcd004df0c01efc6fc6ff8f4e3dfb96df1af77f0d1ff8fd2edfd2edf2afcd30ff8fcb8df4eedf2bf796df2bf1bfcccdfcb8dffc01efd2edfcb8df3bf79dfec01eff75dfd06df755df0d2edfeb8dfb56df93edf77fedf7fedf3077f30f755df00b56df9fcdf09fedf9fedf4e3df077f9fedf0ecf645dfd2edfcb8dfa46df645df00d06dffcfe37df4d7df457df87fdc5df9ffdfeb3df8af7afecfbc01efcccdfcb8df75bcf5df8df7ff3dfdc01ef5718df457dfbc01ef5bc01ef3b704df2219f22104df2509df2c90001ffc6f2560001ffecf06f2219f22ff3df2509dfc90001ffc6f2050001ff06f8c01efeb3df2acf2da0001ffc6f 32))) (by decide +kernel)
def ZhI : List Zj := Zo Zf 512 7 (unB 63 0x4010181408bb40008020c01814ec8001004061602ae904260080c0a044ea0004010600c0a7e440081e010181c32800100418030286500020080c2c050ca0854010181c081940008020316810328001004061d02065a4020080c0a040ca600401018140819410f0020302810328213004060502065 15)
def Zqd : List Nat := [3583,16642956,15682645,1887,12186508,2503,772,776,1284,3121,3313,3088,782,2088,1219,1243]
set_option maxHeartbeats 0 in
lemma Zqe : Zd Zg ZhI := capStepP Zqd (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 87 (unW 0x938dffcfe79dffcf7cfcf87ffc01eff8f14fec01ef106df4dedf087f0d2edf2af0787f0c01effc01eff8fcd1ec01ef1d01ef75bdb645df84f87f0c01effc01eff8f71ec01ef1d01ef4dedff8f0087f0d01efcdfcff8f4eedf74eedf0924df87f0d01effcf0fcf4eedfe3f4eedf0e0924dfde8df87f0f8f1f8f1af77ff8f1af77fcb8df2af787f02af0ac0001ff87f006df 19))) (by decide +kernel)
def ZhJ : List Zj := Zo Zf 512 7 (unB 62 0x100406a6020854410010181408214d040040605020858c04010181408214d010040605020850802bc018140821420080c1c05020850802030294c0821420080c0a120208500020c018141443400080c2c050510d080203320ec14434001004180302931000401018580a4c5801004060502131 15)
def Zqf : List Nat := [2283,12186508,8250965,16642956,1887,2503,1284,3313,1503,841,3088,3121,1219,1917,772,846]
set_option maxHeartbeats 0 in
lemma Zqg : Zd Zg ZhJ := capStepP Zqf (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 72 (unW 0xd2edf00d01efc6f0e030f30f9fedf00eb8df4eedf11f0de8df0e3f2af1c0001ff0649dfc85df00755df340001fff2f00c85df9c30fa0fe39dfc85df7d7df30ff8ff8ffc0001ff11d01ef30f177f0fc01ef1f8f000d01ef130f77f4dedf0e0fc01efd2edf3bec01ef4dedf2d01ef087fc6fc6fd2edf1af77f 15))) (by decide +kernel)
def ZeB : List Zj := Zo Zf 512 7 (unB 61 0x4010181c082540080080c0a0412be0100406050209540080203028104a80040101814082544010181c0a0412a20080c0a560209510040605110104a880203028480825400801004060710a8010042e0302885400802030381442a0040101814762140020080c0a3b10a80100406a602085 15)
def ZlC : List Nat := [1243,16642956,11153555,15682645,1917,3313,2413,3884,1887,841,3121,1284,2311,3608,772,3625]
set_option maxHeartbeats 0 in
lemma ZlD : Zd Zg ZeB := capStepP ZlC (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 68 (unW 0xfcf1c01ef2bf7db7c1bf7c87f1bffcf19ff2ffc01ef7c1dbdb7c0e39df31af77ff2fd65df70fcffc01ef7cac3df7c87fac3df2bf11f1bf4d3dfb56df5d5df0db6ddbe3f3d01ef2bf687fd8f30f9c649df30f2af7d7dfe39df2af11feb8df084f030f30f77f6d0001ff 14))) (by decide +kernel)
def ZeC : List Zj := Zo Zf 512 7 (unB 61 0x60020308014080a4401019500a040522008403805020291004063e02810148802035e814080a50020080c26040522008380a12020291004d60509010148802150600c0c0a44010a83006090528010040605022790008020303810ca80100101814086550020080c0a043fa0010040605021fd 15)
def ZlE : List Nat := [1243,16642956,15682645,11153555,1887,3885,2089,3313,3088,776,1917,3121,2243,2478,782,1349]
set_option maxHeartbeats 0 in
lemma ZlF : Zd Zg ZeC := capStepP ZlE (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 65 (unW 0x19f4d5dfd1f77f02af1af649df04e9df0c3df469df002c3df1f3f0077f069f2af8d0001ff30f330001ff796dff2f0a60001ff2c3df516df0eb3dfeb3dfbcfec01ef0c3df2af7004eedfd8f72f0087fcc5df72f00c3df0170e0cc5df44d01ef2afdd0001ff07c87f 13))) (by decide +kernel)
def ZeD : List Zj := Zo Zf 512 7 (unB 64 0x1004061d0202902008400e1c02029020080c0e8702029180400406050202986010040605020293601004060502029a701004060502029021e004060502029021300406050202902009b0060502029020080cee05020290d040041c05020290d010041c050202902078041c05020292e0080c200502029 15)
def ZlG : List Nat := [3583,15682645,16642956,11153555,1887,3625,2242,3313,772,1917,3121,2088,1265,2447,1284,4014]
set_option maxHeartbeats 0 in
lemma ZlH : Zd Zg ZeD := capStepP ZlG (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 59 (unW 0x647dfc6f009f09fc4f1bf0e0de8df87f009f1bf4e9df05d01efd0f05bf777f030f01af30f01af77fcb8df787f009d0001ff87f006df009fc6f0820001ff8aff3fab0001ff820001ff1af8af3c0001ff530001ff19f645df89f11f87f0c01ef8e0001ff77f 13))) (by decide +kernel)
def ZeE : List Zj := Zo Zf 512 7 (unB 62 0x100406641d829000401019d4760a420080c0a121d82900040101815400a420080c0a3b4f829080203028ed7c0a42008541803020290802280600c080a42008bc060e0202908021501840080a76010040607020296004010181c080a421500406070202908020303950080a4001004062d02029 15)
def ZlI : List Nat := [3583,15682645,16642956,11153555,1887,3625,2502,772,1917,3121,841,847,3313,2088,2113,1284]
set_option maxHeartbeats 0 in
lemma ZlJ : Zd Zg ZeE := capStepP ZlI (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 58 (unW 0x1e0d90001ff069f0e60001ff0c6f00177f30f4d5dfa48df755df77fc6f787f2c3df960001ff0093edf30f1bf246df77f01e0001ff420001ff19f0d1f2c3dff2f19f71f0649df0c90001ff560001ffc6fc6f1bf777f11f647df6d01ef0c6fce0001ff087f 13))) (by decide +kernel)
def ZeF : List Zj := Zo Zf 512 7 (unB 60 0x200831120302829200830060e02829d0400406070282920083006070282920080c1c070282901800406160282980100406160282980100406570282920080c2c3e0282980100406072982980100406070d829200830060511029200830060544029801004060709029200830060509029 15)
def ZlK : List Nat := [3323,11153568,16642956,11153555,1887,1361,3624,3121,772,1284,2438,3313,3886,779,3581,841]
set_option maxHeartbeats 0 in
lemma ZlL : Zd Zg ZeF := capStepP ZlK (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 51 (unW 0xcc8df2c5dfaed0001ff006df620001ff19f2c3dfad1fc90001ff019f4dedf1c0001ff1469df530001ff19f084fcccdf4dedfac3dfac3df00dc8df7d01ef0ac3df2d01ef030f2c3df102bf19f2c3df0707d7dfac3df4d3dfa0ffbf08f4d5df7e0001ff 13))) (by decide +kernel)
def ZeG : List Zj := Zo Zf 512 7 (unB 61 0x401018380e0a50020080c20070522008300610038294008020303858148004010181c2c0a50020080c0e2705220080c0e16138294008020303870148004013c00c0a0a4030008300605053e010041803028294008020c01814148004010600c0a0a44010a83006050522008a0180302829 15)
def ZlM : List Nat := [1243,16642956,12186508,15682645,1887,772,2179,1284,841,3121,2097,2542,1168,3088,3624,2439]
set_option maxHeartbeats 0 in
lemma ZlN : Zd Zg ZeG := capStepP ZlM (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 68 (unW 0x7d20001ff19f71c01efcd00a1bfc5f08f7bfa87f8d01efa1bf649df019f7a0001ff3d01ef960001ff4dedf2bf01bf6d087f0d01ef1bf3d01ef72bf4d5dfc5fd2fdaddfac3dffc01ef00ec01ef1d01efac3dffc01ef717d01ef4f8f77f2af030fdaddfac3dffc01ef78f1ec01ef1d01ef75e0001ff1bff8f 15))) (by decide +kernel)
def ZeH : List Zj := Zo Zf 512 7 (unB 62 0x26000c0a04030cd000403098100c3342008300605032fd0004010a830060a4001004500c018290802150600c200a4008820020303829001a080080c0e0a79040080203038294410020080c0e0a63040080203038293410020080c0e0a480103c0203038290004010600c0e0a4801004060e03829 15)
def ZlO : List Nat := [782,8250965,16642956,11153568,3583,3624,772,3121,841,1284,1887,3441,2161,2153,3088,3313]
set_option maxHeartbeats 0 in
lemma ZlP : Zd Zg ZeH := capStepP ZlO (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 96 (unW 0x19fcd01ef01c3dffcf3fcf0669df0924df012bf509f0cd01ef01af3a04dfdb01c01ef75a0001ff650001ffec01ef1d01ef0c9dff8fbcffc01efc6f1ec01ef1d01ef19f005b0667dff3f5b0660001ffbd01ef007c05b19f78f1c01ef4dedf24f5b7c79fad01ef9d01efeb5dfdb667df72feb3df5bf078f649df7afcd5bdb645dffbf87f0c01ef01c01efacd0001ffd0f5d01efa87f0d01efe20001ffeb3dfc90001ff003d0001ff 21))) (by decide +kernel)
def ZeI : List Zj := Zo Zf 512 7 (unB 61 0x4010601c38098002008380e1c04c00100406071f02600b8020c01814130030010600c0a09800224830060504c0010041848028260008020e0384813003001070140809800200838260404c0010300605030cd1004180302818668004030b0140c33700201814080619a21580c0a04030cd 15)
def ZlQ : List Nat := [3121,1887,2438,1361,15710882,837,2218,3624,1233,3723540,3901,776,782,3990112,3441,3088]
set_option maxHeartbeats 0 in
lemma ZlR : Zd Zg ZeI := capStepP ZlQ (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 65 (unW 0xecf5d01ef645df930001ffecfd60001ff2bf490001ff647dfecfbc01ef719f06c01ef5c01ef75c01ef74d5df5c01ef7245df5c01ef3c0001ffe30001ff860001ffdd0001ffa47dfe30001ff560001ff4e3dfed0001ffdd01efe30001ff0e0001ff796dfeb3dfdaddf4b14b153133daddf0e01510df0cd01ef00a4adf4d5dfdaddf0fcf429dfcd01ef0 18))) (by decide +kernel)
def ZeJ : List Zj := Zo Zf 512 7 (unB 53 0x401400300609820a924180304c10045e0c01826080215061201304010a80c1c09b604004060704cc0200203038260878010181c1304260080c0e098d040041c0704c6808020e03826081e010701c1310010181ca8098801004062d04c400802030e826 15)
def ZlS : List Nat := [1296,3583,2502,3771,8254348,847,3625,772,15682672,2089,2057,841,15178274,3569,3759,835]
set_option maxHeartbeats 0 in
lemma ZlT : Zd Zg ZeJ := capStepP ZlS (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 31 (unW 0x76c01efd2f24f7c7f7d0001ff330001ff70c5f008fc5f1bf08f7ac0001ff0730001ffac0001ff730001ffac0001ff730001fffbf0af6d01efcb8df77bfbf0001ff 9))) (by decide +kernel)
def ZeK : List Zj := Zo Zf 512 7 (unB 53 0x4260080c0e14820080cda070a4103c020e038520802150600c35043c0080c0e1a821300406070d4103c020e0386a200401018b43510020080c3a1a820083826040d410042a0c01a2a084c010181d511a010a8300609b000854180304c10042a0c01826 15)
def ZlU : List Nat := [2499,3884,841,3641,778,8254348,772,15682672,3441,3583,2056,2344,15178274,2048,1233,774]
set_option maxHeartbeats 0 in
lemma ZlV : Zd Zg ZeK := capStepP ZlU (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 27 (unW 0xed01ef0b50001ffed01ef4dedf160001ffed01ef2709f7f90001ff0260001ffa40001ff7b0001ff7840001ff5d0001ff460001ffd2f6d450001ff01c01ef79f0001ff 9))) (by decide +kernel)
def ZeL : List Zj := Zo Zf 512 7 (unB 54 0x103c020e1681a043c0080c3a068109802030e81a04010600c3a0680008020e0e81a040f008383a0681004060e0e81a04260081c38068103c02071f01a8c010600c0a06810042a0c018ca1a010a8300629810042a0c018a604010a80c1c148111c020303852 15)
def ZlW : List Nat := [3641,2308,4012,841,782,8254348,2216,15682672,3441,15682657,774,3327,2056,3121,2178,2545]
set_option maxHeartbeats 0 in
lemma ZlX : Zd Zg ZeL := capStepP ZlW (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 34 (unW 0x72202645df3c01ef2cd030001ffcccdf647df2211fdf8df77f9c0001ff77f330001ffec0001ffcd02bf4ecdfcd01ef0e01ef3c01effd01efcc5df3c01efea0001ff0cccdf 9))) (by decide +kernel)
def ZeM : List Zj := Zo Zf 512 7 (unB 54 0x130802030381a04016080c0e06a300418030381a0036008380e0680060020e0381a0455008380e06810d4020e0381a0462008380e068112c020e0381a040f100380e0684004840e0381a0401210380e0681004d40e0381a8c01018380e068109802031681a 15)
def ZlY : List Nat := [3121,3756,2048,847,3441,8254348,837,841,15682672,15682657,3327,3096,1296,2161,774,1691]
set_option maxHeartbeats 0 in
lemma ZlZ : Zd Zg ZeM := capStepP ZlY (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 47 (unW 0x81bf240001ff8d26df1e01ef718df340001ff5f8f252bf2eb0001ff1bf340001ff5f8f2c6f23b2bfeb0001ffac3df0e72cc3dfdb2cc3df719f272af72af7eb8df25b0001ff718df01bf 10))) (by decide +kernel)
def ZeN : List Zj := Zo Zf 512 7 (unB 54 0x230042a0c0181a60010a830060681004fa0c0181a04012483090068682002150701a1a02008541c068103c02150701a 7)
def Zma : List Nat := [3121,841,3756,2182,847,15710882,3325,772,15682672,3441,15158369,2056,2161,1296,1887]
set_option maxHeartbeats 0 in
lemma Zmb : Zd Zg ZeN := capStepP Zma (by decide +kernel) ZM (Zn 59 129 0 (Zb Zk 10 (unW 0x1eecfdb7c01ef2e01efab0001ff77240001ffbb0df 3))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zxa : List Zj := ((((ZhA ++ ZhB) ++ (ZhC ++ (ZhD ++ ZhE))) ++ ((ZhF ++ (ZhG ++ ZhH)) ++ (ZhI ++ (ZhJ ++ ZeB)))) ++ (((ZeC ++ (ZeD ++ ZeE)) ++ (ZeF ++ (ZeG ++ ZeH))) ++ ((ZeI ++ (ZeJ ++ ZeK)) ++ (ZeL ++ (ZeM ++ ZeN)))))
set_option maxRecDepth 16384 in
lemma Zx : Zd Zg Zxa := (Za (Za (Za (Za ZpO ZpQ) (Za ZpS (Za ZpU ZpW))) (Za (Za ZpY (Za Zqa Zqc)) (Za Zqe (Za Zqg ZlD)))) (Za (Za (Za ZlF (Za ZlH ZlJ)) (Za ZlL (Za ZlN ZlP))) (Za (Za ZlR (Za ZlT ZlV)) (Za ZlX (Za ZlZ Zmb)))))
def ZhK : List Zj := Zo Zf 512 8 (unB 69 0x80203028100c69480203028100c0b4130010181408060592920080c0a040302c948004060502018164a480203028100c0b5230020080c08060594500100406040302ca280080203028100caa4004010181408095520020083006050328d0040080203028191880080203028100c81400403028100ca945a00200814080605979 15)
def Zqh : List Nat := [3901,776,2438,4014,3313,2161,772,3441,15682656,782,16774028,3121,3583,3088,1284,13046802]
set_option maxHeartbeats 0 in
lemma Zqi : Zd Zg ZhK := capStepP Zqh (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 239 (unW 0xd6f1d6f1213cf3cf128f28f4bd6ffd137ffdd6f18bf3cf9911ef82f167f2c7f5219911eff2f67f0bfc0f69f282f9911efe4f7fd51fc0f530df2d811efd811ef4be4f14bcd54b5b37ffdd6fc0f5d811ef83f83f519f4df50f59911ef44f50f96fe4f11f5bddd18f12282f3bdb7d30001ffddfb0001ff50f25db4be4f53b44ffd040001ff37ffd83f530df5dd23cfdd5dd23c0001ff4b55d6fedc0fad6fab11efbb11ef335cfdf7401efd6f1d6fedc0fad6fab11ef35cfdf7401efd6f106911ef54f9b11ef4bc0f44ffd7bd4df4b6911ef4b018b11efe89dfc0fbd4df0fc9dffd0107b11ef8bfedd6f76b11efc0f5b11efc0fe811efd6ffd11f5d4dffdd6f5b11ef28fdd28f50adf50adf51fe08df098dfe08dfe08df098df09f4dffd1d8dfe08dffd051f75f96f410df012cf02cf272244ffd930001fffdc0fc0fd811efbd2bdbdc811efbd50f2211f2c0001ff22e4f23b11ef37f37f2 43))) (by decide +kernel)
def ZhL : List Zj := Zo Zf 512 8 (unB 71 0x170080203028100c8340010040605020190680020080c0e04030d1001a020081408061a200080217028100c345e010040605020186890020080c0a04030d10004010181408061a210040607028100c3440010040a12020186880020080c0a04190d1080203028100c321a200080203028101234420080c0a04030246890020080c0a04031a5 15)
def Zqj : List Nat := [3901,16774028,1887,3884,772,3990112,3441,15682672,1154,776,1691,1917,3313,782,3121,2161]
set_option maxHeartbeats 0 in
lemma Zqk : Zd Zg ZhL := capStepP Zqj (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 131 (unW 0x22c0fc0f35fc0fe811ef737f2db11efdd25b235fd8f35f4b55b37f28bfdd8bfdd193f93f21f1f61adf237f11c0f118bfbd11235f135f4b3cf137fbddd18bfdd5df6dff1f1e1f161adf82f177a3fdd11235f14b137f18bfdd2235f94fdd93f22135f2260f93f37f11bd11235f15b0e18bfdd194df0e160f35f15b118bfddf06df194df1e1f1282f17ccf 18))) (by decide +kernel)
def ZhM : List Zj := Zo Zf 512 8 (unB 71 0x103c0203028100c0b42238040605020181684011000c0a040302d08022401814080605a6820020e028100c0b63010041c0502018169a02008380a040302d081e0107014080605a00080205090100c0b48010040605020501680020080c0a040a02d08020307014081405a4008020302810120b4001004060502024168401018380a040482d 15)
def Zql : List Nat := [3901,1296,15682672,1674,772,2438,16642956,3313,2161,3088,3121,1284,2056,3441,774,13046802]
set_option maxHeartbeats 0 in
lemma Zqm : Zd Zg ZhM := capStepP Zql (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 136 (unW 0x4addf5591fa96f426df7add18f91fa96fe90001ffa9bfae3f760001ff91f82faa90001ffa9af760001ff78ffdb5fc5fcb0001ff84f214f3bc50001ff2b5fc5fcb0001ff750001ff18f55b5f96fc5f490001ffdd2cd2210fc5f10f22a0001ff1e244ffdd60001ff37ffdd811ef22c811ef2282f3b71f20bf84f91f91f2a3acdea0001ffaaaffdaafd0bf2350001ff3ad1f6debfe3f9af6de3f82ff2f67fae3fa96f75b791f91fc5fa1aa0f1b0001ffaafdafd5b79f360001ff1b5fad1fd1f4b0001ff 25))) (by decide +kernel)
def ZhN : List Zj := Zo Zf 512 8 (unB 71 0x80203038140c0b48010045e0302018168002008bc06040302d001a0800814080605a008c0401028100c0b4006808020502018169002078040a040302d00040f00814080605a00340203028100c0b5104004060502018169a080080c0a040302de4040101814080605a88080203028100c0b6301004060502018169a020080c0a040302d 15)
def Zqn : List Nat := [3901,3754,1296,15682672,2438,3313,2161,16774028,772,3096,841,3121,1284,13046802,1691,3441]
set_option maxHeartbeats 0 in
lemma Zqo : Zd Zg ZhN := capStepP Zqn (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 195 (unW 0x3f257b2f71238fb2f5b2f38f55c90001ff5244f760001ff37f4ba523cfdd0e514fd50001ff82f4b0001ff14f7bf03fb2f75c50001ff5b2f4bcb0001ff54be4f54b44f540001ff37f1e52250f35f0e2cb0001ff2237f25d9df2190001ff2c0f27bf9911ef1e21ee4f237f25d9df04fe4fcd2a30001ff9911ef28911ef250f2e2db0001ff2237f25d9df86fc0f2c50001ff9911ef28911ef22850001ff282f96f1b0001ffb5fbd275f7750001ff210f3b18f96f18f96fe8fccf18f44f37f08f4ba90001ffd811efbda6f11f5620001ffc811ef03f50fb2f5b2f4b41adf99f4b6c0001ff54b44f5b5b5d9dfd40001ff5b5251a9bf2e89dfe60001ff78f03fa82fe60001ff2c0001ff0bff30001ff2426df7a9af2ae4f7a82fe4fcb0001ffa540001ff1fb0001ffa2a0001ff 38))) (by decide +kernel)
def ZhO : List Zj := Zo Zf 512 8 (unB 69 0x80203028100cc440040101814080661a0020080c0a040321100100406050202508802004010181c0c0b4000020080c0e0605b0020080c1c070302d001004060e0381816802004010b8140c0b6004010b80c0a0605a0020085c06050302d801004180302818168008020c018140c0b6004010b8380a0605b0020080c0e050302d 15)
def Zqp : List Nat := [3901,4014,776,2438,15682672,2161,3313,772,16774028,3121,3441,782,3088,15178272,1284,839]
set_option maxHeartbeats 0 in
lemma Zqq : Zd Zg ZhO := capStepP Zqp (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 230 (unW 0xbdbdd6fa6fbd63adf4bd6ffd137ffdd6f18bf3cf9f4df39f4df0ec0fe811ef9f4dffdfb11efc0ffd9f4dffc3bd4dfd6f3d6f323ad6feb11ef337f7401efd6f35e8df28fd6f3d6f3edc4f3ad6feb11ef37401efd6f35e8df28f71fb5fa0f2c7f571f2e3f86f38f7bcf24b6d24faaaffdf90001ff37f771f2d20001ff71f89f50fcd71fd2f524ff3f538f738f738f0a0001ff544f4bfda4b1a0001ffa4ba4baa6da0f586ffbf557230001ff5a5bf81f1b0001ff160001ff50f7584f81f81f5589f558b0001ff538f544ffd060001ff4ba0e5426df1a0001ff3b3b426df35fe4f3be4faaffd0a0001ff1040001ff23b582f73f1f141adf199f426df1426df44ffd1f1fe4f153b11ef582f3b560001ff3b2b0001ffa60001fff1f4b50f75460001ff3b1ab0001ff4b53b44ffdb5ff1f37f513b581f14fe4f2582f38f535f2ab0001ff 41))) (by decide +kernel)
def ZhP : List Zj := Zo Zf 512 8 (unB 70 0x4010181424040518d0008020302810866340020080c0a0405319680802030281014ab4008010040607030b10008020c018140c2c40020080c2c05030b1c0080203028100c2c40020080c2604030b10044040302810122c40020780c0a04048b140080203028100c8540020080c0a040321500080203028100cc540020080c0a0403295 15)
def Zqr : List Nat := [1887,3121,1361,16774028,11153554,1917,1951,12219276,3313,2178,1816,782,2161,1243,3884,2153]
set_option maxHeartbeats 0 in
lemma Zqs : Zd Zg ZhP := capStepP Zqr (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 269 (unW 0x5e6df726dfcd6df051f1e078edf1040f191fb27df690fdf68c5cddf116d01250001ff61748df3c11ef30fd0250001ff1340f91f90fa8c13f10b0011ed0001ffa105e8dff1f30fcd6df060f51fe1f090f90f55bc2fa6f2cf03a11ef91f0aaf07008c0dd8c03fb2f54fc2f12c11ef90f40f40f0de1f91f4b43adf44f137f111c11efe911ef1dde911ef03f83fc2fa6f2cfb2f98f029adfe1f91f044f083f08c0dddd8c0c2f40ff1ffd1dd1c2fa6f2cf40f0c11ef91f063adf00bd08c0dddd8c19bfe1f91f40f9bfe1f009bf009bf8c096f8c14bddfc2f40fe1f163fc2fe1f0e1fc2f4bddf00c2f6d108c075f8ce1f90fc2f40f21adf82f70ddc2fa6f2cf40fe1f91f0e03cfe1f8c90f40fdddd8c51f54f2cf40f83fe1f91f5b5b51f151f8c91fdddd8c2cf0a6f1c2fa6f2cfc2fa6f2cf40f0c11ef91f91f2cf0a6f2cf9b11ef0a6f02cffe0001ff0e0a6f51f2cf0a6f8c0dddd8c 43))) (by decide +kernel)
def ZhQ : List Zj := Zo Zf 512 8 (unB 69 0x802030801408764004350080c0a0463a0020080c2005021f900103c020303810328034040101814081960040f0080c0a040ca002150040605020650010040610028103280081e030f81408194004010181436040ca0000100406130206500100406050981032800802030284808194004010184c08060ca0020080c26040d065 15)
def Zqt : List Nat := [1887,16642956,12186508,15682645,3453,2178,1917,3624,1168,3121,776,2218,1243,1155,3313,782]
set_option maxHeartbeats 0 in
lemma Zqu : Zd Zg ZhQ := capStepP Zqt (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 316 (unW 0x3f50f9c11ef54f90f100d90f0101b2f90fcd1a0ae6f45f8c1d6df90f0fc1100bc11efbc11ef40f093f93f00e93f78edf0078edf08c8c08c8c005d4df03f50f9c11ef54f90f100d90f0101b2f90fa0f1a0a145f8c13f90f015bdbc2fac11ef0b2f084f5b00f3f2e08c8c08c8c001051f50f9c11ef54f060f83f107c7c041351f45f8c13f175b0dbc2f69f82f024f30f8c0911ef11054f0190f0d01b2f84f0d1f10145f8c13f90f03f50f9c11ef54f90f100d90f0101b2f90f71a0a145f8c13f90f0114bddfc2fe1f163fc2f8bfe1f0e1fc2f4bddf045f8c11ef7c11efc2f756df003f83f6c11ef0011b2f0f3f10e045f8c13f00100e107110160fb5f0e010f3fd2f001045f8c13f003060f0e010e060f715e045f8c13f2e04a6df5c11ef4c11efaf0001ff100bd0e045f8c13f93f00ed031e0100cf0e0f46df8c08cdddd00302b0e01030f0e08c8c08cdddd 42))) (by decide +kernel)
def ZhR : List Zj := Zo Zf 512 8 (unB 67 0x802030281012254010040605020284a80801004060502085000020080c0a0410a0080203028ec144340100406750202886801018400a040510d002030286c080a21b00406050901014434010040605020299080d0100406050213100401018400a0426200802030286c084c4010040605090109880d010040605021d9 15)
def Zqv : List Nat := [1887,8250965,12186508,16642956,2089,1243,1917,3313,1284,777,2178,782,3121,1219,3608,3453]
set_option maxHeartbeats 0 in
lemma Zqw : Zd Zg ZhR := capStepP Zqv (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 330 (unW 0x51f54f40fed7c7c311330f37c38c8cdddd151f54f40fed7c7c3130f13f13330f37c3010b10060f3030f0dbcd90f90fe3f11f40f40f069f40f40f23fed82f46f3a11ef66ddbcd668cd1f04f30f0a0f30f30f040f030f0ed00f2f60060606006630f8c084f30fd1f030f67f600140f1ed6a30001ff01cc11ef1fd30f1011d8f0110140f0ed1e013f1fd0e0114c0001ff01090f0ed90f1190f71aa113f90f10fda03f50f54f9c11ef0100d0d11b2fed010c50001ff10013f1fd0098f6c11ef1e01ed1fd0060001ff19c0001ffc2f07c11ef40f75f96f08c18c13f0e08c08c08c31013f0b13f0b0b3e01051f50f9c11ef54f03b40f1f1ff1f07c63adf7c0f2f138c03f50f9c11ef54f90f1040f40f0d90f0101b2f90f71a0aaaf8c90f0198f2a11ef6c11ef001107100aaf8c0040f04c11ef2c0df12e08c93f001051f50f9c11ef54f060f40fed1f1ff1f07c63adf7c0fc1fc8c1d6df 43))) (by decide +kernel)
def ZhS : List Zj := Zo Zf 512 8 (unB 70 0x20080c2c0503029c0080203028100c0a4401018c40a040302900080203098100c0a400200830060504829000802030b014120a70020080c0a04048291004063102810120a40020080c2604048290000040101814086540020080c0a040499500080203028101465400d010040605020950000040101814082540020080c0a0403095 15)
def Zqx : List Nat := [1887,15682645,3583,16642956,10983968,2088,3608,1168,776,1154,2503,1917,1243,3313,847,1479]
set_option maxHeartbeats 0 in
lemma Zqy : Zd Zg ZhS := capStepP Zqx (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 281 (unW 0xe1f040e01041e08c0d11ef8cdddd00b051f93f30f8bf194df90f0b08c8c10f030e0100cf0e0f46df8c0d11ef8cdddd003fb2fe1f54f90f90fb2fe1f440001ff08f33130f3190f390f30f33e911efe911ef4e911ef90fe911efdde1f04b0001ff3001030f1e08c8c08cdddd30f051f93f30f8c8bf190f100e8c10f03010d0f0e08c8c08cdddd100103f110010e060f6d40e010c4f004118c01f6f493f0fd44f6f09affc11ef003f0b6f06301ef04012e08c8c08c93fdddd19afec11ef003fec11efb6f06301ef001013f030f1e00b0013f0b13f1493f093f0e01151f50f9c11ef54f1e3f17c5b5b8cf6ffdf6f151f1154f0e111f1171d2fdbf2f117c17c11fad0df7c3118c30f1f6f33fd30f3f6f7c51f54f7c7c31131330f37c38c8cdddd11 36))) (by decide +kernel)
def ZhT : List Zj := Zo Zf 512 8 (unB 71 0xc002030286c080a480100406050d810148000010040613020293404010181444040521004061002888080a420085c0605470101484012680c0a8d020290004010181c24040526808020302848080a480100406050901014e0020080c0a120202908021701814240405210049a0302848080a420080c20050901014800200830060503029 15)
def Zqz : List Nat := [1887,16642956,12186508,8250965,1243,1154,2503,1168,1917,3121,3625,2089,3088,776,2161,2478]
set_option maxHeartbeats 0 in
lemma ZqA : Zd Zg ZhT := capStepP Zqz (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 164 (unW 0xb2f83f90f6c11ef0335fabf011f3007a11ef00e1f90f2a11ef21adf82fe3fca0001ff48f30f100e1040fd0f110ac160f48f7af00abf0106a0001ffd0f0018c13f003060f0050f60f4a4df1051f90fdf48f960001ff50f4a4df084fac460001ff00afe1fe4f3cf0acac0911effdfd40f089fd0f007b0001ffabf0094f3d11ef08c13f93f00abf50f83f48f5bfe1f5bf40f6d60f6bf82f65fcc0001ff48f160001ffd2f93f30f3382fe1f426df3cf93f0911effd50f0160001ff017a0001ff48fabfabfe1f54f90f40f6e0df4112d11ef34313434e911ef1d11efe911efe911efdd1 29))) (by decide +kernel)
def ZeO : List Zj := Zo Zf 512 8 (unB 69 0x81e030f814080a7404010181c0a04052401018400e0502029001004061602810148008020313814080a4004010195c0a040520020080c380502029d01004067902810148008020348014080a40040101ab40a040520020080d1e050202900100406ac0281014e808020302958080a60040101814a6040520020080c0e1b02029 15)
def Zmc : List Nat := [1887,8250965,16642956,12186508,2088,2179,3625,3583,1917,3121,1168,3608,1284,1296,1348,3313]
set_option maxHeartbeats 0 in
lemma Zmd : Zd Zg ZeO := capStepP Zmc (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 244 (unW 0x14bddfc2f40fed1ed63fc2fed0c2f4bddf08c11ef7c11efc2f0050f0450001ff0d0f0fb0001ff94fe60001ff50fb2f90f450001ff0121adf90fc0f0d0f90fda0001ff94f90f1e01650001ff98f2a11ef23f91f1e05bf0e010da0001ff1e08c13f1e0b2f90f90fb2f001198f2a11ef6c11ef91f1e082f46f3a11efabfd0f11e08c13f00c0f560001ff11e040f2e08a0001ffabf003d11ef8c13f00abf69f0710040f04d11ef1e0abf5a11ef0e08c13f0e050f0c10df30f90f0e00b1340f91f00abf0e08c8c08c0dd06f90f001140f40f6c11ef91f40f40f00abf1e08c13f8c00fd06fc0f30f100b0040f0e0abf0e08c8c08cdd0dd06f30f0e90001ff10040f04d11ef00abf63adf0e08c13f0e050f740001ff90f2a11ef23f23f82ff2fcc0001ff830001ff90f2a11ef91f005bd0f7af94f0621dfd0f0e08c13f0094f 40))) (by decide +kernel)
def ZeP : List Zj := Zo Zf 512 8 (unB 70 0x200a44060502029000802ae01814080a400200b240605020290008020318814080a40020080c8805020294008020307014080a40020080c1c05020290008020335814080a40300080c200502029f008020308014080a50020080c2005020291004500308014080a44010600c2005020290008020337014080a40110100c3e0502029 15)
def Zme : List Nat := [1887,8250965,16642956,12186508,3313,1917,772,2242,1284,3121,1243,841,847,3441,1155,2218]
set_option maxHeartbeats 0 in
lemma Zmf : Zd Zg ZeP := capStepP Zme (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 258 (unW 0x110b78edf0303a0a8c8c418c5cfdf5cfdf03f1078edf78edf54f78edf78edf010d01b2fa0a145f8c13f018cfd5cfdf51f10011050f9c11ef54f183f060f41f7c10bd7c51f45f113f06f0001ff135cddf13fd5cfdf9c11ef1011060f060f4a11ef105b45f8c13f30f047d11ef0d0f10e04c11ef5e045f8c13f0e093f560df4a11ef350001ff0082f6d11ef69f1e0001ff6e0001ff45f7360df03f50f754f24f00a1100d460001ff0660001ff060ff1ff1fb2fae4f5d11ef4a11efa0f7bfa078f0b0001ffaa45f8c13fa0af1f9c11ef30110640001ff034a11efa0a45f8c13f30103f54f00d33b2f73aa1d99df7a11ef40a1bdfdf6df0f1f7fd45f61adf082fc5f67f30f45f0d50f0d1e8f45fb2f50fd1fd50001ffb2f1821df45f10110e04d11ef00bd0e045f8c13f0e093f10e9bf96f096f045f1ec11ef9bf00 40))) (by decide +kernel)
def ZeQ : List Zj := Zo Zf 512 8 (unB 71 0x60040101814080a790400802030281014a208010040605020298c10020080c0a040526820040101814080a4065008020302810149002078040605020290004350080c0a040520008540101814080a40011ec020302810148002009640605020290004013d00c0a040520008025801814080a400100418030281014800200938060502029 15)
def Zmg : List Nat := [3583,15682645,16642956,11153555,1887,3885,3313,2113,772,3121,841,1917,847,1243,2179,2413]
set_option maxHeartbeats 0 in
lemma Zmh : Zd Zg ZeQ := capStepP Zmg (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 245 (unW 0x1051f1079f060fbd11efd0f5c11ef6df1ff1f0d2f050001ff0fdfd30f51f8c93fad11ef82fdc0001ff430001ff30f0e09af082f7430fdb9dfe1fe1f4a11ef82fec0001ff490001ffc50001ff10e1f340001ff61adf46f46f2d0001ff86f170001ff1083f51f1051f54f060f51f83f307c51f7c0660001ff3351f38c111f5b004fc2fc30001ff82f07b0001ff30f8c0911ef11007d11ef0e078edf0f1ff1f090fdf008c8c08c011054f010d01c5f0e50001ff1018c0e054f116c11ef5e08c10109c11ef060f9d11ef105b8c0303f0054f116c11ef1e0c90001ff11e08c001100ac008bf02b104a6df5c11ef4c11ef0090fdf08c0e05e8df03f011e1f0e1f54f0a0d0760001ff060f89f11a1a490001ff65f0ea8c0a3a03f1054f010d010182f8d11ef3a11efe11df1a0f1faf1f18c01 38))) (by decide +kernel)
def ZeR : List Zj := Zo Zf 512 8 (unB 69 0x8022801840080a4022020080c0e0405200d0100406070202900103c02030381014800802030801c080a4004010181c4e040520020080c0e1c0202900000802033a810148044100101814080a401a080080c0a04052023010040605020290490080203028101480fc040101814080a743c020080c0a0405202e01004060502029 15)
def Zmi : List Nat := [1887,15682645,16642956,3453,12186508,1917,777,1284,2439,3121,772,847,3313,2218,3625,3608]
set_option maxHeartbeats 0 in
lemma Zmj : Zd Zg ZeR := capStepP Zmi (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 311 (unW 0x3fb2fed50ffd11ef54fc0fc0f10b2fe40001ffc0f0b0001ff1250001ff0145f8c13fc0f0105b5b03f0e0bd00cddc0001ff00460001ff5b0db9df8c05b051f50fed11ef1911ef0d40001ffbd7c07c0a0ffc0001ff7c7c0f50001ff5b7c45f8c13f5bcdc0fc2f0e0050001ff5b001b0001ff1e0c0f08c8c08c8c0003f50fed11ef1911efc0f5b0b2fd2f024f0250001fff2fb2fc0faa0fda0001ffa0a45f8c13fc0f0ab2fb2f3a11efbd005b650001ff3a11ef6d3a11ef0db8a0001ff0e045f8c13f00bd65f0bd04a6dfdd11ef5a11ef04f850001ff007f0001ff5a11efbd0bd1e045f8c13fbd093f1e0113e0ed00c0f9e045f013f00ca0df00fd009cfdf1e08b8df005b03f035fe89df03a11ef011d0001ff0078f5b0d50001ffdb9dfba11ef0e07c05b51f50f040001ff54f35f82fcd11ef6a11ef7c1e8fbb0001ff7c86f5b7ce60001ff45faa11ef9a11ef310c0f060f7c011f1345f8c13f10b51fc0fc0f54f093f93f60f1f1ff1f07c7cd1f13db9df8c30e00e14e041045f8c13f0d0fed7d11efa1bdff1ff1fa60001fffd45f0eded001a0ffe0dfed5e0fdfd0045f8c13f 52))) (by decide +kernel)
def ZeS : List Zj := Zo Zf 512 8 (unB 69 0x68080203028100c3340040308014080619a401018400a04030cd00100c0a1b020186680080605090100c334004010600c0a0666200d0100406050232d00002004010181c14802004010b80c0a0a400002008300605052002008300610028290040080203038141480000401018580a0a4000020080c0a3b05200001004500302029 15)
def Zmk : List Nat := [782,16642956,3313,12219276,1361,12186508,3121,2438,776,1243,1284,3088,1917,837,1219,3441]
set_option maxHeartbeats 0 in
lemma Zml : Zd Zg ZeS := capStepP Zmk (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 366 (unW 0x3051fa6ff1f051f34f9df054f5030311f3a0a44f11410df3305a36d013f2f0073410df83f98f06c11efbd3335f0730044f010410df30e0b2fa6f0e0bd54a6df04d11efa0f363adfbd1e04f9df55f9dfbd093f410df50e0a6fbd2e0f1f54ff1f4bf1f44f43ad4df1e4aafcd0001ffe911ef4e911efdddd331051f54f78edf0c10df83fbd1f1ff1f07cbd7ca20001ff1351fdb9df8c378edf1dd1f0cd7011f6dd2fa0f11fe3f04f006ddb03a11efdb096f00bddc0001ff07a8df830001ff1d60668c13f006003cf16dac0001ff182f8d11ef0e11ef0e4f6d11ef5d11ef13cf35fed0ba8df630001ff28f6e911ef1a11ef011a0f11754f2e165f86f11eda50001ffe8f88fdb16c0001ff3310001ff1e911ef1a11ef4330f13330f54f11ed6de8f111f11e911ef1a11ef3128f0d1fa0fd0fcd082f46f3a11ef96f096f0bd094f73d11ef035fcd35f0ed0ed0ab0001ffba8dff30001ff28f08c13f0e01083f0e10db1101d60001ff2a11ef010ed0060f0e0001ff060f0c30001ff18c13f003030f00100e100e89df10ed00db66101e3f11f0ad0001ff064cc11ef00b50001ff60fd002d0df62e0ed011ce08c13f4e0 54))) (by decide +kernel)
def ZeT : List Zj := Zo Zf 512 8 (unB 70 0x8010040613020260008020e0284808098002009ac0a1202026000802150600c0c09800200830060503101000802030b0140c4070020080c0a040310110ac0203028100c4040020080c26040310188080203028100caf40020080c0a04032bd00440403028100c33400d0100c0a04030cd03340403028100c3340020780c0a04030cd 15)
def Zmm : List Nat := [847,3121,1361,3754,12219276,16642956,3313,3088,776,2503,15682672,2218,1917,2161,3633,1168]
set_option maxHeartbeats 0 in
lemma Zmn : Zd Zg ZeT := capStepP Zmm (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 215 (unW 0xdda20001ff079f40f40f82f96fa41df0660df5e11ef820001ff767df6d10f0e1f141dfe4f12f240001ff5e11ef75e6df63f006f07f4e11ef6e0dfbaff06df94f194dfcc0001ff1dc0fed54f390f40fe1f4b134194df10e47731c11ef45d4df1ed83fa6f90f0e1f0e013e11ef40070e0dd5d4df0ed51f040f051f47a6f0410dfdbed3a6f40f10f0bd0e013e11ef50d8f0e05d4dfdd09af009f4dffc11ef9f4dfa6f40fb6f090f0e0137f2e0dd0350040f0e090f3e0137f00a6f054f0540f83f307cbd7c303051f151f15f9df710df7c3eded083fa6f13583f0040f40f1e090f4e0810df37f002e11efa6f033a6f340f0831df300a6f2e0a6f3e011e11efa6f00a6f96f0 33))) (by decide +kernel)
def ZeU : List Zj := Zo Zf 512 8 (unB 64 0xa701004060502026021e004060502026021300406050202602009b00605020260d01004880502026020080cee05020260d040041c050202623010041c05020260d010041c050202602078041c05020262e0080c200502026180080c200502026020080ca805020260200840380502026020080c7c0502026 15)
def Zmo : List Nat := [3313,3901,3885,2048,15178272,1296,1155,3583,772,3441,15682672,1887,3121,2057,8254348,1917]
set_option maxHeartbeats 0 in
lemma Zmp : Zd Zg ZeU := capStepP Zmo (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 66 (unW 0x70a1bdff1f012f620001ff35fe1fbd0001ff0620001ff0e1f91f0f41df0140df4f0df091fc0f7d11eff1f0750df3f0df0a60df420001ffe41df74a11efbaf860df420001ffd41df760df130001ffc2f89f91fdd0001ffa20001ff7d0001ffa20001ff4a6df7d0001ff7bd082ff1ff1f761adf04badf43adf520001ff00e4f1641df 17))) (by decide +kernel)
def ZeV : List Zj := Zo Zf 512 8 (unB 64 0x2008a018030202602008bc060e0202602008540610020263601004060702026180100406070202602150040607020260d01004200702026020080c0e54020260001004062d020260001004061d0202602008400e1c02026020080c0e8702026180400406050202686010040605020263601004060502026 15)
def Zmq : List Nat := [1296,3901,3624,1887,8254348,2439,2089,3583,1155,15710882,813,772,15682672,1691,3441,3088]
set_option maxHeartbeats 0 in
lemma Zmr : Zd Zg ZeV := capStepP Zmq (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 91 (unW 0xd20001ffe1f0851dff6fb60df130001ff50f0d1fe4f2d0001fff1ff6fb20001ff91f50f6d0001ff030001ff061adf01d0001ff0030001ffc0fc0f94f1d0001ff030001ff1d0001ffed11ef61adf430001ff75fdc0001ff0f6f430001ff0c0f91f91fdc0001ff94f0d6ff6ff6f94f430001ff075fc0f075f91f91fdc0001ff75f94f0e0d6ff6ff6f94f430001ff4badf61adfc2f0dc0001ff76301efd0fa30001ff05bf82f8d0001ff7e1f008f0df061adff1f48f0 23))) (by decide +kernel)
def ZeW : List Zj := Zo Zf 512 8 (unB 60 0x200830060e02826d0400406070282620083006070282620080c1c070282601800406160282680100406160282680100406570282620080c2c3e0282680100406072982680100406070d826200830060511026200830060544026801004060709026200830060509026200854180302026 15)
def Zms : List Nat := [2242,3901,3625,2282,15710882,1296,847,772,3121,3887,16774028,15682672,1233,2439,1284,3581]
set_option maxHeartbeats 0 in
lemma Zmt : Zd Zg ZeW := capStepP Zms (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 74 (unW 0xd60df740001ff50fe4fad1fcb0001ff7050f82f83fbd94f811dfb2f143adf94fc60df650001ff50f0ba0001ff94f7003f83fb2fdd6df91f91f0dd6df782f0e07e4f182fbd0ddd40001ff50fe4f04b0001ff0794f94f7b40001ff4a4df6b0001ff28f794fd40001ff7bf94f4c0001ff940001ff4a6dfeb0001ff601df91fb2fb2ffd 17))) (by decide +kernel)
def ZeX : List Zj := Zo Zf 512 8 (unB 61 0x4010181c2c0980080080c0e2704c801004060713826100406070b09c132004010181c38098002009e0060504c00680418030282600c0020c01814137804010600c0a09900200830060504c00100418030282610042a0c01814130802280600c0a09840106224060504c8010042e0e02826 15)
def Zmu : List Nat := [2478,3771,2439,3755,847,1361,15710882,1284,772,841,3088,3313,3121,16642956,15682672,1243]
set_option maxHeartbeats 0 in
lemma Zmv : Zd Zg ZeX := capStepP Zmu (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 94 (unW 0x60001ff083f096fbd01d1a0001ff0fd1d3a11ef3a11ef82f96fbd05b1d00782ffd798f0c50001ff7bd96f4a6df69f0b0001ff840001ff010e0fd12f54f54ff1f4addf50f9b0001ff50f1176edf12f840001ff319b0001ffba01ef7edf1fdf6dffd12f782f40f03640001ff3140fbb0001ff3fd12fa50001ff76a0001ff94f729dfc11dfed12f340df440001ff296dfa751df3b0001ff6d11efbafe4f 20))) (by decide +kernel)
def ZeY : List Zj := Zo Zf 512 8 (unB 62 0x2008541803080260022080080c0e098006820020303826e410020080c0e0991040080203038268c10020080c0e098d0400802030382620040f0080c0e098001004180303826200401018380e098001004060e03826200401018400e098200830061003826003c020080c2c09880100406070b026 15)
def Zmw : List Nat := [1296,3773,3624,847,772,2502,8254348,15682672,3327,1155,3121,3441,841,1887,15710882,3088]
set_option maxHeartbeats 0 in
lemma Zmx : Zd Zg ZeY := capStepP Zmw (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 108 (unW 0x750f70e05b009afbd0460001ff7c07c05be1f50fcd5bbda90001ff83fbd0e7cbd7e86df079affd7e1fbaf0160001ff00a0001ff61adf0fde50001ffcd5bcdc2fd90001ff450001ffa0e1f5ba86fd0f841dfafd170dfd50001ffe86dfbafe41df00a7f60dfd50001ffa50f75b11f00a69f67fd90001ffafda761adf0050001ff50f1b0001ff2a11ef2a11efdf6dfc0f98f0f1f98fdd6dffddf6dffd721dfe1f0e0 21))) (by decide +kernel)
def ZeZ : List Zj := Zo Zf 512 8 (unB 63 0x8780101814081a810980203028103502078041c050206aa4020080c26040d42004010184c081a81004062d09810350001004180302a2a04260080c0a04544000401018580ace80008020c01814f9000100418030293e00020080c2c0527c60040101814084f8000802150600c130001004500c01826 15)
def Zmy : List Nat := [1243,3121,3313,3624,2113,1881,8254348,782,2478,1951,2503,1284,15682672,15710882,3441,777]
set_option maxHeartbeats 0 in
lemma Zmz : Zd Zg ZeZ := capStepP Zmy (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 128 (unW 0x4b0df90f261df03b0df050f90f0161df0040001ff2b0df50f76edfc2ff2f767df90f061df7ed51fac51fed98facf1ffd0b0df0d1fbded82ff51df0fbf51fededbd51fa18df767dfedbd94fdb0df303f190fc51df311eb0df050f90f0b51df6d003f83fed90f093f0f46df0e3f303f190f14f1d6df17303f190f3bf46df17003f83fed90f093f0f46df0c00001ff93f98ff1ffd1d0001fff00001ff03fe3f01d71f790f90f65f4a0001ff1dd50001ff303fed851df190f3 23))) (by decide +kernel)
def Zfa : List Zj := Zo Zf 512 8 (unB 63 0x856010181408148109802030281029020080cda05020520401018c40a040a4081e0107014081480008020309810290001004180302b3e10020780406070d40004010600c0a1a8000802030b01435021500406070206a00020080c5a040d400040101874081aa900802030281035180100406050206a 15)
def ZmA : List Nat := [3901,3754,1296,2438,782,8254348,3583,3313,772,2088,15682672,1691,841,1284,15710882,3608]
set_option maxHeartbeats 0 in
lemma ZmB : Zd Zg Zfa := capStepP ZmA (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 144 (unW 0xea11ef0ea11ef040f82f0661df0350dfea11ef8bfe4f3cf561dff6f260001ffea11ef8bf3cff6f370dfea11ef50fc2f2f1f96f461dff6fea11efea11efedc0fed40f40f51f10fdf9df0aaff46df0f6f40ffbf303fb2f140fb2f3bc0faaff46df1f6ff6fdd6dfcb0df75bdbc2fe51dff6fbb0df303fb2f140fb2f361dfc0f311f6ff6f73e0f6ff6f9b0df40f261df8b0df0edc0fed40f96ff51df1d96f09f4df00f6ff6f7d4df7b0df075fc0f040f40f51f96fe51df1d96f0e09f4df00f6ff6f7d4df7ed51fc0fc0f40f198f98f216dff1faf0001ffc0fc0f40f98ff1f 28))) (by decide +kernel)
def Zfb : List Zj := Zo Zf 512 8 (unB 61 0x1a080080c0e1480390100406070a480103c020303852400802030701c29000401018380e1490020080c20070a400100406070b052002002030389c294410010b80c0a1480020083006050a4200830060e028521004060e0381429000401018580a1484011780c1c040a4223804060502052 15)
def ZmC : List Nat := [3754,3901,2178,841,8254348,846,772,3323,3313,15682672,2161,3121,15682657,3089,1296,2503]
set_option maxHeartbeats 0 in
lemma ZmD : Zd Zg Zfb := capStepP ZmC (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 120 (unW 0x202ed83fe1f50f20bfbd283fbd27cbded6d83f0bdfd0db2461dfc2f207e86dfbaf2007770dfed50f20bff2f00a6d2861df2fd0ea61adf0dddded83f0bd002fd0e0e1f82fbd00bf082fe89df07f07fed340fe1f3bfd340f7e11ef670df50fe4fa861df14f750f0016df294fdddded83f0e1f0fd00470df6e11ef50f07e4f14f5e11ef0a98df761df0 18))) (by decide +kernel)
def Zfc : List Zj := Zo Zf 512 8 (unB 58 0x108006130201a81e200184c08068010041c130201a81e010704c0806a0780438130201a022080080c0e328010041803028ca00401018580a328068200203038a601a010600c0a298010041803028a600401018580a2980100406b0020a6004010184c0829808820020303852 15)
def ZmE : List Nat := [3313,3583,3121,3624,2178,1361,15682672,782,1951,2218,841,3088,16774028,2161,15682657,1934]
set_option maxHeartbeats 0 in
lemma ZmF : Zd Zg Zfc := capStepP ZmE (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 161 (unW 0xdddd051fc0f40f40f51f40f51fbd09f4df091fdd51fc2f98f00b70df5dddd2c0f40f40f25f1f23bbdbaf2244ff31dfc84dff1fa70df5e11efc2fdf6df2ccffbf5e11ef51fbdbd00290f90f09afbd1d0007f07f190f90f40f40f0d731dddd83f90f90f98f029adf1e0202ed1de1f50f25b283fbd7d4df27c4cf4cfedf1f50f0d7107f07f190f90f40f40f0d961df31dddd83f90f90f98f029adf0e0dddd51f140f40f51fbd29f4df1dddd51f140f40f51fbd09f4df0e0290f90f09afbdaaf00 24))) (by decide +kernel)
def Zfd : List Zj := Zo Zf 512 8 (unB 63 0x8562001814080681005a003028100d0200ac406050201a5c012700c0a0403400300107014080681154020e028100d021a8041c050201a044b008380a04034081e20070140806a30040610028100d021580438050201a040f008f80a040340926010184c0806810980203098100d521500406130201a 15)
def ZmG : List Nat := [3901,2048,4014,3313,15682672,3323,772,3624,3121,3441,847,15178272,15682657,3453,1219,1917]
set_option maxHeartbeats 0 in
lemma ZmH : Zd Zg Zfd := capStepP ZmG (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 94 (unW 0x3af8b8df91fe1f8e11ef3af091f82f28f91fc30001ff3afdf9df091fe89df28f91f3af3af82f3b180df503f2c0f51f93f2535ff1f23b0c0001ff2237ffd041df51f93ffdf1f080df50fc2f93ff71dff70df50f93fe71dfe70df03f63f2c94dfb6fc71dfc70df50fc2f20af3af3afc0f9af6dbdbd50fbdc7f3afc0ff1ffd3af002c2f91f0671df03afc0f98f51f 18))) (by decide +kernel)
def Zfe : List Zj := Zo Zf 512 8 (unB 63 0x85401018b40806810040610168100d0215004061d0201a0401018403a040340856010387008068103c022d0e0100d02078043a1c0201a30022800c0a0403409a401018140806a90a80203028100d2e1500406050201a302a0080c0a0403409a201018140806810accc03028100d022388006050201a 15)
def ZmI : List Nat := [3901,4014,2048,847,8254348,3441,3453,3121,1154,15682672,841,15682657,3313,2088,1243,3624]
set_option maxHeartbeats 0 in
lemma ZmJ : Zd Zg Zfe := capStepP ZmI (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 64 (unW 0xbe11ef35f3bfdbe11ef50f035fbaf3bbe11ef75fc2fe89dfdbfdbe11ef50fc2f75f0e89df2271dfbe11ef35f1dbe11ef35fbe11efe89dfae11ef93f98ff1f718df51f5e11efd6ffd9e11ef98f51f5e11effd9e11ef98f51fdd8e1f8e1f94f05e11ef9afdd8b8df90f90fe1f698dfe1f 14))) (by decide +kernel)
def Zff : List Zj := Zo Zf 512 8 (unB 63 0x4010600c26068f008020c018880d00010041c070901a042b008540604034088e011780c08068000802d4018100d1e01004d8030201a1a08008bc1c040343404011783808068103c022f070100d0200ac406070201a04013600c0e040351802030801c0806970040610038100d000100406d30201a 15)
def ZmK : List Nat := [3121,3754,2438,841,847,8254348,3583,3441,2161,1951,772,15682672,1168,15682657,1917,1243]
set_option maxHeartbeats 0 in
lemma ZmL : Zd Zg Zff := capStepP ZmK (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 123 (unW 0x7f07f03fed48fb2f143adf3b3b10f3b44f143adf91f7e11ef28f91f880df503fedbdbd2b2f23bbda0f22a18dfbb0001ff10f544f141dfabffc4dfde11ef1d06e11ef0698df1d0ce11efce11efed048f050fdf091f0d30001ff6e11ef28f91f580df4cfe1f93f781df4badf50f480df6e11efed93f50fe4f48f681df380df6e11ef50f5617df96f581dfe30dfbe11ef050fdf1de811efbe11ef050fdf1dbe11ef281dfbe11ef767df3bdddd75f75f51fb2fbdb2fbde89df221dbd2bd9251f5bbd91f94f 25))) (by decide +kernel)
def Zfg : List Zj := Zo Zf 512 8 (unB 61 0x4410010b8380a069a080085c1c05034d04004180e0281a6808020c070140d081e01060380a0684260080c0e05034d0083006070281a103c020e038140d000450018580a0680300080c2c0503403780406160281a000802036a8140d08020c018e00a0684010183870050342078042c3e0281a 15)
def ZmM : List Nat := [3771,3624,2438,841,15682672,772,782,3323,3313,1284,3121,3088,15682657,1296,15710882,3096]
set_option maxHeartbeats 0 in
lemma ZmN : Zd Zg Zfg := capStepP ZmM (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 109 (unW 0x7e4fe4f436dfbaf767df7e4f82f40f61bdf41adfd80dfdf8df781df61bdfc80dfdf8df681df43bdfb80df4bc2f3b581df767df3af882f1b2f94f729df3af83f94f61bdf729dfa80df22a18df729dfee11efee11ef83fed091f044f718dff46df0b19df3af3af83feddd6df044f0dd9df0ba01ef3af3af83fed044f0f46df0ba01ef3af3afdddd83f275f1244ffd1d6df112f3afddc61df28f4a4dfa3af980df7e11ef0426df28f4a4df2aa6fbdd61df767df 23))) (by decide +kernel)
def Zfh : List Zj := Zo Zf 512 8 (unB 62 0xd0f00418030281a005c010600c0a06800c00418030281a4410010600c0a068d0400418030281a0060010600c0a06803780418030281ab804010600c0a06980100418030281a0802660600c0a06820088018030281a3402150600c0a06820092418030281a0004016b00c0a06800100418480281a 15)
def ZmO : List Nat := [3643,2218,2438,3886,782,841,15158384,3313,3441,2161,3581,3088,16642956,15158369,3121,772]
set_option maxHeartbeats 0 in
lemma ZmP : Zd Zg Zfh := capStepP ZmO (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 129 (unW 0x1f11ef3bedf1ff1f50fdf6dffd2f11ef2f11efed13b44ffd712f91f1f11ef1f11efedf1f1c0f3b93f3b3b144ffda30001ff12f93f0b11efa9bfe89df04cfae1f82f50f93f21f30f11ef0f11efed1a81df44f33ba01ef91f0f11ef0f11efed191f4b44f33ba01ef91f7e11efededfdfd7e11efededf1fc0fc0f93f93ffdfd7e11ef438df3bedfd07f9bfae1f34cf50f50f94f729dff30df07fdcf28f28f4a4df4b7fe11effe11efe1f14b44ffd112f91f07f07fed593f3b3b544ffd241df12f93f 25))) (by decide +kernel)
def Zfi : List Zj := Zo Zf 512 8 (unB 61 0x10020080c3a06900207804061d03420083006071c01a1004060e038e00d20040f0081c38068002008300e1c0340010041c070e01a00080203038f80d0004010600dae06800d009e006050351040802e030281a0008a00c018140d001a010600c0a06803f00830060503510f00418030281a 15)
def ZmQ : List Nat := [3121,3624,2438,847,1361,8254348,3583,1349,1951,772,15682657,3088,776,1168,15682672,2216]
set_option maxHeartbeats 0 in
lemma ZmR : Zd Zg Zfi := capStepP ZmQ (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 149 (unW 0x1d2275fdb26a0001ff2c0fdf9df48f248f48f275f94f294ffc9dfdf9df650001ffcd2ebfc2f82f94fc50001ff8e11efdd4a4df281df1d190dfdd50f04a4df26dc4f1d7bd5a0001ff94fbd8e11ef8e11efbd1dbd275fbd44f841df94f090df5bdbd21d48f25bda0f2275f6b0001ff75f5bd44fa50001ff94ffc4dfddddbdbd83f7a0001ff48fbd8821d1d75f44f641dffc4df94f07f07f0340f3b44f34cf4cf50f21f44f119bfdf9dfe4f838dfabf3f11ef3f11ef48fabf140f4b44f14cf4cf50f4b44f110b11ef0b11ef3cf18bf4b44f117e11ef3b438df099dfdf6df 28))) (by decide +kernel)
def Zfj : List Zj := Zo Zf 512 8 (unB 60 0xd0400406100381a80103c061f0381a00400406074a01a00400406072a01a20780406070b01a23380406070b01a20090806070b01a20080c1c070b01a80780406071381a83380406071381a80090806071381a80080c1c071381a20080c1c071381a00400802031681a80103c02031681a 15)
def ZmS : List Nat := [3121,3756,841,778,7189388,2182,3771,15682672,2218,2048,1296,2161,15682657,2153,1887,2119]
set_option maxHeartbeats 0 in
lemma ZmT : Zd Zg Zfj := capStepP ZmS (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 100 (unW 0xa50f21f2cfe86df54bddfeddddd090fc0f0e05b0091faafe1f276edf21f05b21f2e50001ffaafdd03f4addfc2f22d61df0dd03f98f00dd83f98f21f027dd50f00bafbaf02c2f5b76edf09af061adf390dfbaf0a71df0290df50f0fa0001ffbaf022edbaf252c0fc0f48f948f22aaffd450001ff728af76edfc2f2f51df 16))) (by decide +kernel)
def Zfk : List Zj := Zo Zf 512 8 (unB 62 0x6808020e0381a20040f008380e06800103c020e0381a001a01018380e069104004060e0381a341001018380e06b901004060e0381a440401018380e06a301004060e0381a340401018380e068207804060e0381a088e01018380e068200880060e0381a080224018380e06910400406100381a 15)
def ZmU : List Nat := [1296,1951,3624,2371,7189388,778,772,15682672,841,3121,1284,3096,15682657,3569,1883,3088]
set_option maxHeartbeats 0 in
lemma ZmV : Zd Zg Zfk := capStepP ZmU (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 113 (unW 0xaf690df250fbdbd0e29b0001ffbdfc4df25d9dff46dfd41df4a0dfbaf2790001ff76edfc2f2c0f461df88f590df275f78edf78edf18f577af275fccf67ffc4df490001ff4bc41df7550f5b583f5bf46df5b5d9df7a9bf20df9df035f7a21f35f0bf7baf0eda79af20a72a72ab90df50f61dfa718f5b698dfa990df9bfa50fe3ff71df0698df16fa890df9af50f75fe71df016fc0f9af035f5cfdf 20))) (by decide +kernel)
def Zfl : List Zj := Zo Zf 512 8 (unB 61 0x3410011000c0e069a0800890060703400400484030381a400802420181c0d2004013500c0e069002009640607034801004b0030381a0034020c0181c0d4404010600c0e069a0200830060703420780418030381a10ac020c0181c0d200401019b40e0690020080c6207034006820020e0381a 15)
def ZmW : List Nat := [1816,1951,3624,778,7189388,2247,2478,15682672,1361,1349,3121,15682657,3547,3088,772,2056]
set_option maxHeartbeats 0 in
lemma ZmX : Zd Zg Zfl := capStepP ZmW (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 113 (unW 0x2e86df291f48f35fe1f7c075fed75f91f48f35fed05b782f91f227d4df0bf5b35f020c5f82f08f2df9df71fc2f24a6df02552ed5ed48f4a6df4cf4cf4b1d591f4b83f5b5b7d4df8e11ef9af1d091fdf6dfa8e11efa2240fa8e11efac2f18f271dfa8e11ef1dc0f91fa450dfbaf21da01d561df030001ff61adf1d00af790df224addf248f48f291f9b0001ffbd25d9df2e41df 19))) (by decide +kernel)
def Zfm : List Zj := Zo Zf 512 8 (unB 60 0x80111c02030381a8010ac02030381a80115402030381a8010d402030381a80109802030381a00109802030381a20789802030381a00419c02030381a80119c02030381a80118802030381a8011c402030381a80112c02030381ad011c002030381a00882040030381a80103c40030381a 15)
def ZmY : List Nat := [1296,1951,3327,2247,15682672,782,3758,772,16774028,841,15682657,1284,3121,3569,1887,2153]
set_option maxHeartbeats 0 in
lemma ZmZ : Zd Zg Zfm := capStepP ZmY (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 85 (unW 0x16f0698df860001ff0e016f27016f2ccf08b5f08816f5b5bab2f296f78fb2facffc6dfc50001ff5b018fc2febfd50001ff00b2f5b0b2f0e035f035f1e09af004f2724a4df0e094f2724a4df00250f06b8df29bfdf9df09bfdf9df07d4df0df9df02b71dfc2f2 13))) (by decide +kernel)
def Zfn : List Zj := Zo Zf 512 8 (unB 60 0x1005000c0181a200854920c0181a0010045e0c0181a006804500c0181a0010042a0c2401a8010042a030701a0010042a030701a02d02002030381a01f82002030381a02302002030381a01b02002030381a01702002030381a00c02002030381a0010f002030381a21e03c02030381a 15)
def Zna : List Nat := [3121,2438,3756,782,841,2541,8254348,3441,15682672,1691,2161,772,1887,15682657,1296,2113]
set_option maxHeartbeats 0 in
lemma Znb : Zd Zg Zfn := capStepP Zna (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 198 (unW 0x7f07f03f216df03b4b4bc0f43adf4b751df040df07f4a4dfcdc0f2b0001ffc0f707f07f03fed48f3bf1f5767df5f1fd40001ff4cf4cf03fedf1f4bf1f4addf0e50ff1f1112f50f07f07f03fed4b0001ff04bc0f5451df8a0dfe86dfbaff90001ff0861df7a0df503fed50f752b0001ff5005c50001fffc4df828250f203fc0fe89df2203fbdaaf225bbd80ede1f2576edf083fbdaaf0e080e02c5fc0f00bdaaf0e091f8282ede1f22fa0001ff2576edf0e221fbdaaf22250001ffbd80ed025c0f00bdaaf0091f94f982ede1f2c0ffa0001ff25c0f2921bdaaf27bd85bede1f5bac0fed996f3b3bf46dfc50001ff5b16f76edf18fc2febf261df 32))) (by decide +kernel)
def Zfo : List Zj := Zo Zf 512 8 (unB 61 0xd0085418030351010042a0c0181a680802150600c0d0004010a8300606840f0085418030342158042a0c0181a 6)
def Znc : List Nat := [3121,3756,847,841,2182,7189132,3321,1296,772,1349,3088,15682672,15158369,1951,2056,1887]
set_option maxHeartbeats 0 in
lemma Znd : Zd Zg Zfo := capStepP Znc (by decide +kernel) Zx (Zn 59 337 0 (Zb Zk 39 (unW 0x4cf4cfdf9df4b544f86f5bf94f07f438dfdf6df0560001ff07f40f4b21fd90001ff190001ff07f07f40fdf9df04b3b544ff40001ff94f07fa0f4bc2f2a0001ff04f07fc51df 9))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zxb : List Zj := (((((ZhK ++ ZhL) ++ (ZhM ++ ZhN)) ++ ((ZhO ++ ZhP) ++ (ZhQ ++ (ZhR ++ ZhS)))) ++ (((ZhT ++ ZeO) ++ (ZeP ++ ZeQ)) ++ ((ZeR ++ ZeS) ++ (ZeT ++ (ZeU ++ ZeV))))) ++ ((((ZeW ++ ZeX) ++ (ZeY ++ ZeZ)) ++ ((Zfa ++ Zfb) ++ (Zfc ++ (Zfd ++ Zfe)))) ++ (((Zff ++ Zfg) ++ (Zfh ++ (Zfi ++ Zfj))) ++ ((Zfk ++ Zfl) ++ (Zfm ++ (Zfn ++ Zfo))))))
set_option maxRecDepth 16384 in
lemma Zt : Zd Zg Zxb := (Za (Za (Za (Za (Za Zqi Zqk) (Za Zqm Zqo)) (Za (Za Zqq Zqs) (Za Zqu (Za Zqw Zqy)))) (Za (Za (Za ZqA Zmd) (Za Zmf Zmh)) (Za (Za Zmj Zml) (Za Zmn (Za Zmp Zmr))))) (Za (Za (Za (Za Zmt Zmv) (Za Zmx Zmz)) (Za (Za ZmB ZmD) (Za ZmF (Za ZmH ZmJ)))) (Za (Za (Za ZmL ZmN) (Za ZmP (Za ZmR ZmT))) (Za (Za ZmV ZmX) (Za ZmZ (Za Znb Znd))))))
def ZhU : List Zj := Zo Zf 512 9 (unB 78 0x401018140806163690000080203028100cd94010020080c0a040302d0000080203028100c0b600401018380a040302d001004060e028100c0b4022020080c0a04030d10000080203028100c34400401018c40a04030d100000806050201858a94000020080c0a04032310010042e03028100c8c4000020080c0a0403361000008020502018588b4004010181408061622d 15)
def ZqB : List Nat := [3901,1816,2161,2438,1887,16774028,772,15682672,3441,3313,3608,4014,3121,1284,2283,1691]
set_option maxHeartbeats 0 in
lemma ZqC : Zd Zg ZhU := capStepP ZqB (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 539 (unW 0x100fd5fcaf05f0c07b8d005f08d008b13e0115e0cb11d5f2e00c00cb9e047f2e0f4f2e06bae071fb5f84ff3f2c5f504f2e3f89f38f561f0c2b0f81fa81f784f3bc4fa90001ff81f4b6dcda73f78ff4f81f7a0f2950001ff81fec71f89f5ccd71fd2f524f24f538f6c538f0c55460001ff581f6b6b6ca81f81fa43f84f81f4bac4fc90001ff81f38fa42f4ba4b590001ffaf4f4ba4baa6baa6ddb5f3fd2f55060001ff5581fa5a6de60001ff81ff2fb0fd1f84f3a0001ff84fec5c7565f81f81f55fbf56c0c584f0e56b6b6c4b43f54b84f54ba5a0001ff54b42f08ff4f4ba6b1e534fac21ef3b21ef2b1e1ec110c0c505f0c218d8d4b5b8d15b171b5f05f1f4f8d1ec19b11db112b11a0f110c51f2f5d1f118d4bd1f1571fa0f505f4b1170aff4f154b54b8d4b1e12b15159b154e10c5158d1154b05f1f4f158d19b118e047f4e08d0e0fd8dfd1f7c21ef001d00b1f1e0ec0000fcafd5f0e07b3e0118b8ba821ef2e00c0e0db0026f08d008b21ef0e0a1f047f7e08d0e026f008b0e08d1e016c16c26f026f00e8ba821ef0c00e2f126f8d43f9c21ef5721ef0a1f47f0e0b3f8d26f08b8d07b011e2fe2fcaf2e08c21ef00c008621ef0e07b08d3e047f0e07b07b0e04af0e08d0e08c21ef00e2f00c0e09b5e00c0e07b08d1e047f5e08d008b0fd8df07c21ef0e2f0e085f1e0bc1100fd5f6c21ef00c008d002b00116c21ef0caf00c007b8d0e047f0e08d17005c21ef2921ef0bc1bc1caf0caf0c00c08d08d0a30df010 69))) (by decide +kernel)
def ZhV : List Zj := Zo Zf 512 9 (unB 71 0x103c0203028100c1942078040605020683280020080c0a040518d00040101814080a55a00080203038100c2c5101004060502018589a020080c0a04030b1fc040101814080616240080203028100c2c42078040605020185884010b80c0a04030b1080203080140806162100406050d8100c2c420080c0a12020185880020080c0a04048b1 15)
def ZqD : List Nat := [1887,1361,3121,16774028,11588128,11488353,1917,1284,3313,1951,1816,2218,782,837,3323,3754]
set_option maxHeartbeats 0 in
lemma ZqE : Zd Zg ZhV := capStepP ZqD (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 541 (unW 0x2b31d8b00fdc21ef04c072b064f0ce2f61f1e0b1f85f0302b11e02b0e014e02c3d3d03d003d9b9b02b31d8b00fdc21ef04c072b064f0ce2f61f1e0b1f85f0302b0e014e02c3d3d03d003d9b9b30f038b33004c0300c0e2f0761f60e0685f060e0b10001ff63d3bf08f6df6006006006e0001ff3732b30b0e0d0f30f661e0730f004c2e06b9df0061f7e03c03d3bf03c00da7dfcc21ef003c00bc0bc0d0f0e00b0e0d0f4e05b4bd5f004c0e00c0c5d00cb061f11f61f04fe03d0e09b009b03d00bbf03b21ef11ecd5f00c0c04cecbc21ef0c0e05d2e0eca0f0e0ec03d09b9b3d10a921efd5f054c0c97f16b6b05bcb5b101016cadfc7f0e13d19b9b3d0e00e1d5f004c80f0c5e080f1e03d09b9b3d0e061f155b61fd5f4c4c004c4c1cf61f0cb0f04721ef0124f3e073f61f0e06df2f061f003d00e9b03d110d5f1d5f4c0db101921ef0c0d5f61f1e0a821ef0d5f2e0a0f0e0d5fc7f1003d09b9b3d11005721ef04c0c00b0cdf61f161f43f05721ef0a1f0e084bdf02921ef2921ef03d09b9b3deca921ef1104c4ca9f0c5010161f5721ef714b04b42f11ba4fa4f4b0118b3d1019b9b3decd5fc3f07921ef0cbc21ef0bc21ef097f197f161f0710042f099f99f0080f03d09b009b3d5d5f4c05af05a21efdb11921ef01921ef061fcb1e06cadf1c0e03d09b9b009b9b09b3d7001100fd5ffc0001ff004c0e00c0c7b0e061f007b02fe03d0e09b009b03d00 66))) (by decide +kernel)
def ZhW : List Zj := Zo Zf 512 9 (unB 70 0x401018400a0403029100406050d8100c0a4401018142404030298808020302810120a5a020080c0a0404829103c020302810120a4401018400a0404829100406050d810120a440101814240404829000802030281014434000010040605021310008820101814084c4000010040605021d900000401018140819400207804060502065 15)
def ZqF : List Nat := [1887,15682645,16642956,1243,12186508,2348,2178,1168,776,1917,3624,1154,3313,782,3121,3608]
set_option maxHeartbeats 0 in
lemma ZqG : Zd Zg ZhW := capStepP ZqF (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 566 (unW 0xec5ca921ef6cf1b2b0a9f1b04046c1b74a0ae5adf442f10e6df1fc21ef311b31b0b40b01043434fb3d1a21ef1b3d049b9b17921ef003407400e5adf442f00e6df0fc21ef010e00b40b3e0fb3d1a21ef3d9b009b0cbcb022f6921ef5921ef71f400cb0e0a10df00e6df0fc21ef0a10dfcb0cb01c01c0bd0f0b2e0fb3d1a21efcb3d1c9b09b9b09b002b1b1bcdec4e030f012e0630001ff2b03d3d03d9b9b2b0bc5ca921ef6cfd3f0d0fcb307cb3f7cdcf1303031d3f1d3f36a0001ff37c30d2f333d3d3d3f3dd3f9b9b2b3d3f00f0e0e3f2b0e2f1e085f03014e03d3d03d3d003d9b9bec5ca921ef6cf1b2b0a9f1b03036c1b750001ff3a0ab5f33111b31b2b0001ff3301030f3a333d3d41b3d039b9b7921ef003306bf300d2f30010e0c90001ff34e03d3d03d9b009bcbcb022f6921ef5921ef79f300cb0e0db05bfcb0cb01c01cdcfd0f3e03d3d0cb3d1c9b09b9b09b100171100710e0790001ff660e06061e0daf43bf00720001ff603c00602b10b0ad0001ff1d00001ff18d0001ff0f10001ff0d0f10e0001ff671f6002b0772b0070e0760e06060e060daf3dfb0061e02b0bc0bc0e0112bee0eafec21efba21ef5e03d3d0e0daf3dfb4e02b07a0f2b00ab0e0ab60e06060e060daf3d5cf0061e02b0cddb2b00cd0e065f60e06060e060daf3d3bf0061e02b1db110d3f1100fdc21efdb0010072b65f2b00e2f060fd1f02b162b1e0185f05e0001ff0e013d3df10df2b03d3df10df0e031e0 68))) (by decide +kernel)
def ZhX : List Zj := Zo Zf 512 9 (unB 70 0x2208040605020290008022401814080a4002009140605020290008021701814080a4002009340605020290008020308014080a40020080c3e05020290008020303814080a40020080cf20502029000802030286c080a40020080c0a22020290008020302848080a62020080c0a040302968080203028100c0a440f0080c0a0403029 15)
def ZqH : List Nat := [1887,16642956,8250965,3990112,3453,3624,2218,3313,1917,1414,3121,776,782,1243,2438,772]
set_option maxHeartbeats 0 in
lemma ZqI : Zd Zg ZhX := capStepP ZqH (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 603 (unW 0x2b0e0d7f00112b0e01d004c4e07b2e0eaf0ba21ef5e03d3d00daf3d3bf2e06b0034f0a21ef00111d00a0f0e04c0e07b04c4c6e04dae0daf3d3bf0e00b8e07bf0e07b07b0114e05921ef6e0e2f4e0daf3d3bf8e01078f14a0001ff12b14d04d00e104c011e0d0f71fe2f0230001ffebf60e043f6a21ef5721ef060a1f006daf3d3bf0e066061e010490001ff13a0001ff12b10b00e1004c011e01c1cd0f71f0f50001ff60e0666b6b006060e063d3d603d66003d603c00a4f0ec11a921ef0e12b1014ce8f11f3f1630001ff7dcf06dd0f1250001ff11a1a71a0001ff88fa50001ff01ba0001ff1b0001ffa3a90001ff1daf3d3bf41303230001ff1330f3a7001100f0f50001ff02a0001ff0e04c0e07b7e04d9e0daf3d3bf3e00b4e07db1e0db4e0cb24fcb0e024f4e0930001ff08b0001ff4e052f4a21ef1e0daf3d3bfce0db30f1e0db0e00b0e0160001ff04cce06b6b4e01a7df3d2d21ef003d09b1e09b0099f0ec100e10c3f3721ef7921ef1e060f57f2b57f1004a0001ff1d0f161fd1f0e010240001ff003b0001ffd0f1b0001ffd0f0e0e50001ff1daf3d3bf0031e0d0f10e07b07e40001ff07b1e029f01d21ef00d0f067f0e0dcf2e07bae0daf3d3bf5e00b0e060f011f640001ff60f04c060f0d0f05921ef06b0001ffd0fd0f60f64f2b64f60f00db0e0e3fcb05bf000b0001ffd0f0e08afdaf3d3bf00550001ff1c1e0d0f60f0034f0a21ef02bacfec0e04cec57f0e0d7f00b10b0e030fec0ec6801ef00d21ef012e0440ec5d3d03d9b9b02b0a921ef0d0f4c36b6b07c7c0b10b030310e6df1fc21ef313b9f37c3079f33fb3d1a21ef3d9b9b12b41d00f004c0eb0df2b064f1e01d0300b10b0e08e8df0fb21ef014e03d3d03d3d003d9b9b0 80))) (by decide +kernel)
def ZhY : List Zj := Zo Zf 512 9 (unB 69 0x68080203028100c40481e01018140806202401018400a040310120080c0a1b020188090040605090100c4040000201814080619a0020080c0a04030cd000008020303810148044040101814080a401a020080c0a0405201e010040605020290040080203028101480c0040101814080a40040f0080c0a040520022d804060502029 15)
def ZqJ : List Nat := [1887,16642956,1361,2348,12186508,3121,11588128,3313,841,1917,1243,782,1284,2503,3441,2218]
set_option maxHeartbeats 0 in
lemma ZqK : Zd Zg ZhY := capStepP ZqJ (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 663 (unW 0x30a921efd5f057b36b6b07c7c0b0301fb35cadf14b21efb9f0c7c0e4cdd2f36cadf3d49b9b134d5f300fd5f0071f301d0d5f1e0b1f0d5f000b2e0e801ef1ccd5f00c0410df30d2f003d09b9b0eca921ef31bf2f07b1b504045721ef1bacf4a0a1fb3265df141b0b40b040c44769f33d400b9b9b1ec1bd5fc3f07921ef7b003461f067f40042f0fb0265df14b21ef00c0b40b0e069f003d09b009b05d5f7b07b22f05a21ef67f400cb1e0fb05cadf54b21ef01c0b50b00d2f003d09b9b009b9b0b9b0a0f1bdb07065f6060600660265df410dff4f60410df00c0600ec70d5ff2f007b1e060a0f0e0db1bf2fd5fd5f190001ff09fe060e0265df410dff4f1e00c1e0ec00d5f03d009b009b1e070db6ddb0070b1f00cbfbfdcf60e066006daf3d3bf0063e02b11b1b08f11ec11c50001ff0e0d0f2b0ec10b1f0060f2b100f3f7bf00b1f0103d0001ff00db2b360001ff2bec01e8adf3d020df0030f1e02b100e1a921ef1d3f1101d0f450001ff2b0001ff117b11f1640001ff6d16b6b07cc4f5bf117c17cca0001ffaa0001ff7c016da0f0a0001ff331daf3d3bfb9f1d3f33720001ff37c007b7b3e07af0a90001ff960001ff00c3f3721ef7921ef007b07b3e06b6bae03c3c1e0daf3d3bf5e02bb5f00f3fd2f024febf1b1b6d660001ffc4f590001ffd60001ff5a0001ff0e0d0fcd061f24f07b00430001ffb0fe921ef4721ef00606d60a0f1e0001ff61e06df20001ff66066daf3d3bf006006002b30f0b030f00a90001ff31b1b7338af330e0d0f30c4f307b00150001ff6600660e06060066006e8adf3d60061e02b18af110d3f1100f0190001ff00100750001ff2bd0f2b01d0e2f060fe60001ff02b162b0e0b1f0185f00e0001ff0e013d3d530001ff2b3d3df10df0e033e078f0e011001e0df2e029f01d21ef0c1f3e069e03d3d001a7df3d2d21ef0e01c1e0 86))) (by decide +kernel)
def ZhZ : List Zj := Zo Zf 512 9 (unB 70 0x20080c2c0503026c0080203028100c098401018c40a040302600080203098100c09800d010040605023760008020c018140cdc8002008300605030ea000802030b0140c3ab0020080c0a04030ea10ac0203028100c3a8002078042604030ea00080203098100c3a80020080c2c050336e0008020c018140c5ca2020080c0a0403101 15)
def ZqL : List Nat := [782,1296,3754,2438,2218,15682672,3313,841,3121,1917,3583,1284,15710882,772,16642956,3088]
set_option maxHeartbeats 0 in
lemma ZqM : Zd Zg ZhZ := capStepP ZqL (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 386 (unW 0x9d9d1c0df080f00e5adf442f00e6df001040e04e1df400103b095f095f09d5f0001ff8b8b4c6b0b0bc0e6df95f20bc95fc00001ff9d7c1fa1f0e6df265df0b011095f9d9d920001ff07b8b7b4c64fb1fcb0300e6df00100cf0e0301095fd0f95f0e06d310bc5c110c10df4c80f16b6b07ccb7c3c3cbc3cc9fc9f6b9df3c5b21ef5b21ef611df306b36b4c4b6b42f4fb3ba5df1e473f473f1fb1fb313302df14f335b21ef5b21ef621df0e34c4b42f1fb34265df144c5f431002df133a7f3ba7f3539d9d521df080f0e042f0fb0265df1040d1f4005e1df0e0a7f3ba7f0e09d421df0bebdf4c22f6b0bc5cadfe67df40bc8c1df21fa7f9d700265df101a7f9d9dd5fd5f300f4cbe7dfcb0cba8f3e00cf08b008ba7f85f9d9ddb07b307b4c64f05dcb00fb05cadf1050302b0e050a7f0a7f09d9d9b9b80f06b6b006b42f0fb0a4fba5df40073f473f0fb0fb010ab0e05b21ef5b21ef340c3b0c42f3cfb33c3c665df442abdf42abdf15cf15cf3a7f3ba7f31334f0a21ef3b21ef35d5f5d004c57f0e05d00b1e05d0265df14b21ef0e06ddb0f11df0e0a7f9ba7f0 52))) (by decide +kernel)
def Zia : List Zj := Zo Zf 512 9 (unB 71 0x400802030286c08098000008020309810131a020080c0a220202608020308014440404c10042e0302a3808098200934060546810130002009140612020260004010181c240404c6808020302848080988010040605090101360020080c0a120202608021701814240404c10049a03028480809820080c20050901013000200830060503026 15)
def ZqN : List Nat := [847,1674,3771,2178,8254348,3441,2218,3313,1917,3884,1951,776,15710882,15682672,1243,3121]
set_option maxHeartbeats 0 in
lemma ZqO : Zd Zg Zia := capStepP ZqN (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 226 (unW 0x100001ff4d1b03eadf97fb0fe3f251df099f590001fff00001ff100e17b0d0f110e2f160fa60001ff0e01cb03f0001ffd0f03010d0f0e077b5c60f29f10bc85f6b62f0d10001ffbbf5c1bb1f16adf29f0d2fe2f960001ff0d41df62f76c4d0e2fe2f43fa1f77b7b0e2fe2f6be801ef6921ef6921ef1c7b07b5af22f22f5af5af7b1c1f0838df22f01c6b7df22f6b9df500001ff07b1c1c6cb1f0b1f0cbd2fd0f00b41df62fcb0cb052f001c0062f77b5c1c1c5af80f6b0e10001ff4de60001ff1c22f6d60f170001ffb0f65f151df0e10001ff3e0001ff1c1c22f30f33e6edf99f76c4d0838df5f6dfa1f77b7b1c6b7df6be801ef510001ff5c7b22f0460001ff01a41df5b21ef5b21efb10001ff3ec6c4d37b1ba9f721df1be5adf442f10e6df1448d38d13437f1df4313b31330f3 38))) (by decide +kernel)
def Zib : List Zj := Zo Zf 512 9 (unB 69 0x10040610038140809800401018580a0404c0020080c4e050202600100406570281013000802030e0140809b40401019e40a0404c0020080d20050202600100406ad02810130008020347814080980040101ab00a0404da020080c0a560202680100406052981013007804010186c08098004010181c360404c0300080c0a1b02026 15)
def ZqP : List Nat := [2088,847,1674,4031,1296,8254348,3088,3583,3885,3313,3121,1917,15178272,2179,1881,15682672]
set_option maxHeartbeats 0 in
lemma ZqQ : Zd Zg Zib := capStepP ZqP (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 298 (unW 0x130001ff5c1bb1f1b750001ff013eadf1b8b0d0f1b9f0001ff52f130001ff080f1b7b0e04d04d1950001ffc3f01cf0c1e06bf0e010661df1e03c1e0706c80f1b7b0011c3f000c1e0b0f106b6bd0f10e06b03c00e27dff10001ff08b7ba60001ff104d04d004c3e08f0001ff62f0e03c0095f62fd20001ff0fbf07b2e0001ff107b07b4c022f7e03c0e095f77b5c0c10df80f95f6b6b0c9fe67df3d21ef3d21ef701b7b0e00b134c0c5e099f7080f1b7b00114c4c00c4c4c3e03c003c3c03c99f708b7b30f100b004c1e06b6b00c9f0099fb10001ff030f07b6e0001ff1004c1e0b3f0e0c9f0e077b5c180f6bc10df3c300001ff4d1b01cf1cfb0ff2fa60001ff03721ef3721ef0cb8fc3f8bc3f1b1bb8f7b4c014c06b3eadfc3f861df104c3cb8f3c3cc3f4c0300001ff080f1b7b00c0cb1f005bd0f860001ffb4f0661dfd0f0e03c00b4f0d0df080f1b7b00c030351df300 43))) (by decide +kernel)
def Zic : List Zj := Zo Zf 512 9 (unB 70 0x20080c8805020264008020307014080980020080c1c050202600080203358140809800d010042005020260034020308014080980300080c200502026f008020308014080990020080c2005020261004500308014080984010600c2005020260008020337014080980110100c3e050202600081e030f81408099a020080c0e0502026 15)
def ZqR : List Nat := [3441,3121,3313,3885,1155,8254348,3088,4031,847,1816,1917,772,15710882,2439,1243,15682672]
set_option maxHeartbeats 0 in
lemma ZqS : Zd Zg Zic := capStepP ZqR (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 272 (unW 0x530001ff0531df0d0f1001c022f7e03c0e01cb50df730001ff4d6db50001ff00b0f84f170001ffc61dfa7950df730001ffa5c75b04f00a1100c260001ff07af060f6ba43f1a11f6bfa0790001ff451dfaa3caa06bb10001ff3f30001ff0e301100c660001ff6b9df6b9df03362f62fa0a1330a921efa921ef57edf5cd3fcb1cbebdf5c0c5af197fcb6be7f5c50bdf1b3fcb260001ff183fdf3c3c5cd3fcb6cf6cf57edf5cbc1c0cbebdf5c180f6be7f5caf0001ff15b5b1183fdf5cbc700001ff3100c33af0001ff3aa0700001ffbebdfb8f06baf0001ff3c700001ff4de7f0b0f89fa61df3900001ff5c18f0001ffc10001ff4d5cd1ff50001ff1961df6d0001ff0cb10cb111e0cb00b3fcb0e03c0cb00b20001ff06d0001ff0cbcb1cb04d0ccbb1f4d0b3fa1fa1fd7f03c00b20001ff0701a8f00f1d4d1be7df00f1d4d04d00fa8fa1fa1f1d03c000f0130001ff5c0750001ff80fb1fb3fcb0d0f80f97fcb0651dfcb52f03c 45))) (by decide +kernel)
def Zid : List Zj := Zo Zf 512 9 (unB 71 0x1182004010181408098d04008020302810131002078040605020260004350080c0a0404c0008540101814080980011ec020302810130011010900605020260004012c80c0a0404c0008027a0181408098001004b00302810130002008300605020260004012700c0a0404c0008029101814080980010055c03028101300020080c620502026 15)
def ZqT : List Nat := [841,3901,3885,1887,2179,8254348,772,3583,1155,3441,3313,1691,1917,15710882,847,15682672]
set_option maxHeartbeats 0 in
lemma ZqU : Zd Zg Zid := capStepP ZqT (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 327 (unW 0x840001ff4d4d240001ff1cb0f7f0001ff03cb840001ff104d240001ffe7f1c018f0001ff03cb040001ff104f5b071f00fc30001ffb0f08f0001ff0ad7011001001c1c0d3f06b6b085f2e0adad0d30001ff3110101a9f018b6c79f0fc0001ff330ad71e00e10e08b6c3e0ad0a21ef0a21ef1d34fbbf04d58f34fb1f8b4d34f58fd7f0034f0ad731010197f11c01c1c60f1c1c60f1097f5b1adad0adad97f95f110001ff0ec000e1b8f001c1e01c1c8b6c0f0001ff13e0ad95f701100e2f00c1f02b1022f10e085f00adad0adad06b9df720001ffaec06c16c14d04d5b0aa9f06bf060f8b7bf6c16c1a1accf6e0001ff1eaadad0ada3310001ff3ec6c1016c01a9f6c01018bb0f1a6cc51df1a06ba6b36c30ad040df3730110b03038ba0a13a4f8111efde0df3ec10101a9f018b6ca0a3301c40df11b0001ffff0001ff11011060fc1fc1f060f1105b1ad1adad0 42))) (by decide +kernel)
def Zfp : List Zj := Zo Zf 512 9 (unB 71 0x3404010181c0809800103c0203038101300020080c2007020260004010181c4e0404c00080203038700809800882002030281013000d040040605020260046020080c0a0404c02480401018140809801f808020302810131a1e01004060502026005c020080c0a0404c00600401018140809b90400802030281013220801004060502026 15)
def Zne : List Nat := [3441,3121,3625,1887,3453,15178272,1155,1951,841,1917,2242,2282,3313,8254348,15682672,772]
set_option maxHeartbeats 0 in
lemma Znf : Zd Zg Zfp := capStepP Zne (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 349 (unW 0x840001ff7c5b0bc5c75b01c1ce40001ff80fcb7c07c0a0f6e0001ff7c52f7c7c07c0bc52f640001ff05ba0f1d8b00f006c0150001ff5b01d06e0001ff1e01d52f8b0052f640001ffaec5ca0f5b8b5b06cb5f0f3f0350001fff2f6c52f8baa0f2e0001ffa0a8ba4fa4fa052fa40001ff0ec6c80f6cc3f000e1ccbd7f0d7f05b850001ff7d1f06c52f0cddd0001ff0e06c95f8111ef8111ef0052f840001ff0cbd2f0cb1c1c6c022f0024fb50001ff1d01d0ed0001ff52f0cb0cb2e0cb1c0052f010001ff1e058f005bec01cfecb0adf7cf0034f011f0001ff00ec0ec0050001ff7c07c05b4d4dbc5c040001ff5b1cf1c80f4db0f7c07c1d90001ff4d0001ff0e7cbc7cbc37314d4d08b01c1c60f4d8d7c10108d7310bbc8b8b101c1c60f80f4d16b6b07c8d7cbc8d71e00e10080f4d08d8d008d2e080f8da40001ff0d0f7b0001ffbebdfd0fc3f6b6b03ca40001ff1e0111f2b0001ff0e057f08d8d008d003c3c008d2c0001ffd00001ff10bc18b8b08b8b89f01c1c60f1c1c60f4dd0f16d6b6b0b5f8d8c0001ff30f3c3c0bc1c8da00001ff0b0f7f0001ff0a00001ff0e034f0b0f171df0 53))) (by decide +kernel)
def Zfq : List Zj := Zo Zf 512 9 (unB 61 0x34040101814087c8401018400a043e4d0100406050213e10040610028109f0802030286c084f840101814240427c0040080203038264008021701814130004010600c0a0984010600c200504c801004060702826000802030b014130004011400c080984011400c200404d101004060702026 15)
def Zng : List Nat := [782,1951,3754,1296,8254348,772,2503,3121,3313,1284,3583,777,15682672,3088,1243,3441]
set_option maxHeartbeats 0 in
lemma Znh : Zd Zg Zfq := capStepP Zng (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 409 (unW 0x9b9b731005fbc5c11cb060fbc80fcb16b6b07cbccb7cfc01047fbc5cf1cb9b9b3a0df35c0e100101b71df1a0a5cf1a4fa4ffc09b9b731005fbc5c11cb03bbc80fcb16b6b07cbccb7c101005fbcfb1cb9b9b7a0df35c0e100101a71df1a0afb1a4fa4f309b9b6a0df06c80fc3f0057f057f01161f0971df10073ffb095f99f99f009b9b5a0df0cbcbbccb022f00bc4e0001ffbc164f064f0cb0e0fb0cb00220001ff6b4fd1f0cd7011f6dd2fa0f11fe3f24f006ddb07db0b1f00cbfc0001ffb4f66066060e0730001ff6a1f16d11f1b0f11043f6c0001ff1150bdfa1f61f062f66050bdf56f56f5d0001ffdb0df11a0f11d2ff3f2e1d2f190001ff11650001ffc90001ff0afdb17afec0001ff3130f31330f356f56fc10001ff35c1e16dc90001ff1ac0001ff13a4fa4f31c30001ff062f0d1fa0fd0fcd0b0f10b1f0b1f0cb052f70061fcd61f0e0cb0001ff62f2e09b9b3d0001ffcb0df1080f0e10db1101860001ffdb010e060f78f060f6c0001ff301030f095f00db21efdb21ef73e07b0c3f11ae06d9df5e0db21efdb21ef640001ff37b5c0e10050001ffea0001ff1db0001ff03a4fa4f309b9b710001ff034f005b5b05f0e005fb1fcbb4fb4f00cd171df0b4fb1f005fb4f 57))) (by decide +kernel)
def Zfr : List Zj := Zo Zf 512 9 (unB 70 0x30020080c0a040317600080203098100c5d80020780406070206a0034040101814081a90020780406050206a0008540101814081a80020080c20050206a00081e030f814081a80020080c0a1b0206a000004010184c081a80020080c0a130206a0008020302848081a80020080c26040306a0008020308014088a80021a80406050237a 15)
def Zni : List Nat := [782,1674,1296,1951,8254348,3313,2438,3583,3121,3884,1917,2088,841,15178272,15682672,1243]
set_option maxHeartbeats 0 in
lemma Znj : Zd Zg Zfr := capStepP Zni (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 367 (unW 0x9d4cc3f6b3c9c5df5d4c9d9decbc7b4c4cbcbc09c5df10fb003c05d05d0104cc10df4c0e00a0df05bdb00f004c6c084f5b0b1f0c81df1e0b4fa5fdf085f0e0d9f7317b7b0bc5c117b060f4c80f16b6b07c7c1010bc11e90df175b0db00f4c69fb0f0c81df0d90df31101011b1b7b4c6c4c4c016c84f01b981df330111bc90df3ec5c111b1b7b104c6c1b01016c1bb81df1a0a3111ba4fa4f30cafcaf7017ba8f00f4c6c4d7b17bbe7df00fc1f7b4d04d00fa8fa1f0827df00f0a90df0ec6c80f6c7bc3f1e01161f6c0a81df10e06c0099f99f00a0f590df100e17b04c7110160fb5f0e010f3ff71df0302b02b01030f0e0890df07b06c16c0e060f681df1be0790df07b4c6c022f00581df14e095f009d9d79f07b4c0300e6df0e0100cf0e0302b0e0100cf0e01a0df3ec5c111b1b7b104c6c1b01016c1be71df1a0a3111ba4fa4f3095f7e0001ff01107b7b017b07b4c6c00d3f06b6b085f1e0 44))) (by decide +kernel)
def Zfs : List Zj := Zo Zf 512 9 (unB 69 0x441001018140814801a080080c0a040a40390100406050205200880802030281029008c0401018140814801a020080c0a040a50020780406050205200103c0203028102940080203070140814800401018380a040a50020080c20050205200100406100281029000802030294c08148004010181436040a40020080c0a1202052 15)
def Znk : List Nat := [1296,3901,3754,3313,15682672,2438,2218,846,1284,3453,3609,1691,841,8254348,3441,15682657]
set_option maxHeartbeats 0 in
lemma Znl : Zd Zg Zfs := capStepP Znk (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 371 (unW 0x9b9b0e058f0020e1bec5d61f0b0adf7cf005d05dc7f70073f05d0ad00821ef0821ef0202bc5c20bf61fbcb0f2023190001ff2273f2fb7cad39b9b7b31b1b7bf1b7b003e7df6beaf05da1f190001ff0073ffb0ad6b9b9b34f0031b1bd1f1b1bec5d0e057f0e05d3e05d0ad9b9b308b02273ffb3ad9b9b30bc5c4302bc36b6b02230303fb3ad9b3cd205bf00f2b0f0b1f8bebf0ad9b9b341d8b00f0e0e81df3064f8b1e0b1f8b073f3e0adad0e50df9b2200b0f3b3bf91df1bad7c50df9b9bec5c20bf1b84f1b00a46d06c1b20e3f026b6b6ca43f3a1b765fa004f65fa73ffbaaadad1baadad06b9b8b1be7f0b0f8b3bc4f1b9b9bec5c438b1b65f06c1b8b04046c8b1bcd4a0a73ffb38badad1b309b9b1b0e03e7df03e7df0326b0a1f52f00d8f20073ffb0ad0e06b9b9b6c1b1b6cc3f0057f057f03461f0691df40073ffb0ad0e09b9b8b8b022f00bc2bc464f064f0cb0e073ffb08bad00 43))) (by decide +kernel)
def Zft : List Zj := Zo Zf 512 9 (unB 70 0x23010040605020a6003404010181408298002078040605020a600340401080140829800d0080c2005020a6000802030801408299a020080dc205020a60008020302958082980020080c0a1b020a600080203028480829803f01004060502382c0080203028100cdf800004008020303852002004010b80c0a14800801004060702852 15)
def Znm : List Nat := [3754,782,1691,1361,8254348,3313,2478,1284,3901,2178,1917,841,3323,15682657,15682672,772]
set_option maxHeartbeats 0 in
lemma Znn : Zd Zg Zft := capStepP Znm (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 351 (unW 0x9b9b101024ccb25d1ad9b9b10bc5c11024c80f16b6b02cb2bc5d1ad9b9b111d100f004c0e3f1064f85f1e0b1f85f4e0adad05d21ef5d21ef157edf5c24c4cbebdf5c116be7f5c1cb26aadf5c5d14d21ef4d21efec57edf5cbca9fbebdf5c180f6b6b6ce7f5c715b5b5d16aadfadad5cbc9b9bec5c1e104c4ca9f201016c171a0a35d11ad306b21ef5c0b9f80fcbc10df6b6bbc665df9b9b0e212064f164f010cb2205dc10dfadc10dfb9f09b9bec80fc3f0057f057f0116c011f10e05d0ad009b9b2cb4c022f002164f064f0cb0e05d0adadcb4c009b9b0e00e1c1fc1f004c80f1e080f5d0ad6b9df6b21ef8b8b4c6b2bc5d4cd1f2011f2026df2f11f2f2fa0f007207205d00cb273f60fb0606ad00ad0a1f7db3b3b0f43043f3b338b4ca1f4c4c1cf073ffb6adad0ad4c0072691df20b0f405d05d0cb052f203eadf036bdf20e0273ffb00ead0e0 41))) (by decide +kernel)
def Zfu : List Zj := Zo Zf 512 9 (unB 67 0x340401018140832808808480302810650020080c6205020ca00401018400a04194008020302acc083280100406050d810650020080c0a12020ca8020318814080619403404010181408e28118080203028116500d010040605022ca01a020080c0e0414c034100101814082982d00802030281053011010040605020a6 15)
def Zno : List Nat := [3884,3313,3121,841,2283,15178272,782,1951,1154,1917,1296,2178,2348,8254348,15682657,2161]
set_option maxHeartbeats 0 in
lemma Znp : Zd Zg Zfu := capStepP Zno (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 352 (unW 0xebeb10bc5c11d3f024c80f16b6b0221010bc195f1d1b34f1b1bbbfd3f4d4c4c58f34f4c4d34f58fd7f0ac9df34f95febebe40df111b11b01104c1b2c1fc1f0211ba1fa1f105b111b1095febebec5c118b1b104c4ca9f1b8b01016c8b1b71a0a318b1ba4fa4f3095febeb1b8b0021e012062f62f3e0ebebec80f1b8bc3f1e0116c0aa1df11e095f99f99f00ebeb8b8b4c022f002100cb1e0cb95f0026fd40dfc1fa1f265df1b1011b1095febeb10bc5c11d3f024c80f16b6b022fc010bc1ebeb14d4d08b8b024c21ebeb10bc5c11d3f024c80f16b6b0221010bc1ebeb20bc5c25bd3f024c80fcb2020d8f22b4f2bc7cd9f7d21ef7d21ef02024d4dbc5c25b83fdf1cf4c80f7cf2021a0f22bc2bc7c3ebeb1d1dbc5c1ecd3f05a1df124cec101021d2bc1ebeb34f0011b1b11b1becd3f004cec0e0d7f2e0ec0 39))) (by decide +kernel)
def Zfv : List Zj := Zo Zf 512 9 (unB 67 0x802031c04808068011400605090100d4350080c0a120201a854010181424040350052a03028480806a009340605090100d002008c40a120201a00401070142404034008540101814e40680103c061f029c80d0000100406133901a0040101814267203403404010181408e380880802030381065011040040605020ca 15)
def Znq : List Nat := [3641,3624,1887,3441,2178,15178272,2088,3313,1917,1951,1243,776,1934,8254348,15682657,2161]
set_option maxHeartbeats 0 in
lemma Znr : Zd Zg Zfv := capStepP Znq (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 365 (unW 0xebeb01c1229f026af02208d008d0e0ad1c4af8db7fb7f1c022f00a0f1008d1e0ad1c008d26f7b7b1c6dfdf6b0ad26f5cd3f7b1c22f4c1df09ad26f7b1c6cbdf6b05cadf26f7b7b1c6b7df6b0e801efebeb7bf57b1c4d222f1021bbe7df157f1b0101b7b8d221b60fad1cf4f1b8debebf50df5ec2a9f1c2838df50cd221bd50001ff1b0501b6b6b6c23bcd1df2243f221b42f921dfad1cf4f1b6bebeb110d3fd3f1d3fd3f011b1b4da9f011b16f16f88d1b16f42f305cf1adad1b8dcafcaf4da8f00f4d1be7df00fc1f000fa8f04d04d827dfadad00f0ad8debeb100e102110e2f126af2008d0106af203002b01ad030f008d0ebeb0100e2f0e2f22100e2f0e2f008d0e080ad1e08debeb17b7b0bc5c11d3f01c1c280f97f16b6b028db3f21010bc16cadfad8debeb34f0021b1b5bec00ecd7f052f52f0d8f20d7f52f0ec0ad52f8d21ef8d21ef0e058f0020e1bec1cfecb0adf1b7cf0034f01ca1df00ec0ec0ad0 45))) (by decide +kernel)
def Zfw : List Zj := Zo Zf 512 9 (unB 70 0x40f0080c0e130201a103c02031684c0806842a0080c0a130201a10d4020302b94080680020080c88220201af008020308088080680020080cdc220201a1004061003888080680020080c38220201a10a8020302888080684012700c0a220201a10052a0302b90080684012680c0a8d0201a00080296018480806840f0080c0e120201a 15)
def Zns : List Nat := [3901,847,2438,3754,8254348,1917,776,1296,1154,3121,1168,15682657,1243,15178272,3583,2153]
set_option maxHeartbeats 0 in
lemma Znt : Zd Zg Zfw := capStepP Zns (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 218 (unW 0xb7f00f6c02b1fd8f28f085f52f0b7f00f6c12b1fea0001ff28f285f52f930001ff26f6c093e6dfd60001ff0964fa2f3c26f064fd3f0ebeb20904c22f10750a2f5d0062f62f03cfb004af95f3c26fbeadfb8fe2f84f4cacf62febeb5d129f029f129f029f4cc1fc1f0c1fc1f0a2f29fb3f062f62f03c6b5df0cb4af95f3c26f5c20d1f838df88f0f55df3bb4febeb20204c22f506af20a2f5d0062f62f03cfb0cb4af95f3c26f029fd1fc4f0a2f62f3c26f16adf29f0d1f6cfb1df0b0f3b62f3c26f064f05cadf3c26f064f0e801ef3c1ead21ef5d4c0e22f122f22f91c1fc1f1c1fc1f1a2f5da1fa1f0838df03cfb095f22f4af3cb7f00f2b1f28f0052f0 32))) (by decide +kernel)
def Zfx : List Zj := Zo Zf 512 9 (unB 72 0x22800c0a1b0201a00300080c0a1b0201a006f0080c0a1b0201a00020085c06e60201a000d0100406130201a00080100406130201a3c020780406130201aa4020780406130201a10020780406130201a00021500406130201a00020089006130201a00020085c06130201a00020080c20130201a00020780c3e130201a00020080c3e130201a 15)
def Znu : List Nat := [3121,1881,1887,3624,2178,8254348,3323,1951,1219,3313,1917,3441,15682657,782,15178272,776]
set_option maxHeartbeats 0 in
lemma Znv : Zd Zg Zfx := capStepP Znu (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 397 (unW 0xb7fb7fec80f1b1bc3f004d1b1c57f057f097f197f16c1b0710042f01ba811efa811ef00cd21efcd21efec7b80f0e1b7b04d1b1c57f097f46c7b1b074042f0eaadf06701ef1b99f99f08f01efbd21efbd21efec80f1b1b04d1b1c57f47f97f46c1b0fb0001ff4042f006701ef1b99f99f08f01efebeb16c16c15d05d8bb3f3e7df19e2f143f103ba1f110b3febeb10bc5c11cb11c1c980f64f85f16b6b02cb2189f10bc1cbebeb1db2021220001ff2528bcb29264fe2fb0f1021cbff0001ff0e24e0001ff2073fa21dfcb3b7f0d8f16adf1dbc8b8b00fc3fe2f6b03c0b7f1db1b0001ff1dbc8b8b00fc3fe2f6b23ce40001ffb7f1cd2db220001ff00fb0f2c02df3e40001ffebeb11018b18b8b11d1f560001ff964fe2f6c3b085fc5f42f3013ebeb34f10bc8b1dcb18b8b0bc64f730df0e2fbc0e0cb047f7b07b00cbebeb16c16c15d05d8bb3f64f19e2f15f6df103ba1f110b3febebec5c118b110564fe2f8b84f1596c8b286f13b0ec1df42f18b3a4fa4f30cafcaf5da8f00f1dbe7df00f64f5d15d00fa8f1d5b7b17b827df00f1ebeb1d0001ff05dcb100f011010cb105db3fcb0e07b07b6cadfcb00 54))) (by decide +kernel)
def Zfy : List Zj := Zo Zf 512 9 (unB 67 0x100406101c0140806a078040657028100d0020780438050201a81e01018700a0403518802030e0140806801004201c028100d0020080c7c050201a0040101a400a04034008020374014080680100406e7028100d0020080d1e050201a01a020080d60040342d00401019580806a009a006052b0100d40f0080c0e1b0201a 15)
def Znw : List Nat := [3901,847,1296,1674,3608,8254348,2088,3313,3583,2178,3884,3441,3121,1917,15178272,15682672]
set_option maxHeartbeats 0 in
lemma Znx : Zd Zg Zfy := capStepP Znw (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 328 (unW 0x9dbbf5c8b1bb1f5dd2f8b1bd50001ff016adf29f0c1b8b00ca0c62f1b4b0001ff62f0cb1f9d00f00b1f0900a501ef0dd21efdd21efe5f8b00f0a8f0c7f008b0085f03c6cadf1e03c8d9da8fb1f222f0e09d00222f0e09d9dec6b1dfe7f221b8b1b1b7b0501ba9f25af501b21b8b6c50bdf528b1b242f3cfbc21df6cadff4f1b3c8d9d9d1b130001ff7b882117b07ba9f0e0c1b82896b243f129298402df2242f3cfb600001fff4f0b03c6b3d21ef3d21ef9d9d1b7b0e00b130c0c0e082e00b1e0c121ef8d3d21ef3d21ef9d9d1b7b1e090b00c0c4af4af0e0800fb00b04afc121ef8d9d9d8b7b90b6e06b6b803cfb000b3c3c03c3c8d9d9d8b7b2100b0e06b9df0e06b6b80c9f0e00b1e0c9f8d9d9d17b7b1bc5c117b190c0c16b6b0e21f00001ff133cfb13c8d6921ef6921ef7b7b1bc22f22fb8f7b0e0c16b3eadf295f13cfb10c3c8d9d7b117b107bc10df9d00f20c5b98b085f612df0 43))) (by decide +kernel)
def Zfz : List Zj := Zo Zf 512 9 (unB 70 0x10020780c3e050201a000856030f814080680023880c3e050201a000896030f8140806b0020080c3e050201a10ac02030381408068401018c40e050201a6804061003814080680020080d28050201a000802032a0140806840f0080c2c050201a103c020316814080680020080c3a050201a103c02030e81408068401018412e050201a 15)
def Zny : List Nat := [3121,2048,4014,847,1951,8254348,1917,2161,1296,3453,3437,15178272,2088,1414,2438,15682657]
set_option maxHeartbeats 0 in
lemma Znz : Zd Zg Zfz := capStepP Zny (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 304 (unW 0xcaf4d504cb0f00fa2f912df00e21ef0e21efcafcaf1b01b14c0c0ca8fc1fb1fa2f6b70fdf6ba1fb1f4b6b11b14af8dfd21effd21efbc21efbc21ef1b10ecbdf0c0cc1f0a2fa2f61f6bb3f6ba1f57f06b004af8d1921ef1921efbe7df064f4c1c1fc1f0a2f0be7df6ba1f57f06b0095f8d26fd80df0bebdf10bc4c5af16ba2fa1f3cebb7f1b02b1f6b1df09b1f8b62f52f026f050df1b2021b2091b62f52fed21efe7f5c80f7ebdf5c80f5c7e1df52febeb01b1e01200c00c0c28080c0c07cf2062f8b062f62f0800c00c00b04af0c8debeb22010102221f8289b0f226bb3f6b96b6b826bd21df0b095f8db7fec12b1ff10001ff90c010b1f8b612df0b7f00b1f0091d8b01052f0ebeb1d8b212e020e02808920262f8b00808052f0e00b0e08db7fb1f0021d8b010052f026f5c8b1b3b01b8b00ca0c8b1b3b62fb4f0ca4f 40))) (by decide +kernel)
def ZfA : List Zj := Zo Zf 512 9 (unB 71 0xfc0203080140806910f0040610028100d1a1e0080c20050201a005c01018400a040340060020308014080691040040610028100d1a080080c20050201a006001018400a0403401bc0203080140806ae010040610028100d30020080c20050201a080266018400a04034100440030801408068001004206e028100d00020080dd2050201a 15)
def ZnA : List Nat := [3121,3313,3884,3441,1154,8254348,782,2178,3551,4031,772,15682672,1917,776,15682657,2373]
set_option maxHeartbeats 0 in
lemma ZnB : Zd Zg ZfA := capStepP ZnA (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 227 (unW 0x3e21ef3e21efec1057edf180f714b4b1fb180f6b21ef5bbf8b58f16adf5d6b7a9f3cab21ef55cb8f6b7a9f3c9b9bec108b59aa0001ff53b1d1df3cfbf21df02c21ef2c21efec18bbebdfbc1c518b596b2af1df53b4b3cfbe21dfbebdfbc1c9babbf34f07cfe50001ff3a0001ffec0821efa4d5c21fb0fe50001ff3a0001ff32e21ef2e21efec108b4474aa3eaadf301e21ef1e21efec147f6aadf4474aa3fb306b21efe2f073c3c6b21ef18b1c1c22f21f6b2b0001ff3c3c6b21efbbf500fe2f84f450001ff003b0001ff3c9bbbfa8b8be40001ff4d16f002f1df4d39b9bec1cb118b010cb1c15af10cbc1f8b50bdf1b3fcb8b4b3cfb16cadfcbf4f1cac0001ff19b9bcb10190cbc1fc1f09b3fa1fa1f184b3cfb1f4f0b0 35))) (by decide +kernel)
def ZfB : List Zj := Zo Zf 512 9 (unB 71 0x81e010701408068006804060e028100d22080080c1c050201a341001018380a04035c80802030701408069101004060e028100d46020080c1c050201a340401018380a04034103c02030701408068223804060e028100d04011000c1c050201a080224018380a0403400080203358140806800100406ea028100d00022800c20050201a 15)
def ZnC : List Nat := [3901,1296,3313,3624,2438,15682672,772,1479,3121,3088,841,782,15682657,15178272,3096,1243]
set_option maxHeartbeats 0 in
lemma ZnD : Zd Zg ZfB := capStepP ZnC (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 290 (unW 0xaf060df21dd3fd3f18f00f054c7950001ff264f838df6bfe2f6b3b18f1d18f240001ff85f1c0001ff4e0001ff18f42f3cf4f2d0001ff4b031df03c6b2c2ce60df55c05fbc5c3f5bc80f6b4b5eadf14b950001ff54bbc622df54b42f5b5b6aadf47fbc3c6b2cd60dfabbf205db8f07cf69f450001ff522df2cc60dfa4d4c21fb0f69f450001ff422df0bf2cb60df2005f6df1322dfa2ca60df34f20a05db8f0a43f1222dfa2c960df4d221fb0f43f1122dfa2c860df214c21f6b6b11022dfa3c2c760df50050a5f6df1f12dfa2c660df18f5b5c30001ffa43f1e12dfa2c560dfbbfa5cf2f65f0f40001ff4d16f04c0b0f4da43f550001ffd12df4da2c460df34f5c1de10001ff01d16f04c06b4d6b43f1c12df7b3c2c2c6d3305f305f005f1104c26b9df6b9df09362f62fa8a05f13f4f0b08111ef2c2c480df3347f47f047f1104c0c0c0fc09a7fa7fa8fc47f3c30b095f3c1efb21ef0e104c0c0101002df1a0a42f8e8df1308e8df 46))) (by decide +kernel)
def ZfC : List Zj := Zo Zf 512 9 (unB 71 0xf008020318814080688010040631028100d00020080c62050201a001a02009100a04034880802032201408068d010040644028100d30020080c88050201a081e01019100a0403413ac0203220140806ae010040677028100d00020080cee050201a001a08008380a04034008c04010701408068006808020e028100d1002078041c050201a 15)
def ZnE : List Nat := [3901,3754,1296,3313,15682672,1349,2438,782,772,1917,1691,3583,3441,3096,15682657,15178272]
set_option maxHeartbeats 0 in
lemma ZnF : Zd Zg ZfC := capStepP ZnE (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 263 (unW 0x2c77b505b8f06ba1fad2c250df1e7f0a0c1fb0f11b22df091dfad2c2c150df0e101106c0c0c2c1fc1f091a1fa1f184b1f4fad0badad02c2c8b0bc1cb08b221fcb8b6b6b0e7fcb28b020531dfcb2c2c58f8b55d15ec5d522f00ad2c2c0e16b0ad2c2c28b522f21f6bad2c2c00f1d522f0e0ad2c2c8b0e0522f0e0ad2c77b7b257b0c0c062f2c2c750df528b01106c0c0c8b05098b62f62f3b84b431dff4fad0b086f360df225ccb61f20c6bfcb22140001ffcba22df22f4f26aadf2331dfadadcb286f260df228bcb20c14f8b43f43f3bcb43f43f2f4f26aadf231dfadadcb43f86f160df25c21cb220c6bfcb26b26b2140001ffcb922df22f4f26aadf131dfadadcb6b070df22010001ff00f2b0fb1f822dff81dfad 35))) (by decide +kernel)
def ZfD : List Zj := Zo Zf 512 9 (unB 70 0x200bb006050201a0034020c018140806a2020083006050201a6808020c018140806840f0083006050201a10ac020c01814080680230093806050201a0034024e01814080680024c1cc06050201a00081e73018140806800200a4406050201a4008020336814080680020080cda050201a0034040118814080680020085c62050201a 15)
def ZnG : List Nat := [3641,1881,3754,2308,15710882,3323,1284,1887,1917,772,1296,1951,3121,2178,782,15682657]
set_option maxHeartbeats 0 in
lemma ZnH : Zd Zg ZfD := capStepP ZnG (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 365 (unW 0xebeb2c2c0110814c6c0c097cf14b1814ba1f5cf10b06cf6cf2c2cec4bbc0e5c50c4b80fbebdf14b14b15c55cac0001ffe60001ff4b542f5bfb5bbc5c434e21ef2c34f0a0ec5d0cb8f01a940001ffec5d8b0001ffa26f2c1a215c24c21f1a940001ff150bdf7a2cb7f2cec0a000f18f3b01ab1f65fdf3d0001ffaebb7f2cec1a4b0ce20001ff1ab1fea0001ffa4721ef4721ef2c2cec5c8b6c0c1e2f1b0fb0f5c3bb0f42f1fb15c6cf6cf2c2cecbc0e5c16c0c180fb0cdf16bff1df14b6b6b5c4b6b42f1fb1bc5cba21efba21ef2c2c5d7b8bb3fb3f7b4c5d15d3e7dfe2fe4bdfb1feafeafa8f0a1f5cf0fbb3f2c2ca821efa821ef2c2c5d1d8ba8fa8f04c5d15d64fe2f100b1f5f6df0a8f0a1f5cf00a8febebc7f32c2c0110b034c0c09a2fa86ba6b1430b030399f8111ef26f2ca40df120a04c3eadfb0f11a2fc22df191dfebeb2c2c69f0e101104c0c209a2f116b16b6b84b6bfb1f4f0b06ba921efa921ef7115c5c15ccb24c5c0c97f16ba2fa2fe7fcb26bf4f15cfb1cb5721ef5721efe8f0e18bb3f4c0c2e2f184ba1ffb1f4fb3f 51))) (by decide +kernel)
def ZfE : List Zj := Zo Zf 512 9 (unB 71 0x802b501814080680010048403028100d000200bc006050201a0004013500c0a04034000802ef0181408068801004b203028100d042b008a006050201a001a013d00c0a04034400802580181408068001004d803028100d000200bb806050201a00040f4b00c0a040357008021701814080698010042e03028100d000200bb406050201a 15)
def ZnI : List Nat := [3121,4014,841,847,2178,3583,8254348,2161,1917,1951,1688,1296,772,15710882,15682657,1243]
set_option maxHeartbeats 0 in
lemma ZnJ : Zd Zg ZfE := capStepP ZnI (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 333 (unW 0xebeb7b16c06c10b3f109143f197f3b10b0b3febeb7b7bbc16c06c106c16cb3f16c09b3fb0f121f16b6b86b6b97f21fbc10b0b3febeb7b16c16c00b3f0c1f09101143f085f000b0b3f0cebeb1d111e0c1f09101108085f6df085f000b000cebeb3d21ef3d21ef7b1e09100ec1f0022f10a2f086b000b00c26f4d102521f3eadfb0f1a2f97f1b0001ff3ebb7f05505b1f06cf6cfec7bbc0e5c10180f5c6b6b6c050001ff121f6b6b5c21f42f11a4fbc5c26f0152503eadf222fb0f1a2fa2f232df0ebebd30df57b01100511f105095a2f62f62f3b86b3d1df631df0b00cebeb3d21ef3d21ef7b1e0910c1fc1f00cba2f086b000b0cafcaf7b1d0e00f0e01c1f1d00f100fa2f7b0b1f6b6ba8f07b07b000f0c26f7b7b14bdb1df4c4c62f3b43f3c26f7bbc104b4c13b5f6df3cebeb7b06c16c10814cc1fc1f090e162f62f3b10b062f 41))) (by decide +kernel)
def ZfF : List Zj := Zo Zf 512 9 (unB 71 0x440468018140806800103cd003028100d00110119806050201a3404013300c0a04034c00802f101814080680088204003028100d00390108006050201a0022021000c0a0403440081e20018140806800103c4003028100d1a080088006050201a8c04011000c0a04034680802200181408068d040044803028100d30020089006050201a 15)
def ZnK : List Nat := [3901,3313,3583,3441,15682672,776,1284,782,3884,2088,2178,1691,2129,1219,15682657,15178272]
set_option maxHeartbeats 0 in
lemma ZnL : Zd Zg ZfF := capStepP ZnK (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 244 (unW 0x2c2c05f011b05f1b5d05f5d0d7f00bbf5d0ad2c2c1bc05f1dbc0e00f0bc11d00fbc01d85f047f0e0adad00f2c2c05f01d1b34f1b5d005f5d034fd7f07b07b34f5dad2c1d34f1005fbc5c730df6b07b2c205f05fbc8b8b1cc3f1c6b2c2c021b58f1b5d58f34f034f0740001ffa32df005cf058f058f5d0ad02c2c021b58f1b058feafeafb69dfeafeaf05cf00adeaf2c2c0021b58f1b5d058f5d00d7f05cf058f5d0ad2c228b1df00f2b0f932df0ad2c2c2bc01dbc8b00f00bc70b1df01d8bbc001d85f047f5cf0e0adad02c0258f25cb0f27bc7c2c258f21c032c258f102bc5c1c0032c01d5c7cf1732dfbc2c64f58f8b8b1cc3f1c6b 31))) (by decide +kernel)
def ZfG : List Zj := Zo Zf 512 9 (unB 70 0x21a80406050201a00092601018140806840f4980406050201a40084c0101814080680021300406050201a103c4c01018140806800d1500406050201a4008e20101814080680027980406050201a0034f60101814080690022580406050201a0009e401018140806b0022080406050201a6808e001018140806805a011a006050201a 15)
def ZnM : List Nat := [3121,3441,3453,4014,2178,15682672,847,1219,3313,812,1296,1951,2218,1284,15682657,15178272]
set_option maxHeartbeats 0 in
lemma ZnN : Zd Zg ZfG := capStepP ZnM (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 304 (unW 0x2c2c1105f0010e00c0cd3f06b6b8d3f047f0b2e08d2c2c9105f008b08b8b00109d8f0e08b06b6b8b1f8b047f0b3c3c1e08d2c1d8b00f4b1df11d06b03c2c81b1b0cb0f88b342df291df02c2c8816f15b105b1b01b1ba1ba9f090c0c1d0c8bb0f16c4816f816f43f18bad0001ffbe0001ff16f42f0b06c0001ff05cf400001ff1b32c5b0018f00f3b1df0cb0f16f0b1f8b142df381df02c2c105f5c5c15ca9f80f0c0c5c6b6b6c5be7f5b42f147f15c8d2c1e01b0c0cb0f857faf0001ff002c2c1005f90110091c1f16b6b821f47f0b01018d2c2c105f1080f0c0c6b6b6c21f21f42f147f18d2c1c4f209b1df229fb0f857fc32df002c2c9105f008b4e06b6b8047f0b3c3c008d2c1005f8b8bcb96beaf62f3c871df2c1025ccb0b32df032c2c05f1d00f00fbbf5d1bbf1d0c125d2147f5d18d 39))) (by decide +kernel)
def ZfH : List Zj := Zo Zf 512 9 (unB 72 0x27b80406050201a00027b00406050201a00027a80406050201a00021e00406050201aa4020780406050201a5c020780406050201a30020780406050201a043c0780406050201a10022380406050201a3c021580406050201a10021580406050201a00027a00406050201a10022a80406050201a00022a80406050201a10021a80406050201a 15)
def ZnO : List Nat := [3901,3754,3441,15682672,3313,3583,2178,1349,782,776,1917,3121,15682657,15178272,1691,2308]
set_option maxHeartbeats 0 in
lemma ZnP : Zd Zg ZfH := capStepP ZnO (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 269 (unW 0x2c2c1010197f01c1c9d3f16b6b897f21f0b010197f2c2c11008bb3f01c1c08b85f00b1e0b3f2c2c11001b3f6c01c1c0b3f006b6b885f00b1e0b3f2c2c815b105b1b01b1ba1b098b116f11b942df3b3b42f0b03b0831df1b42c100c0001ff1dbc8b8b00f1c3f96b2f30001ff2c1db71d1d8b8b00f9002c10fb0001ff1dbc8b8b00f1c1c96b2581df2c5b016f018f00f3b16fb1f842df0340001ff2c016f01c1df0e1bb0f8b1f742dfd40001ff02c011fdb8b1b1bb8f96b02c016f00c1df0e1bb0f8b1f642df850001ff02c2c117b07b7b0e2f7b07b091064fd3f06b6b8b1f85f00b0e0fb002c116f2bb1df1cb0f8542df002c2c11008b001c1c08b080885f00b2e02c116f2ab1df1c7cf8442df00 34))) (by decide +kernel)
def ZfI : List Zj := Zo Zf 512 9 (unB 64 0x3f0400406050201a2e0400406050201a180400406050201afe0100406050201afd0100406050201afc0100406050201afb0100406050201a920100406050201afa0100406050201af90100406050201a3f0100406050201af80100406050201a460100406050201a860100406050201a360100406050201a 15)
def ZnQ : List Nat := [3121,3441,3754,2413,1887,15682657,1349,1917,776,1951,3313,2218,2178,772,782,15178272]
set_option maxHeartbeats 0 in
lemma ZnR : Zd Zg ZfI := capStepP ZnQ (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 436 (unW 0x7d21ef7d21ef2c2c808002583fdf1cf80fb0f0801cd0073f080f080f006e21ef6e21ef2c2c80807b58f00258b7b1cf0b0adfb0f085d05d3bb42df0073f3c0e0fb005e21ef5e21ef2c2c8982bc28bcb1df258b1cf0e1c9221fb0f2823ba42df2273f3cbc2bc500001ff1c2ebeb2c2c17b7b07b7bbce2fe2f1e2f7b091980f64f16b6b825d20b010bcfb1ebeb2c2c07b7b07b7b00e1e2f7b0080f57f0805d00b0e080ffb0ebeb2c2c00118b1e00b1e0a1febeb2c2c0e00e18b0080f08000b0e080f0ebeb2c2c17b7b0b7b7bbc8b8b18b7b01c1c980f4d16b6b824d20b010bc5d1ebeb2c2c10bc1010bebdf11d3f01c1c91c1c80f1c1f16b6b8220b010bc11cebeb2c2c0e00e1d3f0080f06b6b80e00b0e080f06bebeb2c2c0e00e1d3f0080f08000b0e080f0ebeb2c2c1e07b158b7b003e7dfeaf05d00b0e0fb00ebeb2c2c1e034f0015cf0001ff8b5d0e057f0805d00b1e05d0ebeb2c2c1010208b8b01c1c91c221f20b02071cebeb2c2c10bc1020e7f25d3f01c1c91c1c2221f26b6b8220b020bca31df1c 49))) (by decide +kernel)
def ZfJ : List Zj := Zo Zf 512 9 (unB 67 0x401018b4080680103c0203168100d00001004061d0201a0040f0080c3a040340080203038740806a0780406070e8100d401018400e380201a0040f0081c380403503c0203038700806a3100406070e0100d002008400e1c0201a00401018e03804034008020303a1c0806806808a003028100d05a0400406050201a 15)
def ZnS : List Nat := [3121,3088,1674,847,8254348,3441,2153,2243,1951,3624,1503,776,15178272,877,15682657,2161]
set_option maxHeartbeats 0 in
lemma ZnT : Zd Zg ZfJ := capStepP ZnS (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 368 (unW 0xebeb202140001ff5b0223b03b2d02df20b4f003b6af0200041df05bcb03b0052f0ebeb211fd3f00f05b3b6af5b2e30001ffc02df3b6af5b0b4fa5fdf5b85f5bc30001ff5b05b5b052febeb202140001ff5b0225b05b2b02df20b4f005b6af0926af0200f31df05bcb0f20df0052f0ebeb2a0fd3f00f05bf30001ffa02df5b6af5b0b4fa5fdf5b85f0e5be30001ff5b05b5b052febeb020e00e21e02b4f008080cb1e052fb7f00f0c7f00a5fdf004e21ef5c29f20d1f1bb40001ff0b4ff55df0c0001ffb4fa4febebe5f1c0240001ff0d3f0cb0001ff00b4fa5fdf085fcb0cb001c052fb7fa8f222f1e0b7f02222f1e0ebeb540001ff1c25af4b0e7f221b04b02b4f602df4b2f55df21b7a4fcb1c1b52febeb02005f1c22f5b0229f026af022b4fb4f0e0b4fb4f1e0cb1c4af52febeb80fd7f5bd7f02b4f29298d31df1b8111ef8111effc052fb7fb7f17b7b0bc5c1184fdfcb01c1c60f80f4d97fcb16b6b0a2fa2f7c8db3f6b6bcb7c6b1010bc184fdfcb8d8d21ef8d21ef828221cf264fb0f7cf28b0f21b0ff42df22b0f61f261f25bcbb0f3 51))) (by decide +kernel)
def ZfK : List Zj := Zo Zf 512 9 (unB 70 0x20096406070201a000802580181c080680020080c62070201a003404010801c0806800d0080c20070201a880802030801c08069a020080c20070201a103c02030801c0806842b0080c20070201a00081e030f81c080680020080c0e940201a00080203039500806840f0080c0e270201a119c02030389c080684012100c0e270201a 15)
def ZnU : List Nat := [3901,3884,1883,776,7189132,2048,2161,3121,1917,3453,1361,15710882,772,15682657,778,1158]
set_option maxHeartbeats 0 in
lemma ZnV : Zd Zg ZfK := capStepP ZnU (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 298 (unW 0xebeb205b072f97f21f02261f761f3b85870cdf53c5bfc097f3cebeb272f00838df00c1f06af5022f5061f232df61f0808838df03c1e04af3cebeb650df4b25b0a5b04c2c1fc1f0261fb22df61f4b53b83c5bf4ffc03cfa21effa21ef8b57edf5ccb24c4ce7f5c72fcb8b2e7f2e7f5cb3f72fb3ff4f26aadf3c3c5c241dfcb3c2621ef2621efec57edf5cbc61fe7f5c4b80f61f4be7f5c55c8af4b4b42f5b5b6aadf5cbc3c4e21efbbf8b57edfb8f07af8afa3c26f4c21fa7af23e0001ffa3cb7fec57edf00f1db8fe10001ff061fa18f3d0001ffaebb7fec5c8b4bb8fe20001ff61f490001ffacafcafa8f00f1d4c5b00fa8fc1fb1f61f761f000fa8f0a8f1d3c0827df00f03cebeb0e0cb2cb1e05b2720d7f8b0083c04af003cebeb2cb2221fcb205b021fcb0cb712df22b3f298283c141dfcb1cfc03cb7fec00fc3f25b21d8be3f011f07e21efecc3f0e3f11f026f80fc3f2e3f0412df 43))) (by decide +kernel)
def ZfL : List Zj := Zo Zf 512 9 (unB 69 0xd804010181c0806805c020080c0e040340180100406070201a0010ac0203038100d00086a010181c080680042a0080c0e0403440f1500406070201a00119c0203038100d0008c4010181c08068004710080c0e040340022580406070201a0088084803038100d680802240181c08068004012100c0e04034002009a806070201a 15)
def ZnW : List Nat := [3121,3453,1887,3884,1361,8254348,2048,1917,1691,776,1223,2088,782,15682672,1243,3441]
set_option maxHeartbeats 0 in
lemma ZnX : Zd Zg ZfL := capStepP ZnW (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 371 (unW 0x9b9b9d9d20bc2020e7f24b0225d25d21f2828c42df22b3f2fc020bc541df1c9b9b9d9d0e024b600001ff0e05d08723e09b9b9d9d20bc204b0225d25d1252f28a42df0e2fc0bc441df1c9b9b9d9d072f72f01b1b4b1b1b4b02b1f500001ff61fdb61f3b8d7f5bfc05b04b5b1b9b9b9d9d272f0072f0e0b1f061f84f61f0808d3f4e09b9b9d9d5b5b05b0a1b61f02b1fe5f61f72f61f942df72f3b816f42ffc0341df1bcb21ef9d5b1d00f500001ff61f16f842df981df9b9b9d9d0e05b4b1e077008d7f4e09b9b9d9d272f1d1e06af5b029f00c1f61f761f08081d4e01c9b9b9d9d0e05b4b1e061f761f08b011ef4e09b9b9d9d272f28f1e06af5b029f00c1f61f11f61f052f0828f4e01c9b9b8e21ef8e21ef1d1b34fbbf5d034fbbf5d4d34f234f58fd7f0d7f07b07bac9df34f5dcb21ef9d1d34f5c0e3f11f07b9b9b9d9d205b072fb3f21f5d0227721f3b821f8b3f21f5bfc0b3f9b9b9d9d1d272f05d05d00f05d0c1f5d06af5b022f5b061f432df61f1d080805d1e04af 48))) (by decide +kernel)
def ZfM : List Zj := Zo Zf 512 9 (unB 69 0x7804012c80c0806802202008a0060403400d0100450030201a00103c0228018100d000856011400c0806803c020096006040340020085418030201a001004500c018100d4008022f0183808068004011780c1c040340020085406100201a0068045003080100d016804010181c0806807e020080c0e040340460100406070201a 15)
def ZnY : List Nat := [3121,3754,841,847,8254348,1951,3441,2161,3583,2438,772,1168,1917,15710882,15682672,3088]
set_option maxHeartbeats 0 in
lemma ZnZ : Zd Zg ZfM := capStepP ZnY (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 393 (unW 0x3721ef3721ef1c0e7bc3f1c21f1cb8f0b8f01c21f1cb8f1b8f5af21fa2fa2f3eadf15af3c3c0cc3f105af9d9d589df1e0118b00a2fa2f4e00c9d9d17b7b07b7bc3f01c1c515c115af21f10a2fa2f21f21f5affc010c3f10c5af9d9d111d0d1f101d8b00f008ba2f1e0b1f06dfdf3e00c09d9d0110550118ba2f10b1fdbfc010110c9d9dc1f7b7b9d1df011022f01e2f00a2f06dfdf3c3c0c0e09d9d7b04b3b04b3b04b3b4b3b4b3b4b42f941df0cfc03b4b9d9d7b0110e03b54b8b054114b952df14f3b51542f841df0cfc044570df9d4d14f600001ff0b0f152df14f14fa2f591df470df59d9d7b5c7584f50055a00001ff0a2f4be3f54b43f54b452df54b042f741df0cf4ffc0e27df9d9d7b5c72f4b8b4b200001ff072fb4f8b5952df4b3b042f641df0cf4fa4fa4ffc052f6cf6cf7b1c57edf5cbebdf5cc3f4be7f5c352df14b42f110c6aadf5ca4fc3f9d9d1d1dbc8bcb0100001ff22cb2828722b4fcb2cbfc0205bcb0c52f9d9d07b7b07b7b024b4b0080fcbb4fb4f08cf0001ff20b4f2e080f00c52f9d9d1e034f0024b500001ff0e0cbb4fb4f08d42df20b4f4e00c52f 53))) (by decide +kernel)
def ZfN : List Zj := Zo Zf 512 9 (unB 61 0x80217018580a0684010187c2c0503480100406970281a400802031c0140d0802030b3fc0a0690020080cae0503420080c2c3e0281a400802030394c0d2004010181c360690020080c0e2203420083006051101a1004180302a200d2004010181c240684010600c0a120358010048a030201a 15)
def Zoa : List Nat := [3901,3624,2178,2218,3313,15682657,776,782,3121,1479,1503,16642956,1361,2503,15682672,1887]
set_option maxHeartbeats 0 in
lemma Zob : Zd Zg ZfN := capStepP Zoa (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 457 (unW 0x9b9bec16c16c14d04d80f86c191943f121093ba1f3c110e80df09b9b5d5dec80f1b00f0180f180f06c4d1b1007b1bc1fc1f0e03c7b07bf4f009b9beaf0e01b1b520e0b0f0e011b1e028080e03c004af9b9b0e01b1b0e1df25d0e010e029f00280803c5d004af1e9bec4d80f4d06ceaf021b21bab2001004d00ab0e03c5cf0a7f004d243f252949b0f1208cb4c94c2ab82823c151df01c1e9beccbcb80f1bb50001ff1b6b6b6c243f12ab2211d11d021bcb402df22ab2093c7f4f1b6b40b4f4d4d52f252f1b1b5252f92cb8214f014f2d9f52f252f3cf41df72f04d21b1b5292cb9011efc4f57f078bdf332df97f2273f3ce41df72f0e07b1b1b527b007bcb20e8f2005d0001ff003cfb0e056f56fec7b6c5d57b1b260001ff29f10e3b71f5f1df3b13b3b13b3cfb74af4356f56fec6b6b6c4d4b4d5a1f1b4c52f3b3b14f113b13b3cc41df6b434d2210001ff2528b8b9221cb252f2988f0e228fc32df64f023cb41df8b1c72f056f56fec6c4d58b8b3b4c3b3b22f13b71f4f1df3b164f164f0e3b3ca41df8b1c439e21ef9e21efc1f6d9dfc3f4c14c4cc3f17b17b5af22f22f05af5afc3f22f22f122f5af21f6b21fc3f1838df22f4af3c6c5df3c3cc3f11c6b7df22f3c 57))) (by decide +kernel)
def ZfO : List Zj := Zo Zf 512 9 (unB 69 0x34020c018400a068004010600c3e050340110400406070281a0068200203038140d40081e010181c0a068004010600c0e050350020080c1c070281a001004060e038140d00440401018580a06801a020080c2c050340080100406160281a00103c02030b0140d000a0001018580a068004410080c2c0503400200ad406160281a 15)
def Zoc : List Nat := [3121,3886,2178,1887,15710882,841,2283,1951,2161,3313,772,1296,3608,2503,8254348,15682657]
set_option maxHeartbeats 0 in
lemma Zod : Zd Zg ZfO := capStepP Zoc (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 444 (unW 0x6cf6cfec7b6b6b6c8d57edf5ce7f5c114bbebdf5c352df150e18d6aadf5ca4fa4f4139f39ff80df1ec7b6c7b8d100f11ef1df1e154c4d4bc1fc1f13b7b17b8d138d21ef8d21ef8d8d88d08d2ec8b7cf20200cb02020e023e07d21ef7d21ef82827b4d4d8d5c2583fdfb0f1e21cb1e221f276bdf21fb6bdf0e2651dfcb321f2b7fdb28d6d83fdf00f1b0f2b1f8b52f021d838df8b8d0ebebec7b86c8d71f8b53b6c16c11e1df3b949150bdf5214f3b14f3b3b52f3b914f3b551df8d434ba26f770df4d43f285b0f038f5202791dfebeb670df5ec7b5c2571f8858d6b6b6ca0f125238f538f55cd1df52552f59a20001fff4f8d6b4baebeb34f1011ec8b18d8d228d09b8f1021a0f10418debeb17b7b07b7b15c11d3f16b6b228dcb09c3f1297f2186f1041cb8debeb14d4d027b1528bb0f1401ab209482844c0001ff20251df0ebeb111dd3f8b00f011cd128d8db1f8b940001ff109191de2f8b612df188f10118b08debeb16c16c7b118b7beaf021097b3b1cd10fb16bebeb16c06c7b108b7b10e0eaf2e07b00971df00fb06bebeb7b16c16c108b8b18d43f12109e2f3ba1f110b3f8d 53))) (by decide +kernel)
def ZfP : List Zj := Zo Zf 512 9 (unB 69 0x882010600c0a068004010a83006050340020091418030281a001004500c018140d000802170600c0a068010010b9380605034008010056c030281a0000080301018140d002004013980c0a06800401062240605034008010042e0e0281a8010042e03070140d00080217018380a06a004010600c1c0503400200830060e0281a 15)
def Zoe : List Nat := [3643,2178,3886,841,2478,15710882,2161,3441,782,3313,3121,1243,2373,16642956,15158369,1951]
set_option maxHeartbeats 0 in
lemma Zof : Zd Zg ZfP := capStepP Zoe (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 400 (unW 0x39f39f11ec7b6b1004eaf03b111b1b17ba1f1b13b7bb4f3b62f1a00001ff13fb16b0c39f39fec7b3b6c16c16d062fcd1ee1df3b51b1b514f3b14f3b52f3b3b14f3b743a7f4b3b39f39fec7b2e1511be2f1b1c1f14f22f13b113f4f0c39f39fec7b41153b55151b411514f515a51df1e439f39fec7b1e18a1f143f3b113b3ba1f113a7f0c1b21ef1b21efa1f4db0f4b0f7cf13b8a1f36bdfb0f3eadf11cf31b0f7cf73f0c39f39fa1f4d4d007ba1f0e0b0f0e0a1f1b1b1181b62fa1f1cfc1fc1f062fa1f0a1f73f000c39f39fec07b2e0bc110e01b02fe00c039f39f6d0a1f4d04da1f0e01b1b0e18a1f36bdf4dc1fc1f0a7f00aadf4d04d00c39f39ff30df4bec4d0eaf13b81f81f4b14b4b1b1b4b154d4b4b652df4b14f3b4d951df4da7f430c7a21ef7a21ef11f870df5f6df4d4d43fde1df7b43f1b1b3b1b1b3b1b81f43f5f6df1cf1b14f49f43f3b43f73f851df1b0c7621efc70df4d5b0f43fce1df8ab39c21ef9c21ef75ec7b6b15eadf1143f5f6df43f885a1f143f5f6df5a1f16b49f43fa7f0c7621efa70df4db0f3ba10001ff3b81f152df14f891df39f39f970df5ec7b6b4b5c751b910001ff1b43f3b181f81f5115e3f4b51b3b452df553b751df6bf4f1b430c 57))) (by decide +kernel)
def ZfQ : List Zj := Zo Zf 512 9 (unB 69 0x4013c00c0a068022080085c060503400d040042e030281a0011c00217018140d400802200b80c0a0680000d0083006050340110100418030281a006808020c018140d007804010600c0a068010020083006050340000100418030281a001408020c018140d00081e010600c0a0680042b0083006050340022d80418030281a 15)
def Zog : List Nat := [3643,1881,782,3754,2438,2218,15158384,3313,1349,3581,3088,3441,3121,16642956,776,15158369]
set_option maxHeartbeats 0 in
lemma Zoh : Zd Zg ZfQ := capStepP Zog (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 457 (unW 0x56f56f104110202df11b11011b540100ab03b01c3b42f43c00161df04010c9f00824f7cf11acf5d05d113d0001ff5d61f90adf073f1a7fb10001ff5d10c9f8181a1fb0f1804facf115eadf7af11c1c61fa1f173f1a7f313c9f8bc0a1fb0f16c1e0bc8b43f006ca1f047f3ca7f0e0c9fb69df0af8610001ffb0f043f4d60821ef0821ef0e16b4b14b0e15c511c515be0001ff9c0001ff51542f18c0001ff31061df34313c9f4356f56f509df0e14be3f5d11b1b111b5d1b13b220001ff57fb52df1330001ff1443c5d1c9f56f56f2e16b6b4b88f15c11e60001ff11c1c3b220001ff1a52df1430001ff1443c3c11c9f56f56f17b7bc5f73b6b6b4ba9f18b8b5f90001ff1b1bb8f14ff0001ff14f143c3c42abdf3ce51dfc9f456f56f1d2f7b0f14011b1b5fd0001ff1b81b3b3b61fab3b04cb0001ff3b473f3cd51df0c9f56f56f114114b620001ff11b1e11b54113b952df3b3b13b42f43c11f40001ff0e414c9f4456f56f16c16c7b6beaf13b11b11b1b17ba1f1b13b3e7dfb4f3b62f42f3c1420001ff13fb16bc9f56f56f111d181f14b4b18b00f1108f1600001ff13b64f852df8b42f3c1b81df13113c9f56f56f1e14b4b11b11b1b11b1b11b13b57f752df8b42f3c1f00001ff14111bc9f56f56f16c16c57f14f0001ff14b3e7df11b1164f1b29f13b14f42f3c1b71df134d14dc9f1c 63))) (by decide +kernel)
def ZfR : List Zj := Zo Zf 512 9 (unB 60 0x80100448030381a00100418030381a801004060e0381a001004060e0381a80100406100381a20083006100381a801004061f0381a00f00802030b01a80100406070b01a00100406070b01a00400406071381a80100406071381a20080c0e161381a80100406071c01a80100406070e01a 15)
def Zoi : List Nat := [3121,1284,841,837,1887,8254348,2182,3624,1691,1296,15682657,3325,782,15682672,2088,1219]
set_option maxHeartbeats 0 in
lemma Zoj : Zd Zg ZfR := capStepP Zoi (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 480 (unW 0x34f20560001ff89f1d490001ff0a2f0a2f00a2fa2f0e073f0e09b21ef9b21efec6d72f83b6c4b3b4bdb74b5a0001ff4b3b81f4b4c3b6c72f3b030001ff3d0001ff3b93b3b602df4b42f4ba4bd61dfa3ba4b1ba3badbf70df71fb5fa0ff55df2c7f71f2e3f160001ff8881f72f4b0001ff0a2fa2f38fa0fa2fe30001ff2ab152df024b6d3b0001ffa73fc61df1b72f0dbe70dfec71f89f5ccd71fd2f524f758881f81f586f5a2f38f6c71f38fcd38f530001ff5cc0001ff38f402df542f4ba4bb61dfa4bf55dfa4ba4ba78b5e7f2450001ff8b642df0a2f72fa2f72f2ab72f023b0001ff73fa61df1ba4fa4f72f09b21ef9b21efec72f6c5c72f4b8b8b5450001ff4b4c6c0e4b952df4b3b4b42f961df1ba4fa4f4ba090df05d5d055b00f0b40001ff20e42df200a2f0a2f05dc1fc1f0e073f0e0db21efdb21ef00b8f1008babc3f0e10ab06b2a2f4c3f11016b2006c5df400861df010409b9b20227f0001ff2ab2022ab223b03b225b0001ff2073f761df3b09b9bec2080f272febf0ab06c20e02826c23b03b402df242f200661df072f0e03b02026cf2f250001ff0b0f06c20e0234ffa0001ffd7fb50001ff06a0001ff5f0001ff226b0001ff00561df072f0e08111ef8111ef73f72f020f40001ff272f22b0f20d7fc4fd7f0532df0e20461df8111ef8111ef72f09b9bec6c80f6cc3f20ab0e2d7f7d7f0412df242f6c361df8111ef8111ef72f09b9b0e0b30001ff25d1e029f00220e8f200fa0001ff0073f5d00c002d1f2522cda2f2a2f2222fab02830001ff2288f0e21de32df1d0273f261df6cadf95f72f0 74))) (by decide +kernel)
def ZfS : List Zj := Zo Zf 512 9 (unB 62 0x4010a83006068001004500c0181a0802150600c2006800882002030381a001a080080c0e06b90400802030381a4410020080c0e06a30400802030381a3410020080c0e06880103c02030381a0004700080c0e06880100440030381a 12)
def Zok : List Nat := [3121,3441,3583,776,3886,2178,15710882,782,772,1951,1349,8254348,15682672,1887,2161,2088]
set_option maxHeartbeats 0 in
lemma Zol : Zd Zg ZfS := capStepP Zok (by decide +kernel) Zt (Zn 59 546 0 (Zb Zk 361 (unW 0x5b21ef5b21efec71f72f3b6c72f3bd2fab3b6c4b3b4bdbdb4b71f4b3bdb4b3b052df4b42f4b72f4b0d0001ff721df3be5f3b0e4b5b21ef5b21efec11a9f4115a2f46c114b71f14f6b5352df2e18b516b542f411671df2e4145b21ef5b21efec6c72f6c5c72f4b8b4b8b5752df4b42f571dff4fa4fa4f4b4bce21efce21ef28227af0aa0001ff25b2ec67f5b00ce0001ff20ec20e0273f2f3f02fa0001ff00471df05b0e0be21efbe21ef2868f82790001ff25b288f25ca0fdb67f5b5b21c1cee0001ff2280f221f221f273f204f7c2fa0001ff7c5b371df7c5b7c21f29d9df57df2027b2f3f322df201e2620fa0001ff2073f271df9d9d28234f202f3f04f2b12df022022620220171df9d9d202f55df2122df28b01c1c1e2620273f071df9d9d282820288ff3f271fe7f2a12df01c1c2e2620227cf61df9d9d26ddbfbf8af25b72febf5b1d6df3f71f5b8b00f0cda0f04f07cd2b1f7e0001ff490001ff73f72f6e90001ff0820dfe61df09d9d80bc3e0bc772f3e06c6e047f9e09d9df57df20d90001ff208800560001ff6d69f542df3e0d9f073f4d04d0600 52))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zxc : List Zj := (((((ZhU ++ ZhV) ++ (ZhW ++ (ZhX ++ ZhY))) ++ ((ZhZ ++ Zia) ++ (Zib ++ (Zic ++ Zid)))) ++ (((Zfp ++ Zfq) ++ (Zfr ++ (Zfs ++ Zft))) ++ ((Zfu ++ Zfv) ++ (Zfw ++ (Zfx ++ Zfy))))) ++ ((((Zfz ++ ZfA) ++ (ZfB ++ (ZfC ++ ZfD))) ++ ((ZfE ++ ZfF) ++ (ZfG ++ (ZfH ++ ZfI)))) ++ (((ZfJ ++ ZfK) ++ (ZfL ++ (ZfM ++ ZfN))) ++ ((ZfO ++ ZfP) ++ (ZfQ ++ (ZfR ++ ZfS))))))
set_option maxRecDepth 16384 in
lemma ZZ : Zd Zg Zxc := (Za (Za (Za (Za (Za ZqC ZqE) (Za ZqG (Za ZqI ZqK))) (Za (Za ZqM ZqO) (Za ZqQ (Za ZqS ZqU)))) (Za (Za (Za Znf Znh) (Za Znj (Za Znl Znn))) (Za (Za Znp Znr) (Za Znt (Za Znv Znx))))) (Za (Za (Za (Za Znz ZnB) (Za ZnD (Za ZnF ZnH))) (Za (Za ZnJ ZnL) (Za ZnN (Za ZnP ZnR)))) (Za (Za (Za ZnT ZnV) (Za ZnX (Za ZnZ Zob))) (Za (Za Zod Zof) (Za Zoh (Za Zoj Zol))))))
def ZfT : List Zj := Zo Zf 512 10 (unB 70 0x40f0080c0a04030ea10040610028100c3a8401018143604030ea10040605090100c3a801e0100406040317288080203028100c5c9a020080c0a0403172103c0203028100c5c8401018400a040317200080203028100c4040000100406050202900080203028100c0a40020080c0a040482900080203028100c2c44010187c0a04030b1 15)
def Zom : List Nat := [1887,1296,3624,2503,3121,15710882,2348,3608,1168,1479,1503,841,8254348,15682657,1691,1917]
set_option maxHeartbeats 0 in
lemma Zon : Zd Zg ZfT := capStepP Zom (by decide +kernel) ZZ (Zn 59 597 0 (Zb Zk 763 (unW 0xbbbb84f03410f3363f007d071f3015f0033f1e010f20f1e00b2e01c01ef10e0302b4e0bbbbb5f332f53f4339cf2f07d0d9c5040433f0d20f39ce80df4a0a0d10d3595df140b40b044c7f431581df1330b40b01053a3bbbb79f00d9c9c0d017f0041fa3f0a3f039c49c33f33f23f20f92f0d80df400e6f00595df1000b40b00d1f400d2f2e0e51df43e0bbbb79f041f5041f7d0c8f00c80df415f015f033f20f92f41f2e08fadf501a7df01e7df0b50b0020831df0e0ab0e00b50b2e00231ef0231ef001f01fdc0e0dc0ac0342e033f0e020f0e00b0e017f5e07d017f017f07d0e0fc07d0e07d0bbbbd4f0039c9c532f70f0dcdc00a3fdcdcac020f20f033f33f036f20f00b0e070f0995df00fc11e0202b0e010e0bbbb30f0f53f4355fdcdc093dcdc41f3033f33f220f92f20b03039fadf995df24fc1fc0303113dfbdf1dfbdf323bbbb3410f55f63f1e093015fdcdcac33f1e010f20f66f00b3e0995df0030fc11e02b0e01ac0ac00bbbb32f53f439c60f040ddcdcac040933f0d20f9c74a0a0d39c06f06f0b0995df0e40d10d1319c39cfc4fc010a370db9c6d0b21efdb07d070e041f733f60020f092f606000b60b0b60b595df0b7e21ef5e0b0607db600b0b0e02d060b24f01fd2f08fd2f24f01f79f7d88fc5f31f08fb5ff3fac170001ff33fa0f601fcd20f679f60af190001ff6624f4a21ef0b6761e7df7af66701f0db6ddb01f07d0731f0e0ac733f6001f020f0606000b0b60b317df0b2031ef0b60e0b60e0b60e0b60b064d21ef0b0601e7df0e060b701f0db6ddb01f07d0731f0e0ac660001ff33f6001f020f06060004f660a0f6601e7dfbcf1e7df0606060060b0b0601e7df0e070f7011f9cd1f63f0b21ef8b21efcd07d07001f0041f84f33fdb0020f20f31f092f65f0c4f00a30df0001f701f05d5dfa30df0f2adf2e0f3fa0f07a60001ff08a9df002d0e070f0019c163f0b21ef8b21ef08af0e07d0e001f0041f08a9df8a9df1e033f0e020f20f31f092f9e001f001f05d5df3e0f2adf8e08a9df002d0e0 93))) (by decide +kernel)
def ZfU : List Zj := Zo Zf 512 10 (unB 70 0x20080c3e05020260008020303814080980020080cf20502026000802030286c080980020080c0a220202600080203028480809a2020080c0a040302668080203028100c09840f0080c0a040302610040610028100c0984010181436040302610040605090100c098002078040a04030ea88080203028100c3a9a020080c0a04030ea 15)
def Zoo : List Nat := [782,3313,3608,1361,15682672,3754,2088,1503,2503,776,3121,1284,1917,1951,8254348,15178272]
set_option maxHeartbeats 0 in
lemma Zop : Zd Zg ZfU := capStepP Zoo (by decide +kernel) ZZ (Zn 59 597 0 (Zb Zk 692 (unW 0xa50001ff0b30001ff070019c163f0e50001ff07e0001ff0e07d0e001f09c008a9df8a9df3e001f0092f0076f76f9e00b4e0c30001ff0e07db1e0db0e0b6f0b6f0e0f3f0e0f3f4e0830001ff06f0001ff00fe9df2e0a95dfce0fe9df00140001ff0e0db30f1e0db0e00b0e0cb0001ff07d2e09e9df7e0fbfb2e046f2e01a7df1e046f067fa30001ff10d010d11017fd50001ff2e060fa3f2ba3f10059f6a0001ff59f1d0f123fd1f0e010240001ff002b0001ffd0f67fd0f00b5f3010e046f46f0c0001ff31e0b40001ff0001f07c40001ff001f1e0d9f1e0d0f067f0e0cd0001ff3e0b6f3e0fe9dffe9df8e00b2e0acf440001ff60f011facd2fac60f07d060f0d0f0c8fa40001ff009b0001ffd0fd0f60f15f2b15f60f00db0e0ace3f0d60001ff008afd0f00db0acd60001ff00e0f00c0001ffd0f1e0cccc850001ff0d4f002b9c9cdcf32f0e07da3f0e0b6f00b10b0e030f09b01ef0012e02012e0cccc960df32b0f0f53f4355f0d0f7d59f3fbfb07c92f7c0b10b03031317df148fadf19fadf3b9f37c35f1df130303155f155f321f37c3cccc750001ff02b410f55f63f007d0aa0001ff2b015fac1e0b6f66f0300b10b0e0b19df0014e03014e0cccc250001ff332f53f439c2b07d0dac04040d9c590df4a0a40d10d317df1419c39c0b40b0104343650001ff43119c39c7a1df4301030f3a3cccc250001ff00d0d17f00a3f0a3f059f359f423f0490df40019adf4e6f0317df0010e00b40b2e0c7f40010e0f51df43e0cccc250001ff0acac7d0c8f00390df415f015f0ac0e0a10df0317df00aca10dfac00e0f0e0f0bd0f0b2e020ac850001ffac00e0f0e0fc51dfd0f3e0cccc0b21ef0b21ef39c3063f07d009c0a0f0e18df1e092f1e08bedf4e00bae055f3e09d5df0ac0fd5df066f0cccc70d4f0039c9c59c9c32f070f007da3f9c0e070f92f00b1e070f0595df10e02b11e0202b0e09d5df09d5df0fd5df0fd5df0cccc580df330f0f53f433057d59f3fbfb07c92f7c0b0301faf38fadf14b9f7c31ef1df1339d5df21f9d5df3fd5df7cfd5df3 95))) (by decide +kernel)
def ZfV : List Zj := Zo Zf 512 10 (unB 62 0x22080406050213e0004010181c080991010040605020263404010181408099e01004060502026200401018140809b001004060502026081e01018140809822d8040605020260882010181408098200890060502026080245018140809820085c06050202608024d018140809820080c200502026 15)
def Zoq : List Nat := [1816,1887,3901,2438,3453,15682672,3754,2218,1284,3441,1917,1691,3313,8254348,847,772]
set_option maxHeartbeats 0 in
lemma Zor : Zd Zg ZfV := capStepP Zoq (by decide +kernel) ZZ (Zn 59 597 0 (Zb Zk 726 (unW 0x2d2de50001ff02b0f0f0f0f0001f0112b1e001f000d0e0dcdc0075f0dc2e0697df7e0faf1e0e9f1e0fb02d2de10001ff670db6ddb000d70dcdcb6f0041f89fbe0001ff60e0660606e9f00e9f0e02d2de8fa10001ffd4f24f002b167f1132f11b50001ff0e0dcdcd0f2b032f1a3f0dc0060f2b100f3f170001ff00b6f0104e0001ff0030f32f01e9f2e02d2de8f620001ff2b1011f0f153f7490001ff0e101e0fe0fd0f350001ff4b0001ff74f11dc71f1340001ff6d1fbfb07cc4f7bf117c17cca0001ffc50001ff7c7c0001ff16360001ff033f0f11e9f32b0001ff37c32d2da30001ff0e001f01f3e0acac6bf0bcf490001ff0017fca0001ff7e0fbfb00fe0e9f3e02d2d820001ff62bb5f00f3fd2f024f190001ff6d760001ffc4f8af7af7a0001ff0e0d0fa0f023ff3f0dc00330001fff7f60e0606d60a0fbe0001ff6001e6006606e9f1e0602d2d220001ff62b30f0b030f00e8f3cd33790001ff330e0d0f3008f30dc001a0001ff6600660e0606001aedf6006e9f00e9f0b411ef002d2d8af610001ff2b1ccf1110f01ac163f0ebf000d100450001ff2bd0f2b15f0dc00ac60f7bf02b162b0e0b6f0ac107e0001ff00301e9fe9f3e02d2dc20001ff0e00d590001ff0d0a3f0011000c0001ff015f0e00d0d9f6e060e075f7e0e9f2e02d2d702b0f0f0f0f0001f0112b1e001f000d0e0dcdc0075f0dc2e0697df8e0e9f1e0fb02d2db20001ff0d4ff2f00f0f1110f009d0001ff1e00d00dcdc01f5e0f0f001fbe00b1e0e9f2e02d2dc20001ff2e00dba0001ff0d0e001f001f0111e00d00dc0c8faa0001ff7e0f9f6e0e9fe9f0e0e9f09e9df1e02d2db10001ff61078f10d6a0001ff0d12b1001ac1ac1000d10dc0e0d0f04ff9f0130001ff5f0001ff60e0695df6006076f06066e9fe9f00ac6e9f2e02d2db10001ff610490001ff15a0001ff12b10b01ac110e00d10dc0e0e0fe0fd0f04f0ac6a0001ff60e066fbfb00ac60600601c01ef63e02d2d86f420001ff32f1153f7db1ac112b101a90001ff0d11dcc4f1ac430001ff7dcf06dd0f1350001ff0d11aac1a7f90001ff0afa50001ff01ba0001ffc7fac7f31ac1e9f34c0df30130f3a3 99))) (by decide +kernel)
def ZfW : List Zj := Zo Zf 512 10 (unB 70 0x22020080c0a04030ca003404010181408298000010040605020a668080203028100c2980080100406050205200000401018140814a2020080c0a040317668080203028100c5d840f0080c0a040317610040605090100c5d80000100406050206a00081e0101814081a840f0080c0a040306a0000040101814087c80000100406050213e 15)
def Zos : List Nat := [3313,1296,3624,782,3583,8254348,812,1951,2088,3441,1479,3088,3121,15178272,776,15682672]
set_option maxHeartbeats 0 in
lemma Zot : Zd Zg ZfW := capStepP Zos (by decide +kernel) ZZ (Zn 59 597 0 (Zb Zk 640 (unW 0x1eccd4f002b9c9c71ff5f9c70f00f5fa3f0e036f02b10f5f2f5f070f070f012e0f5f2f5f070f070f012e0cccc11f101f5f1153f7cd0e101d2f2274f11212f2f1fbfb026d211212f11df2225f3170f1090df313d2f37c3ccccdb0a0f9cf2f71f0070e024f23f60e06060025f6070f06062e01ecc30f5f53f430c10df74f3fbfb07c7cb9f1425f325f11313b9f37c325f325f170f170f31321f37c3ccccd1f231f31f00a0f223f011f29c9c6dd2ff3f29c9c23fe3f71f0e0fbf28cf023f20e02f7f60e0606d60dba0f60035bdf623f006061e060ccccdb071f9ce3f71f0070e0db23f60e06060035bdf6006062e0ccccd4f0019c9c174f9c70f0e0a3f0e036f00b0e01aedf1070f0012f070f070f012e0cccc1074f53f110c10df74f1fbfb07c7c0b010cf5df141112f370f170f0e121f17c1cccc10d10d10fac63f0e06d1015fac23f1e010f66f0cf5df100b5e012f02b11e02b0e01ac0ac1e0ccccacac0c8f00840001ff115f015f023fac0e0cf5df200ac012f0b12f12f0070f070f09fadf850001ff9fadf0e0d51dfc10df3e0a50df62b01f0cd9cdb2b01f00cd31f0e02f0df23f6001f006060025f60600b062e0db750df2b10ddb0d1110f01ac163f0db0010072b65f2b15f0e0ac60f23fd1f02b162b0010f00166f0bf0df0025f302b02b013e0cccc850df02b0d30d10fac63f0e01f0df2b015fac23f1e010f66f025f325f02b102b0e014e025f325f02b0e014e0b50df62b079cde0df2b00ab0e0ab23f60e06060025f6000b062e0d50df62b079c72b0070e09e0df23f60e060600f5f6000b062e0 73))) (by decide +kernel)
def ZfX : List Zj := Zo Zf 512 10 (unB 70 0x4010b80c0a8e0201a0008024501848080680020080c0e120201a880802030284808069a020080c0a120201a40080203028480806840f0080c0a120201a1104020302848080684011200c0a120201a10042e030284808068401018400a120201a1004061f02848080680020780406053901a004404010181408328000010040605020ca 15)
def Zou : List Nat := [3121,1887,3441,2178,3624,8254348,1951,1917,3313,2218,1934,1296,1243,1219,15682672,782]
set_option maxHeartbeats 0 in
lemma Zov : Zd Zg ZfX := capStepP Zou (by decide +kernel) ZZ (Zn 59 597 0 (Zb Zk 710 (unW 0x2d2dcccc20d4b0d3b31f031f3bab10f9f1f9f14f110f9f8f9f3b3b695df503b76f3b76f76f8f90df3b04b01231ef1231ef9c21ef9c21ef10010b31df08bbdf1c8f1c8f18bbdf0932df9dc98a9df9dc0ab0e0ab00b68df1c8f0ab9dc0fc00d90df0e09e7dffcc8f09d5df9dc0e02d2dcccc2024b7000d20931df0ab041f224f0e9460001ff900b32df20e03b41fab41f0ab9a95df980fc00c90df0fc0e0fc91e02d2dccccd4f2020af2532f70f092932fa3f2c8f102b12929232f132fa3f1a3f020236f41f220fcebf2032f70f60f402d2dcccc20f0f53f2555f0974f28bbdf12274f174f122fbfb0241f0e2fc7f0001ff20f0fb90df9fadf432d2dcccc231f31f022231df252098cf2c8fab079f229296a0001ff224910001ff0f7f2023b41fd2f22242df228fc4e0001ff2035bdfa90df4022d2dcccc2631df55f63f050960f960fc8f107e1df1103bab60f00550001ff3f0001ff0fc2f0df60f060f60f00cf02d2dcccc2f0f0f0f36f3b41f41f0090e0c8f002d1df12b03b2e0697df0041f0080230001ff2e0fb2d2dccccd4f20f0f55f55f731df0f0f0e0c8f00f0fe60001fff0f1000a0001ff0730df0e0f0f31f0041f0e025f2e02d2dcccc20d4b0d3b31f031f3bab109b68df103b1df1103b827df503b76f3b76f76f8890dffc04b02d2dcccc32f53f25560f049bdf5c8f15ab50971fa71df5115ab559190d2a32df53b04b4bae6fbc0001ff506f06ffc043b40df02d2dcccc70f563f052031f08bbdf00ab0e06d11c0001ff050ab050e031f41f2e001f001f9fadf1e02d2dcccc2b1711055f1163f070010072b11f2b0dc0dcdcf9f060fcbfcbf0e0166f0cbf00302b162b002b02b013e02d2dccccd4f7002b19c9cdb1132f1170f0e0dcdc84f2b032f1a3f0dc0dcdc9c022b1006d2036f0019c0db00232f070f02b012e02d2dcccc2b0cddb2b01f0070dc0dcdc9c0421df60e069c06006070f00b062e0 88))) (by decide +kernel)
def ZfY : List Zj := Zo Zf 512 10 (unB 70 0x4410080c0a1b0201a10042e030286c080684010187c0a1b0201a000004010184c080680020780406130201a103c02030284c0806801e0100406220201a0008b60101888080680020080c0e220201a880802030288808069a020080c0a220201a40080203028880806840f0080c0a220201a10042e030288808068401018400a220201a 15)
def Zow : List Nat := [3121,1887,2178,3323,15682672,841,3624,1951,1917,3313,1219,772,8254348,782,1503,15682657]
set_option maxHeartbeats 0 in
lemma Zox : Zd Zg ZfY := capStepP Zow (by decide +kernel) ZZ (Zn 59 597 0 (Zb Zk 707 (unW 0x2d2d10d00d36f36f32f74f1010f17f00e0fe0f00e0fe0f75fe0f2b010e0e321ef0e321ef059f159f10d697df0e0942df108e6f0ae0df0001f001fdc46f46f00fb2d2d32f10d10d131f031f74f92f17f10e0fe0f31f0e0fe0f9e0fa3f1a3f00c1df11919e3cdf1e3cdf110d695df103b76f742df13b8e6f1fc092fdc46f46f30c40df02d2d70f70f32f41f41f74f63f0174f174f017f00e0fe0f31fe0fe0f41f8a9df8a9df00d30001ff01059f159f16b1df010e00d31f92f0e0642df100e6f01f001f5d5df00dc46f46f002d2d2b65f24fdb2b41fc7f7d99e0fe0f15f0e9e0f971f6af2b6afc41df41f6afb02df990cfad0001ff2b190001ff24f0cf41f980df9dc90cf6af2d2d2b1a0f1110f0e163f2b65f17d71e0fe0f15f12b1e0f60f0a0001ff12b1f21df2b6af2b10f12b166f5ba02df3d0001ff60f312b1cd2b7e0001ff2b2b12b2b1a80df30cfdc30cf32d2d2b79f10f63f05151df12b1015f115f2b160f9e1df115f115f0160f2b660001ff2b010f66fe50001ff60f7f0001ff02bf20001ff2b02b2b00cf30cf00f21ef0f21ef1e017f00acac70249adf341df007d017f017f0332df07d0e0fb061bdf5e07d0012f12fdc0017f3e07d2e02231ef2231ef0e010cdf0d9f011041f41f70d9f0617df07d0e0f08a9df0e0f4e0617df0d9f2e0e0f1e0dc0dc09e5df0d9f0d9f0e01e7df0e0f0e02d2d00271e00d2e041f041df41f00af0e0b50001ff0e05c0001ff6e086e0dc4e02d2dd4f002b532f70f2e032f10cdf002232f032f11e036f4e032f70f0dc002d2d2b0f0f53f2541f0929274fd9f1259f29f1df120202f0f1f0f66f166f22fbfb0241f0e2fc020f0f1a0df41fdc432d2d2e02521e061bdf08cfd9f002c5f21e03c0001ff2008b1df0f7f0e03bd2f00542df0081e035bdf0dc0e02d2d2bf31df10f63f1e092b0d9f0060f8e1df012e010f66f7e0dc002d2d20da00001ff0d070f070f92f0d9f0e093b03bc5f0bf0001ff11e0103b695df0e076f080e092fdc002d2d32f53f252b049adf240001ff49bdfd9f15ac5ac050971f440001ff51157b1df550100dd32df53b0a50001ff761dfae6f5e0001ff06f06ffc0dc43 99))) (by decide +kernel)
def ZfZ : List Zj := Zo Zf 512 10 (unB 70 0x20080c2c050201a0008020313814080680020080d2e050201a000802031c014080680020080cae050201a000802030e0140806a2020080c0ab30201a6808020302958080690020080c0a530201a007804010186c080680020080c0e1b0201a880802030286c08069a020080c0a1b0201a400802030286c0806840f0080c0a1b0201a 15)
def Zoy : List Nat := [3121,3624,2153,1887,15178272,1361,1951,1503,1479,3608,2243,776,3313,16642956,2478,15682657]
set_option maxHeartbeats 0 in
lemma Zoz : Zd Zg ZfZ := capStepP Zoy (by decide +kernel) ZZ (Zn 59 597 0 (Zb Zk 823 (unW 0xbbbb2024b20001ff082442b3b000e0001ff3b061df217fab8cf090e098ab8099cd240db0ab0d40001ff3bab0a72df9ab0904001b0df0400b41e040ab0bbbb10d010d11036f2b36f100fb1df14117f40010e02848091f7f4ab40020f01fb0949480ab0fb0e6ffc000b0df0fc0b411efb411ef0bfc2e020f0bbbb002761df003b0001ff0e080e0eb1df0e017f0f0f3e0908080e0542df01fe00b0e09d5df2e0bbbb0e02661df070f0f5f3b0001fff5f0e0db1df0e017f0f0f00d9f2e0931df08080e0442df1e020f3e020f20f84e070f2e00b0e09d5df0e020f0bbbb2024b561df0d20001ff2422b3b0083bab27d7df0f09090ab098ab8099242df20020f03bab0ab090200fa0df04b00b3b0e0e0f0020f0bbbb202f2f57361df0f0fee1dff0f24210f2b10f2a0001ff007d7df0f020041df0c8fab0028ab809220020f0abab09280ab00fc00800001ff0fc41f00bfc0e0e0f0020f0bbbbd4f202b9c9c532f70f2b10f5f2f5fa3f1a3f2f5f2f5f1a3f1a3f0122b20f20f0236f20f2202bd40001ff2b0f5f70f2b9d5df4020fbbbb26df0f53f2555f6c0001ff12f0f2f0f21f0f2f0f115f115f2122fbfb2220f1e2ce0001ff2c10df25f8a0dfe0f4320fbbbb231f31f0229c9c52ab208cf28cf8cf88cf414f014f2f7f2023b69f22c42df22829d0001ff2023f7a0df4020231ef0231ef001f0108df117f00acab17f1108df1107d7da3f900c30001ff97d9ab0fb061bdf417f0020f010c72df9ab97d0012f09f5dffc17f006a0df0fc046f46f7d90e020f0bbbb20272f851df0ab020e02e311ef71fa3f900b50001ff0e9540001ff200a95df03bab0a72df9ab980fc005a0df0fc0e046f46ffc90e0a95df0bbbbd4f1019c9c132f70f09108df10a3fa3f1a3f00e120f20f0236f20f2e42df120fc521df10470f146f46f4020fbbbb10153f1155f0917f12a3f1a3f1e1fbfb0220f2d42df121fc311df104146f46f4120fbbbb131f31f0219c9c52ab20961bdf40a3fc90001ffa3f0bb1df4f7f102189f22c42df428fccd0001ff2023f3a0df46f46f404bbbb1110f55f63f0117f10091915fac2b11919a3f1a3f066f166f11ab1010f20f66f851dfb42df16f0001ff0fc5f0df1011046f46f3020f 101))) (by decide +kernel)
def Zga : List Zj := Zo Zf 512 10 (unB 71 0x80203820140806800103c021f028100d00020780c3e050201a4404010187c0a04034680802030f8140806bf01004061f028100d10020080c3e050201a081e010187c0a0403410042e030f8140806820080c201f028100d00020080e06050201a4404010181c0a040346808020303814080682078040607028100d0401018400e050201a 15)
def ZoA : List Nat := [3121,1887,1881,1951,8254348,2161,2438,1917,2088,1414,3313,1296,837,15682657,782,3088]
set_option maxHeartbeats 0 in
lemma ZoB : Zd Zg Zga := capStepP ZoA (by decide +kernel) ZZ (Zn 59 597 0 (Zb Zk 705 (unW 0xbbbb840df02d2d001110f010f003f1df0e010f810f0e07d0e0dcee088e00b3e0fb0bbbb1e0b21ef118bedf063f055f0ac07d0e02b0e18df0dcdc63f0f9f0ac0e092f0e063f08bedf0ac066f6e0b57df063f063f0ac4e08b21ef8b21ef3231ef3231ef118bedf163f1b6f110f07d010550001ff5e18df063f515f010f05c0001ff01031df063f18bedf010f0b6f0112df003016f0df0b57df163f00cf010f2e0bbbbe10001ff02d2d0aadf00118bedf01100dcdc07d0dc3e092f4e03e0001ff1e0bbbb712d2d10f0f53f118bedf0e1f0f1f0f057d74fdc59f121fbfb05b92f125b1010f0f19fadf13bbbb702d2d0e00e163f012e07d74fdc2e092f4e074f0e0bbbb050df02d2d031f31f00155b63f0571df84f21e0d10001ff2007d7d007d23fdc00f7f0e083bdf192f260001ff008d72df3e035bdf1e0bbbbf40df02d2d0e100e107d0941df100dcdc03fe06e0001ff3e0bbbb702d2d110092f163f01107ddc00e3cdf92f001695df0e08076f0e0b7bdf92f00bbbbd40df12d2d53f1163f117bf110460001ff0e10a1df110107ddc50101151c7f14b01a4be6f19c06f06f4b013bbbb2d2d00f0f11acac10f007d0e0dc0e0ab6e0ac00e52df0e081e025f4e006f06f0b4e0bbbb2d2dd4f002dbacacb6f0e0d61df200136f036f0020e092002e311ef0a3f00208452df2036fac0a95df3e0b6f0b6f1e0bbbb2d2d20f0f53f2db55f55f10f010c61df0e274f174f1292f192f2020929274f274f21f259f21f59f22828352df2292f2a95df22fc020f0f3b0df9fadf4321f2bbbb2d2d2e5fb6f10f55fac63f0e010e07a0f010f010fb6f0b6fac0ac708f0086f0e0988f0e19df015f10f010fb68df0f9faca31dfac252df080810fb6fac66f066fa95df4e010f010fac2e0bbbb2d2d53f2d1facac10fb6fc4fb6f0e5f1111f10a0001ff520e5f0412e5f72fe5f141dfe5fac4bac0e5f094b9e5fac5152dfe5f3b8a95df5ae6f7f0001ff9c06f06ffc0434ba 90))) (by decide +kernel)
def Zgb : List Zj := Zo Zf 512 10 (unB 70 0xd0100420050201a00340203080140806a2020080c20050201a68080203080140806bc020080c20050201a40080203080140806840f0080c20050201a10ac0203080140806845b0080c20050201a1104020308014080684012280c20050201a1004500308014080684010b80c20050201a1004180308014080680020080cdc050201a 15)
def ZoC : List Nat := [3121,4014,847,1881,8254348,2438,4031,1219,1168,1243,772,3088,3441,15710882,15682672,776]
set_option maxHeartbeats 0 in
lemma ZoD : Zd Zg Zgb := capStepP ZoC (by decide +kernel) ZZ (Zn 59 597 0 (Zb Zk 711 (unW 0xdc21efdc21ef118aedf153f155f141f11e0f2e1cdf453f1128bbdf459f441f11233f33fa1bdf453f1131f283bdf492f441f1712df221bd0001ff49dadf412f12f53f11db0df49fadf441f11e43a21ef3a21ef118aedf153f1f5f1f0f11e0f515e1cdf153f517fe30001fff0f574f114b131f4ba1bdf153f5e8f652dfa10001ff4bf0f1612df7d0001ff5e6f1bd0001ff31cb0df39dadf153f325f4f0f14343cccc0aadf1e18aedf1170f170f070f15381df70f732df1011a33f33ff71df70fe62df1a10001ff0512df1520001ff14412f70f140cccc6e1e0fe0f5281df112632df121f11a33f33fe71df131f12d62df1a10001ff1412df1d10001ff14412f12f0e1441cccc1c5f715e1cdf4e10001ff4e1df0108df14341df10409e5fa33f49bdf31fc62df414f0e5f412f12f45dbdf12fab0dffc04cccc131f31fd2f715a1bdf4b10001ff3e1df0e5f523fab404f7f1433f31f81f31f133f6bf43b33f33f8f72dfe5f81f33f46d9c0001ff435bdf12f9b0df4033f4cccc1110f8aedf1163f0e110f010f1b41df1510ff9fd40001ff10133f181f1ab6f18f862df1a10001ff0312dfe6f12f17f0df1311330cccc0e153f2e140e15b6faf0001ff1ab1df133f1ab6f762df1a10001ff1212dfe6f12f10f0df141141cccc10d10d31f53f0e1771df1131f00140e131f031fd9f15010933f181f1a31f662df114f0e5fe6f12f1de0df135d7df1fc0e0fcccc10d10d53f1e12b110011015010133f697df1a76f562df13b8fe9dffe9df81fe6f12f1be0df13130f04dcccc1e1e1cdf11f9f101c8f15010933f31f1af9f362df114f0e5fe6f12f1135d5dffc0cccc411553f4515ab1df041151541433f31fe5fa262df414f0e5f5e6f12f8b0df44fc044cccc0e131f131fa1bdf1e1015f9fab101176f31f695df1a162df13b84b76fe6f12f110e3020fcccc41131f4b31f53f44b15ca1df4f2f4be5f5330001ff414f441131f4b31f15414e72dfe5f4b5e6f12f7b0df3e4cccc1041f41ff0f1300001ff12b141f0f0f4f1dff0f141910e010241df0e041f5009533fab0031f092f141f0ab180ab0025ffc12f00bf0001ff09fadffc41f00bfc0e0e0f0e0 99))) (by decide +kernel)
def Zgc : List Zj := Zo Zf 512 10 (unB 70 0x4011205c06050201a0008020c01814080680020093806050201a10042e4e018140806800200ad806050201a0008027301814080684010b9cc06050201a0008029501814080680020093406050201a00080305018140806a2020080c62050201a0008020318814080680020080c88050201a4008020307014080680020080c1c050201a 15)
def ZoE : List Nat := [3641,1881,1284,2308,1887,3754,8254348,3323,772,1296,1951,1917,3313,3121,2243,15710882]
set_option maxHeartbeats 0 in
lemma ZoF : Zd Zg Zgc := capStepP ZoE (by decide +kernel) ZZ (Zn 59 597 0 (Zb Zk 920 (unW 0xbbbbccccd4f101101f001f0ce1df010e0f0fac10f92f1acac07ddcdc01f7d7d1e0f9f101f20f172df008695df0e076ffaf2e092f20fbbbbcccc32f6d483b442b3b04bdb74da1df4b83b81f4b7d14f414fdc3bab740001ff03b93b14f3b71f3b44a0f3b81faf50001ff3b81fa1b0001ff152df81f3b81fa44faf46c0dfa0b40a4a4a4481fabbbbcccc32f112b101ce0001ff1e181417d40d11dce31dfab4049114bf7f481f41120faa62df481f4811fba81fe5ffbae6f41faf15c0df40b40111e420f4bbbbcccc32fba1df2e101ac92f8acac17d0ddc14bab101f9f6d13b20fae0001ff13b8695df1a4b76fe6ffaf1133092f20fbbbbcccc00810001ff0e080e0110080e07d0e0dc4e0f52df7e076f0e0faf0e00b5e076f0bbbbf30df0cccc70f00ec0001ff0e0118a1df0080e07d0e0dcdc70f4e0d52df1e020f0e020f20f83e076f0e05d7df0e00b5e020f0bbbbe30df0cccc70f11ce0001ff0110ac192f892f92f07ddcdc70f1e0f9f1020f020f20f8695df0e076f5d7df2e092f20fbbbbcccc10b9f10b12b10014119fadf07d00d10dc0e0924fdfbdf0531df23f60020f066fbfb8069fadf060060faf0600b0e60068fadf62e020f0bbbbcccc105f1df1412b10b01ac11007d010dc0e0924ff9f0431df60020f066fbfb80666f06006060600b0e60061c01ef62e020f0bbbbcccc10fcfc40efc00dfbdf15d5df1f9f15d5df0fc090dc0e00b95d5df09960020f06680f9f65d5df060060faf0600b6005d5df62e020f0bbbb340df1ccccd4f112b0e132f170f132f132f170f070f1dcdc57d32fa3fdc202120f20f4b5b20f20f70f1105b111f1321df32f70f15d5df1020fbbbb7140dfcccc11230001ff112b110d0001ff1412b1017dfe0001ff11dc51210001ff50195d1f1120f4b170001ff15a10001ff185812dff61df54b1faf10b0001ff290df5d5df150b1054b54b20f4bbbbbcccc6d0dbdbac5ac6d009db452b6d0001ff007d050441df0c8fab00ac5abab0095ab0020f0acab00abab80ab00fc0faf0af0001ff0acfc000bfc001e7df0e020f0bbbbdb540dfcccc71fb5f84ff3f2c5f04f2e3ff20001ff8881f4530001ff07d7d38f57d7d8cfdc2ab550001ff02f7f81fa81f75bf3b78f750001ff3b81b0001ff052df81f4b6d4c0001ffa23ffafaf0001ff5d5df4081fbbbbdb440dfcccc32f71f89f53fcd71fd2f524f758881f81f452b8d0001ff057d38f538fdc55231df5ab650001ff059581ffba81f81fa695df5bf81f4ba78f750001ff81f4b8a1b0001fff42df81f38fa4bafaf4bfb0dfa5d5df4ba0b4b0a4baafba 118))) (by decide +kernel)
def ZdI : List Zj := Zo Zf 512 10 (unB 71 0x4008022401814080682078044803028100d04350089006050201a4404012280c0a040346808024501814080682078048a03028100d00020096406050201a0004013d00c0a040340008025801814080680010052c03028100d22020085c06050201a8c04010b80c0a0403468080217018140806824c0042e03028100d040f0085c06050201a 15)
def Zkd : List Nat := [3121,1881,1887,8254348,3624,1951,812,3583,2243,1219,3313,1296,15682657,782,15178272,3088]
set_option maxHeartbeats 0 in
lemma Zke : Zd Zg ZdI := capStepP Zkd (by decide +kernel) ZZ (Zn 59 597 0 (Zb Zk 757 (unW 0xbbbb031f31f0d4f4019c9c640001ff360001ff9c10f9cfd1df9c9c07d7d007d7d8cf31fdc7d7d00ac29adf0031f031f080819c382df3e023f01f001f009c0bbbb11d4f10ac63f001acac07d0110001ff1015fdcdc10f7d7d00ac1e010f0e066f3e010f010f0e0bbbb11d4f1010f10f00110f1e07d0031fdc7d7d0055f0fbfb031f0066f2e001f001f0e0bbbbd4f2e0cd10f5f0f5f1070f070f19c9c1f5f0e9c70f0dcdc090adf0f5fa3fdcc8f11e036f009c2e0f5f70f0e09cdcbbbb10f5f0109191a0f1e1e1cdf1159f0919174f31fdc8bbdf121fbfb021f1259f21ffc01025f11359fdcbbbb1110f010e091005b1df00f9fe18df1e091015fdcc8f12e010f0066f7e0dcbbbb11b9f1412b101141159f1df0001ff9931f9dc903e984f1121f620001ff185159f5a12df994119c0df30b103159f39943bbbb102b1009b1df19c119c0919c9c41108df400131f0dc0ab400910ac540e0472df4ab48019c0ab00fc008c0df006f06f0bfc00fc9c2e0bbbb10640001ff1412b1001f9f1100bf0001ff0915f0dc0e01e90c8f0e965f0e0520001ff180166f0912df003007c0df00b10010e0dc0e0bbbbd30df070f00f5f3c0001fff5f0e019c1af0001ff09c0909c9c4e0dc0e0dcdc0e0c8fa00001ff41f1e070f0e08009c4e001f001f00b1e09c00dc0e0bbbbd4f102b1188f11f5f1f5f1170f070f13a1df11f5fac92f92f70f0dcdc3b7d7df5fa3fdc02ac18372df15b36f695df105b76f1610f5f70f11092fbbbb131f31f0f5f70e131f131fac92f03b7d31fdc12ac1695df123b76f161011392fbbbb10f5f68f118181aa1df0e131f131fa1bdf1192f03b7d74f31fdc1292f1818272df15b83bdf125b76f161025f11392fbbbb10d10d115d0001ff01ac92f7d0c20001ff13b75fdc03bac1695df103b76f161011092fbbbb1110f112b118181cd0001ff01ac63f017d0c41df13b15fdc060fac1181810f827df105b76f16100e100 89))) (by decide +kernel)
def ZdJ : List Zj := Zo Zf 512 10 (unB 70 0x1a022080406050201a0008e00101814080680028400406050201a000a0e0101814080680022800406050201a000a0c010181408069a02009a006050201a0008026801814080680020099806050201a4008022001814080680020088006050201a0044042401814080680110089006050201a880802240181408069a020089006050201a 15)
def Zkf : List Nat := [3121,3441,3453,847,15682672,776,3313,2218,812,1951,1284,2243,1917,1219,15682657,15178272]
set_option maxHeartbeats 0 in
lemma Zkg : Zd Zg ZdJ := capStepP Zkf (by decide +kernel) ZZ (Zn 59 597 0 (Zb Zk 578 (unW 0x2f02f2b110101110f10f1036f53f0e141f41f110f0e0fe0f3b74f1275f1fbfb85bfb697df1276ffe9dffe9df5b10101ce0df1301f101ffb02f02f80e036f36f0e080e0560001ff9c4ce1df09c9c0010f00fe06bf00582df3e00b06ae002f02f36f36f0e036f36f80e019c9c0d1bcf09c9c0010f0e00dbe085e025f000b8e020f002f02f2b00b070f0e019c9c0d12b0e02b070f000d4e070f0e023f1e080e070f5e00b060e070f09b01ef5e020f002f02f2b0e02b0e019c12b00b02b01fe020f20f89e00b062e0b19df5e020f002f02ffc0e02b05d7df019c1fc0e02b05d7df2e00b05d7df6e020f20f80758df05d7df5e00b060e05d7df0597df5e020f002f02f7f0001ff2e153f2e10e0fe0f951df74f121fbfb05b125b101011090df1320f02f02fd50001ff004a0001ff0e019c17bf00190001ff01fe088e00b065e020f002f02f70090e03d0001ff9c710001ff10f00e8f03fe086e001f001f00b012f12f4e020f002f02f6d2071f208800bb0001ff9c9c440001ffd1f9c660001ff1e1df0e08cf0e0f7f2e08086bf482df3e023f5d7df0060e002f02f62f11f0e0881e0bc0001ff9c230001ff660001ff00240001ff03fe085e05d7df0e00b065e020f002f02f10f19c1d4f19c9c0aadf1b6f170f00262f0d4f1a3f070f00210d4f462f036f070f010e12df001fd0001ff0df9df4d4f070f0b6f011e020f002f02f19c1d4f00aadf0032f0e062f0d4f0032f2e0d4f062f9e0df9df0d4f0d4f0032f3e020f002f02f19c9c119c9c110107fe0ac0df1e020f02f02f10f10f10d4f1153f1110f110e0fe0f730df121f11fbfb0170001ff430001ff1d12df101025f14120f 76))) (by decide +kernel)
def ZdK : List Zj := Zo Zf 512 10 (unB 70 0x300100406050201a01bc040101814080681090100406050201a000930010181408069a020780406050201af0081e0101814080690020780406050201a0008560101814080680021a80406050201a00085401018140806840f1500406050201a6808b60101814080680023880406050201a0008f60101814080680022580406050201a 15)
def Zkh : List Nat := [3121,3313,3441,3583,3884,15682672,782,2178,776,1917,1951,1674,772,15682657,15178272,1479]
set_option maxHeartbeats 0 in
lemma Zki : Zd Zg ZdK := capStepP Zkh (by decide +kernel) ZZ (Zn 59 597 0 (Zb Zk 862 (unW 0x2f02f2b20b0200ee0001ff3c4f337a0001ff4301f0e0930a50001ff40e0ac26680660e0606000b0e60061aedf60070f06006f6046f00b411ef0002f02f2b200225f0b9f30b337a0001ff430e0930f40001ff40e041f26680660e0606000b0e6006cf5df60e06006f6046f00b411ef0002f02ffcfc00225f0fcfc820001fffc35dbdf430e00b90990e0ac9668075cdf60e0606000b612f12f00612f12f0e06012f6046f0012f0002f02f2b10d40d1101ac1192f0010092b92b0e0ac3b3b0e0166f0cbf00300b162b0e02b0192f2e002f02f2b1171f0e1c4f0e1bf0001ff10f0f8aedf118bedf110e0fe0f60f74f1ab0001ff1255f1fbfb05b168f1266f5b1f90001ff10f0f1af0df1311302f02f0e0701c0001ff249bdf449bdf00f0f0acacac0001ffacac49bdf63f0017f1009151df0e0ac0fbfb08cf1e066f0012f12f0f0f5e002f02f2b216ddbc50001ff7b0001ff25b416d4b0001ff05b16df3f8af5bac63f03a0001ff060f8cf0cdf41df2acf7f103b8cbf8cbf166f4b0001ff252dfcbf0cf6d67f035bdf46ba0001ff0430dfec0df0302f02f2b141140e12b1ca0001ff11010001ff1710192b1b6f2b1ac60fd30001ff12b182b36f12b15b622df071df60f410b162b02b412b2b1b80df460f45b02f02fb9f141102b10014110e0100e0fe0f988f0e055f731df89f0740001ff1fbfb80e0166f0522df00400b162a0001ff0e0dc0df013e002f02f2b112b10165f11ed1df140e149bdf4104911f3f1ac631df40d1640001ff481116f116f422dfe5f16fe6f410b4011cc0df412e402f02f2b1e101ac1acac163f1149bdf124f1590001ff01ac0d1131df116f340001ff066f322dfe6f18f0df133011302f02f01070e15d1df0e10f0f53f0e141f41f141f0e0fe0f9e0fe0f74fd9f128a9df41f1fbfb021f168f1241f21ffc010f0f1ee0df13141fe0f02f02f2b141140112b1cd11c10001ff00900990900ac9730001ff02b180e321ef0010bc0001ff00400b162b00402b012e002f02f2b109100860001ff11de1df14110e0100910e0acab40d0ab480e010ab00e6ffc00bfc0e0bc0df0fc2e002f02f2b141115f01ac12b141f41fab1141f41fe10001ff00e0f9001e90d9f9908a9df0ac9530001ff02b182b8015f00141f0f12df0030f00b162b002b02b0141f00e0f0e0 106))) (by decide +kernel)
def ZdL : List Zj := Zo Zf 512 10 (unB 73 0xe4040101814080680046020080c0a04034b40d0100406050201a11068080203028100d5a034040101814080688c1a020080c0a04034003f0100406050201a110f0080203028100d0687804010181408068005c020080c0a0403400180100406050201a39040080203028100d08820040101814080688c10020080c0a040341a080100406050201a 15)
def Zkj : List Nat := [3121,3441,3754,2413,15682657,3313,782,776,1951,1349,2218,1917,15178272,16642956,1243,2161]
set_option maxHeartbeats 0 in
lemma Zkk : Zd Zg ZdL := capStepP Zkj (by decide +kernel) ZZ (Zn 59 597 0 (Zb Zk 739 (unW 0xbbbb101f01f23f02b19c9c5a1df1123f110e092b023f175f0e0223f2fb002b076f10fe9dffe9df9cf000b162b00223f002b011e0fb0bbbb2b1011f0f1123f0e101e0fe0f92223f1121223f21121268f220b169c0001ff033f0f118d0df31321f33b3bbbb5f0001ff1110f10ff0f53f1155f1ea0001ff121e0fe0f274f15f168f121fbfb0e2186f131d11df13f0f1bbbb2b113a0001ff0e1ba0001ff10d4f0e1af0001ff118aedf1155f120e0fe0f274fa3f121fbfb022188f131240001ff1074f1bbbb101f01f110f0f53f1155f8b0001ff1274f1fbfb21fbfb0221db13fc010f0f1bbbb1e1f0f53f1155f1e0fe0f21e0fe0f274f68f10e2111f131b11df13f0f1bbbb2b100100b9f19c9cc90001ff119c9cd00001ff155f10e092074f10e0284f180150001ff20e010b22df000b16bb0001ff00274f006d0df012e0bbbb0e09200ba0001ff0062f0029c9ca0f0bcf730001ff0920108df10a3f2e0fbfb5e012f12f1e0bbbb01092920101f01fda0001fff0f1db2bcfe1cdf4281df55f092917f12212fbfb02fbfb0e2fc020412f12f3f0f5d0df3bbbb2b201f01f00201f01f001e0001ff26dccf271f310001ffc7f0e099099a3f0e09c5f2807c0001ff20e0c00001ff0822df000b212f12f0020e04d0df0930df2e0bbbb2b20c4f2f0f5a0001ffb9f2abc90001ff271f310001ff6f0001ff171df09e0fe0f0e9e0fe0f2e9ac0001ff9979f2fbfb828a0001ff22f90001ff2c00001ff2722df990b212f12f078f2f0faa0001ff630df0c0001ff04f630dfc80df9e0f9630df2bbbb3a0001ff20201f01f23f29c9c790001ff19c9cf81df223f02028cf23f75ff7f1021a82df22462028b0001ff2035bdf23f2d0df2bbbb2b1282817a0001ff20d4f4029c9c78f19c9c0af2f71df020202a3f2828f7f1021982df22462048b0001ff20201d0df2bbbb201ea0001ff223ff3f2d81df223f0e0fe0f0e28cf23ff7f1221882df22462028b0001ff2335bdf23f0d0df3bbbb68f1282820172da0001ff1f3f288fa1bdf4e71df55f0e0fe0f3e282868f1221782df22462048b0001ff2327cfc0df3 96))) (by decide +kernel)
def ZdM : List Zj := Zo Zf 512 10 (unB 63 0x4011400c0806810045003080100d110100406070201a1a020080c0e04034081e010181c0806810044803038100d020080c20070201a04010187c0e040340802030389c08068100406071c0100d020080c0e1c0201a00022800c0a04034441001018140806868200203028100d5a0100406050201a 15)
def Zkl : List Nat := [3121,841,1887,3624,2438,2153,8254348,1951,1479,1917,1296,1503,15178272,782,15682657,772]
set_option maxHeartbeats 0 in
lemma Zkm : Zd Zg ZdM := capStepP Zkl (by decide +kernel) ZZ (Zn 59 597 0 (Zb Zk 850 (unW 0xbbbb707d00d4001f08bbdf74532df00acab33fab0e0ab0fb0abfb0fc002e0df0e0fc0e0bbbb32f117d40d1101f553f4d2f1e1ac571f10133f40d114b020001ffe5ffb51fb5dd0001ff4132df401e6f4111e0df0e41406f06ffc40144bbbbd4ffbf00490001ff2cd5b232f11f5b70f0e0400001ff27d032f236f0e029cf280cd982df9cf2036f005b9cf0fc26cc0001ff00232f070f00e0df05b2e0bbbb0af205b2f0f71f53f7db11f55f5b5b02400001ff27d274f221f292f21f268f2868f82a0f782df68f225b292f5b68f2fc260c0001ff07c2f0f7c5bfd0df7c5b41f7c21f27c2bbbb24f5b786f5b10f055f5bdb63f0cd07d00d11f000e7db10f0e07302df682dfcbf0cbf5b8cbf8010f005bd8fdfcbf66f0d20df0fc5b6d90001ff00d20df0ed0df05b3e0bbbbd4f700f0fb5f72f10f0055f55f220001ff0e07d00d1e07d7d3e0d1f0f0f0031f00f0001ff0e081e025f0e001f001f8e0bbbb32fd1f72f53f7db7d60001ff4b490001ff67f04b7de5f0d72fe5fa0fe5f350001ff4babfa0001ff0e5f000001ff4bf2f81f0da81fa4b81faa0fe72df81f4b8ae6f4ba4bdd0dfa4ba06f06ffc4b0a4b0eabbbb450df070f005b4b63f0660001ff0e20001ff0e07d00d0070f0e08a9df8a9df1e0fe0001ff0e031f092f2e081e001f001f8e0bbbb32f20d074f20d72f6bf017fab2e0236f590001ff36f170001ff0092f86f92f67f600001ff27d1fab20d0e0abab0cd772dfab280e6ffc0d00cd0df0fc0e0b411efb411effcfc1e0bbbb0e0211f070f0e00d0d9f1e0650001ff00af0e0520001ff0e05f0001ff7e080e070f3e0dc4e0bbbb202f2f4b7cd07d00d20750001ff0c8fab00aa0001ff2e50001ff210ff90001ff10fd00001ff00572df20e00eab0ab28ab80fc00bd0df0fc41f01e7df00fcfc1e0c031efc031ef2b041f9f0001ffea0001ff2b07d00df90001ff0dc00b57df831df33f60e06fb060fb06006062e0b031efb031ef289cf82262fd40001ff00ce0001ff25b232f191df5b70f0023f27d032f2e3adf0e02f7f229adf9cf80f7ff7fd4f09cf0760001ff5bf7f08b0001ff452df9cf0f7f035bdf2f90001ff0232f2b0001ff32f070f0ad0df05b0e0f7f09cf0a031efa031ef2868f828b0001ff25b231f31ff0fea0001ff253f11fdb091dfb6fdf5b5b223f27d274f221f259f21f233f2f7f68f8233f5b68f2a1bdf760001ffa1bdf5b33f28b0001ff352df68f233f235bdf278f7c2f0f2b0001fff0f7c5b9d0df7c5b41f7c21f233f7c68f2bbbb110f10ff0f1132f1170f10192b92b7d232f115f12b122b182b82b33f33f150001ff2110f12b1fb2c22df2fb20b162b02b3f0f170f12b2b141f330f330f3 122))) (by decide +kernel)
def ZdN : List Zj := Zo Zf 512 10 (unB 60 0x400802030381a8010042e030281a00100418030281a20083006100281a80100406070281a00100406160281a 6)
def Zkn : List Nat := [3121,1284,1243,3313,841,8254348,782,2438,3624,2478,1951,15682657,1296,2243,15682672,772]
set_option maxHeartbeats 0 in
lemma Zko : Zd Zg ZdN := capStepP Zkn (by decide +kernel) ZZ (Zn 59 597 0 (Zb Zk 291 (unW 0x64f71fb5fcd71f84f24f6dc5fa0f24fd2ff3fcdab6ddbab7dbab7ab41f572dfbd5df120df7a0001ff6120df6faf120df8e0df6120df6ab676f1f2ff3f0e16dc4f73b1f7f4cd11db11695dfdb6d860001ff272df1e17d3b76f3b7dab113bab13b13bfd5df3b7a0001ff636faf17e0df616616ab67921ef7921ef32fcd4db0d467fd60001ffdb11f478f69fc4f7af7d71f4dcfe20001ffba0001ff8a0001ff950001ffdcfa32df44faf41d0001ff71f47404f4780df7921ef7921ef32f1140d114b53f45bf1e15a50001ff1417d41156de5f515ca0001ff4262df44141faf15e0df0e41406f06f0e4144fe9df2011f2026df2f72e5f71f00924f920f7f4ab20a0f0ab041f2ab0a95df792ab072ab0cd0ab0b32df2fd5df2dcf020faf04e0df0120df0060ab0602d2d32f7474fdb411f65fdb0d401f04f84f04f540001ffdb3e9a72df9944faf4fc0001ff04f411f4dc0001ff99 43))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zss : List Zj := ((((ZfT ++ ZfU) ++ (ZfV ++ ZfW)) ++ ((ZfX ++ ZfY) ++ (ZfZ ++ Zga))) ++ (((Zgb ++ Zgc) ++ (ZdI ++ ZdJ)) ++ ((ZdK ++ ZdL) ++ (ZdM ++ ZdN))))
set_option maxRecDepth 16384 in
lemma ZjX : Zd Zg Zss := (Za (Za (Za (Za Zon Zop) (Za Zor Zot)) (Za (Za Zov Zox) (Za Zoz ZoB))) (Za (Za (Za ZoD ZoF) (Za Zke Zkg)) (Za (Za Zki Zkk) (Za Zkm Zko))))
def Zgd : List Zj := Zo Zf 512 11 (unB 58 0x22080406050201a80224018140806a0091406050201a80217018140806a0080c20050201a802030f8140806a0080c0e050201a802030286c0806a0080c0a220201a80203028480806a0080c0a040317600401018140809a0080c0a040302680203028100c3aa0080c0a0403172 15)
def ZoG : List Nat := [1887,2178,3121,3624,2153,1881,8254348,1917,1479,1503,1951,1168,776,15710882,3441,15682672]
set_option maxHeartbeats 0 in
lemma ZoH : Zd Zg Zgd := capStepP ZoG (by decide +kernel) ZjX (Zn 59 231 0 (Zb Zk 897 (unW 0x27f27f0a0001ff2be44dfd1fe44df0ccfdf2b06b0001ffe30001ff8c0001ff2be90001ff0ca7df2b008afab090049f008afdbf88826df5e8230df00b07f3f60049fe50df49f0230dfa5f0e08827f27fcc7df0e7e44dfdb4ca7df960001ff0d1edfd1edfccf5b0001ffba0001ff0e44df04049f0ab0900e10001ffdbffbfe44df004bf4bf626df0dbfdbfd90001ff080a30001ff0611df00f84df40049f100001ff49f00b0604a5f2e027f27fa0f0ab0dbabab049f84f49f0e4adf4a0001ffd50001ff6d0001ffa5f0ab0900a36df8a0001ff99dbfab004bf0ab080aba5f0ab00fc00700001ff00b060fca5f2e027f27f11f540001ff7b0001ff71f229df7229df350001ff8a0001ff04f626df7626dfc7fcc9dfe90001ff460001ff7a0001ffcc9df790001ffabacfabdbabab9f3fab25fc70df021df0e84bf8824df2e8ab7df8130df6130dfc10001ff60b130df66130dfcc9df6ab684bf827f27f23ddfd1f4a29df7dbcdebfa5f330001ffcb0001ffebf7af462adfa0f43b0001fff40001ffcb0001ff25fb70df74e0001ffab65f94dbfa0f229df4cd4bf81f610001ffa5f81f7fc0001ffbcff10001ff841f0001ffbc0001ff81f369df0e4c4f04f4a5f04fb5fdfb5fdf0b464411f481f7c00001ff27f27f399df7011fa5fb5fa7f711f520001ff9d0001ff11f8af00ccf049f0a5f0e40001ffab090dbfdb004bf4bf626df0cc9dfe50001ff0830001ff080411df00a30df0049f130001ff49f0a30dfa5f00b062e027f27f70db6dcd0ab0229dfdb229dfabab0db0ab011fabab067f9ab0f3f0ab0380df9d11df0e84bf1e8c24df0e8fc00f30001ff0fca5f00b060ab06084bf827f27f23ddf74a3fdfdb4cdb5fa44df920001ff2e9236df9e401efccfe401ef0e9e4adf3c0001ffe4adf0e9dbfdb229df474bfab65fab990df999f0001ff9ec0001ff989369df0e404f04f4a5fc30001ff99f501eff501ef0b9694ab27f27f749f0a0fd1f65f49f0709a34dfa00001ff90099ca0001ff990ec0001ff990dbfdb049f04bf084f07af00dc0001ff080830df05e5df0250001ff0830dfa5f0b64df000b060e027f27f11fe3f71f25fe3f25f11fc5f9236df1e9a36df200001ff9978f0e90b8dffe0001ff0b8df0e9dbfdbabdb4bfab25fd2fab460001ff992b0001ff989a10dfa90001ffa10df71f04fa10dfa49df650001ff9236df90b969a10dfab27f27f23ddf70e44df7470e44df040e0200001ffdbf6e44df004bf060600baf1e0b60b0ba5f6a5f0b0bdb7df0b0b60b399df2a0001ff399df0609c0df660ab060dbf6dbf080db850001ff24f49fd2f08fd2f24f49f79f88fc5f626df08fb5ff3f170001ffdbfa0f649fcd4bf679f60afc5f604f6a0f6ccf0e627f27f6bf6749f0db6ddb49f007626df0e0d40dfdbf6049f04bf0606000b0b60b5a5df2e0ba5f6a5f0e0b60e0b60b5b0001ff6608c0df660ab060608027f27f79f670a49dfdba5fe3fcddba5f00700a5f0a49df640dfdbf6004bf0cc9df6a5f06000b60b0b60b724df6e0b6bf6606a0001ffae0df6060ab060608027f27f70db6df2f0540df09236df0e0236df9dbf6004bf0606000bdb7df0b0b60bdb7df0ba5f0bb24df0e0bdb7df0b0bebf6602a0001ff0607c0df6606080 147))) (by decide +kernel)
def Zge : List Zj := Zo Zf 512 11 (unB 61 0x4010181c0806a2020080c0a04034d0100406050201af0080203028100d200401018140806840f0080c0a0403422d80406050201a 7)
def ZoI : List Nat := [3121,3453,3441,1887,3884,15682672,2438,776,2218,1951,1917,1219,3313,15178272,782,15682657]
set_option maxHeartbeats 0 in
lemma ZoJ : Zd Zg Zge := capStepP ZoI (by decide +kernel) ZjX (Zn 59 231 0 (Zb Zk 416 (unW 0x4211ef4211efcdd1fcda5fd1fcd7ab229df7ab399df7aba49df7bf121df4e8620df6620df300001ff6620df6ab688b211efb211efcc7df77450001ff8c0001ff2ba5fa5f6dd30001ffac0001ffa5fa5f23ddf86f2b399dfebfab2b9810001ffde0001ff23ddf67f2b399dff20001ffad0001ff280dff2f2b89cf0afba0001ff9cfccfdf2b9cfc30001ff9cf2f0001ff0b0001ff9cf0b2b6ddb671f020df23ddf08f399df2b78f04f020df04f020df440df020df9cfb211efb211efcd3a0001ff6df50001ffdcfe44dff90001ffa29df7db540001ffbc0001ff620001ffabce0001ff236df236df9810001ffde0001ffa3fdf520001ff8e0001fff20001ffad0001ff180dfa0fd2f2b5df2b5df868f86f86f68fbcf68fb30001ff68f2f0001ff2b0001ff68f0bb9f6ddb6a0fb9fe44df08fb9f78f04fb9f04fb9f340dfb9f68fb211efb211efab0160001ff01c0001ff0ab025f25f040001ffab7c0001ffa5f540001ffed0001ff0a44dfacf990ba0001ff0ab09ab02b5df2b5df80ab0e0ab0ab000b0db7dfdb7df60fc00e90001ff0fc00540df0e0b211efb211ef08fd90001ff626df626df6d650001ff0af1a0001ff450001ffacfdb0001ffa5fa5f6d530001ff86f2c0001ffa5f540001ffbc0001ff190001ffabab911fab4a9df67fabf3fab080df316df3e86d88a0fd11df0e80b330df6d86f665e9df330df6330df260df6330df6ab60e8b211efb211efe8f2b7590001ff2bca7df560001ffeb0001ff25fc4fa7f711f330001ff3e0001ff229dfa0fab2b77904f2bca7dfe20001ffbd0001ff25f800001fff2fcbfaf0df2b8820001ff8cbfca7df2bcbf25fa30001ffcbf2f0001ff7b0001ffcbff10dfdb0b2b776c4ff10df2b86fa0ff10dfcd04ff10df240dff10dfcbfb211efb211efab0229dfd1f229dfab2b626df09b0001ffa5f71fab06a0001ffab2b626df00236df236df229df9a34df4a0001ff90a38df09ab0ab08ab808a6df00ab0ab00fc00b0c4fab60c0f04a0001ff0fc00236df0e0 92))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zst : List Zj := (Zgd ++ Zge)
set_option maxRecDepth 16384 in
lemma Zsu : Zd Zg Zst := (Za ZoH ZoJ)
def Zsv : List Zj := [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]
def Zsw : List Nat := [1688,4031,772,3884,2178,1296,1917,1219,15682657,3323,847,3121,841,3313,15178272,16642956]
set_option maxHeartbeats 0 in
lemma Zsx : Zd Zg Zsv := capStepP Zsw (by decide +kernel) Zsu (Zn 59 22 0 (Zb Zk 36 (unW 0xac01efac01ef04f65ff3f65f04fc7f2cddf08fb5ff3f65f04f69fcd8cd8c5f867fa0f80bce6df70b770b70bd8f0b8 6))) (by decide +kernel)
lemma Zsy : Zd Zg [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := Zsx

def T_raw : Nat := 6196109759511015424
def wit : Circuit := ⟨[⟨.or, [1,5]⟩, ⟨.and, [4,0]⟩, ⟨.or, [4,3]⟩, ⟨.and, [6,3]⟩, ⟨.or, [2,1]⟩, ⟨.not, [7]⟩, ⟨.and, [11,4]⟩, ⟨.and, [10,8]⟩, ⟨.and, [11,5]⟩, ⟨.or, [14,13]⟩, ⟨.not, [9]⟩, ⟨.or, [16,12]⟩, ⟨.and, [17,15]⟩], 18⟩
lemma wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
lemma wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := Zkb wit_legal (by decide +kernel)
lemma upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
lemma lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact ZdX (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 12) (p1 := 14) (p2 := 30) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change ZN true stop_R stop_T 10; exact stop_L) (by decide) Zsy h hlt

end PEqualNP.Outside.V_meta_128675__k13_aux

theorem PEqualNP.Outside.V_meta_128675__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196109759511015424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196109759511015424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128675__k13_aux.upper, PEqualNP.Outside.V_meta_128675__k13_aux.lower⟩
