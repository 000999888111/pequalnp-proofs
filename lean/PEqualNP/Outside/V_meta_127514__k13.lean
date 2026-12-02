import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127514__k13_aux
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez, as used in the merged V_meta_127264__k13.lean
   (odinfree). Namespace and row payload changed. Counted-NOT split (ZJ, ZcM, ZdO) added. -/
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
def ZbY (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
lemma ZX {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
lemma Zjm {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (ZbY d) b a := by
  rcases ZX h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, ZbY, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
lemma Zqi {u d} (h : allowed u d) : allowed u (ZbY d) ∧ ZbY (ZbY d) = d := by
  rcases ZX h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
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
private lemma Zdq {u target k S} (h : ZT u target k S) : ∀ a ∈ S, proper a := by
  induction h using ZT.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma Zqj {u target k S} (h : ZT u target k S) : S.card ≤ k + 1 := by
  induction h using ZT.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma Zap (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma ZaA (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma Zah (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma Zar (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
lemma Zam {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
lemma ZbB (a : Sig) : nrm false a = a := rfl
lemma Zuq (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, Zah, Bool.not_true]
lemma Zqk {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
lemma Zjn (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
lemma ZkE (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, Zah, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, Zjn]
lemma Zcb {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
lemma ZkT {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact Zcb h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
lemma ZaN (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
lemma Zql (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply Zam
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ZaN, ha, hb, Zar, Zah, Bool.and_true, Bool.and_false,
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
def ZaF (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma Zjo (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Zam <;> intro i <;>
    simp only [Zar, Zap, ZaA, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma Zsj : neg zero = one ∧ neg one = zero := by decide
private lemma Zcx {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma ZkF {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := Zjo a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := Zjo b
  by_cases he : a = b
  · subst b
    left
    rcases ZX hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases Zcx ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases ZX hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases ZX hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases Zcx hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases ZX hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases ZX hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
lemma Zdr (a : Sig) : nrm true a ≠ one := by
  intro h
  have := Zuq a
  rw [h, ZaA] at this
  exact Bool.noConfusion this
lemma Zhw {u w a b} (d : Bool) (ha : ZaF u w a) (hb : ZaF u w b) :
    ZaF u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := ZkF (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold ZaF
    simp only [ZbB] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := Zql d a b
    unfold ZaF
    rw [eq]
    exact ZkF e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨Zdr a, Zdr b⟩)
lemma ZaP {u w} {v : Sig} (h : v = zero ∨ v = one) : ZaF u w v := by
  refine Or.inr fun hp => ?_
  have := ZkT hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma ZcN {u} (w : List Sig) (i : Nat) : ZaF u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact ZaP (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
lemma Zsk {w a} (h : ZaF true w a) : ZaF true w (neg a) := by
  unfold ZaF
  rwa [ZkE]
def ZM (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma Zsl (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ZM g = false) :
    ZaF u (w.map (nrm u)) (gv w g) ∨ (ZM g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : ZaF u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply Zam
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ZaN, ZaA, Bool.and_true]; simp only [ite_true, ZaN, Zap, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (ZaP (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (ZcN w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact Zhw d (ZcN w i) (ZcN w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact ZaP (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, Zsj]))
    | cons i l => exact Zsk (ZcN w i)
private lemma Zqm {u target} {w : List Sig} {z : Sig} {k S c} (h : ZT u target k S)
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
    · have hp := Zdq h z hm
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
private lemma Zqn (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (Zap _).symm
  | some a => rfl
private lemma Zur (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, Zqn]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact ZaA _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [ZaN]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact Zap _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [ZaN]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [Zah, Zap]
    | cons a l => exact Zah _ _
private lemma Zjp (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, Zur i g w (hg g (List.mem_cons_self ..))]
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
def Zo {R} (u : Bool) (pool : List (Zy R)) (v : Zy R) : Prop :=
  v ∈ pool ∨ ZA v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Zy R)) := ∀ a ∈ xs, Zo u pool a
def ZH {R} (u : Bool) (roots : List (Zy R)) : Nat → List (Zy R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Zy R)) (a b : Zy R), ZH u roots p bank ∧ Zo u bank a ∧
      Zo u bank b ∧ c = combine op a b :: bank
lemma ZH.start {R u} {roots : List (Zy R)} : ZH u roots 0 roots := rfl
lemma ZH.two {R u} {roots : List (Zy R)} {p bank a b} (op : Bool) (h : ZH u roots p bank)
    (ha : Zo u bank a) (hb : Zo u bank b) : ZH u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
lemma ZH.ind {R u} {roots : List (Zy R)} {motive : ∀ p bank, ZH u roots p bank → Prop}
    (start : motive 0 roots ZH.start)
    (two : ∀ {p bank a b} (op : Bool) (h : ZH u roots p bank) (ha : Zo u bank a)
      (hb : Zo u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (ZH.two op h ha hb))
    {p bank} (h : ZH u roots p bank) : motive p bank h := by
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
lemma Zbg {R} (a : Zy R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
lemma Zhx {R} (a : Zy R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
lemma Zav {R} {a : Zy R} (h : ZA a) : ZA (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma ZaL {R} (a : Zy R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
lemma ZdD {R} (a : Zy R) : cost (inv a) = cost a := by
  have : ZA (inv a) ↔ ZA a := ⟨fun h => ZaL a ▸ Zav h, Zav⟩
  by_cases h : ZA a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬ZA (inv a) from fun x => h (this.mp x), ite_false]
lemma ZaO {R u} {bank : List (Zy R)} {a} (hu : u = true) (h : Zo u bank a) : Zo u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (ZaL a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (Zav h))
  · exact Or.inl h
lemma Ziq {R} {a b : Zy R} (op) (h : ZA a) (g : ZA b) : ZA (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
lemma Zir {R u} (op) {a b : Zy R} {bank}
    (h : ZA a ∨ ZA b) (ha : Zo u bank a) (hb : Zo u bank b) : Zo u bank (combine op a b) := by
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
lemma ZaB {R u} {bank v} (w : Zy R) (h : Zo u bank v) : Zo u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
lemma ZkU {R u} (roots : List (Zy R)) {p bank a b} (op) (hp : ZH u roots p bank)
    (ha : Zo u bank a) (hb : Zo u bank b) :
    ∃ q next, ZH u roots q next ∧ Zo u next (combine op a b) ∧
      (∀ v, Zo u bank v → Zo u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : ZA a ∨ ZA b
  · refine ⟨p, bank, hp, Zir op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : ZA a <;> by_cases cb : ZA b
    · simp only [cost, ca, cb, Ziq op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ZA a := fun h => c (Or.inl h)
    have cb : ¬ZA b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ZH.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => ZaB _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
lemma ZdP {R u} {bank : List (Zy R)} {d a b} (hd : allowed u d) (ha : Zo u bank a) (hb : Zo u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Zo u bank x ∧ Zo u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases ZX hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, ZaO hu hb, rfl, ZdD b⟩
  · exact ⟨false, inv a, b, rfl, ZaO hu ha, hb, ZdD a, rfl⟩
lemma Zds {R u} (roots : List (Zy R)) {p bank a b} (d) (hd : allowed u d) (hp : ZH u roots p bank)
    (ha : Zo u bank a) (hb : Zo u bank b) :
    ∃ q next, ZH u roots q next ∧ Zo u next (comb d a b) ∧
      (∀ v, Zo u bank v → Zo u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := ZdP hd ha hb
  rw [e, ← cx, ← cy]
  exact ZkU roots op hp hx hy
lemma Zaw {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
lemma contraction {R u} {goal : Zy R} (nc : ¬ZA goal) {s ws}
    (h : Run u goal s ws) (roots : List (Zy R)) {p bank}
    (hp : ZH u roots p bank) (hs : supply u bank ws) :
    ∃ q next, ZH u roots q next ∧ Zo u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := Zds roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases Zaw hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Zaw hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := Zhx a (kept kb b rest) ka
    have hlen' := Zhx b rest kb
    rw [Zbg] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [Zbg, Zbg]
    omega
def observe (a : Sig) : Zy Row := fun r => bit r a
def table (f : Zy Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
lemma Zax (f : Zy Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma Zbj (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact Zax (observe v) ⟨j, hj⟩
lemma Zis (f : Zy Row) : observe (table f) = f := by funext r; exact Zax f r
lemma ZkG (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact Zah _ _
lemma ZgA (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, Zar, comb]; split_ifs <;> rfl
lemma Zcc {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
lemma ZaC {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
lemma ZaM (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma ZaG (a b : Sig) (U : Finset Sig) :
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
lemma Zsm {u} {T : Sig} {k S} (h : ZT u T k S) (v : List Sig)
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
    have bm := ZaC kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := ZaC ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [ZaM, ZaM, er]
      exact ZaG a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, Zcc, Zcc, ZgA] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
lemma Zqo (f : Zy Row) : table (inv f) = neg (table f) := by
  rw [← Zbj (neg (table f)), ZkG, Zis]
lemma Zkp (d : Bool) (f g : Zy Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply Zam; intro r; rw [Zax, ZaN, Zax, Zax]; cases d <;> rfl
lemma Zbk {u} {bank : List (Zy Row)} {a} (h : Zo u bank a) :
    ZaF u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply ZaP
    cases b
    · exact Or.inl (Zam fun i => (Zax _ i).trans (Zap i).symm)
    · exact Or.inr (Zam fun i => (Zax _ i).trans (ZaA i).symm)
  · have := Zqo a
    refine Or.inl ?_
    rw [← ZkE, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
lemma ZgB {u} {roots : List (Zy Row)} {p bank}
    (h : ZH u roots p bank) {T k S} (run : ZT u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ ZT u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using ZH.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, Zkp] at sub
    have rep := Zhw d (Zbk ha) (Zbk hb)
    obtain ⟨k', S', hk, run', sub'⟩ := Zqm (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def Zac (a : Sig) : Bool := !(bit 0 a)
lemma Zus {u} {w : List Sig} (h : w.all Zac = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact Zqk (by have hw := List.all_eq_true.mp h a ha; simp only [Zac, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
lemma ZkV {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : Zac T = true) (nR : roots.all Zac = true)
    (h : ZH u (roots.map observe) p bank) (hit : Zo u bank (observe T)) :
    ∃ k S, k ≤ p ∧ ZT u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := Zbk hit
  rw [Zbj] at hm
  unfold ZaF at hm
  rw [Zqk (by simp only [Zac, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := ZgB h (ZT.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, Zbj, List.map_id']
  rw [e, Zus nR] at hs
  exact hs
lemma ZaV {u T k S} (h : ZT u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using ZT.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [Zar, Zar, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
lemma Zjq {u T k S} (h : ZT u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := ZaV h diff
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
    · rw [Zar] at hp hn
      subst none
      rcases ZX hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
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
def ZtA (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ZH u (roots.map observe) p bank → Zo u bank (observe T) → L ≤ p
def ZD (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬ZT u T k S
def ZcA (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
lemma ZdE {u roots T L} (hp : proper T) (nT : Zac T = true) (nR : roots.all Zac = true)
    (essential : ∀ a ∈ roots, ZcA T roots a)
    (noRun : ZD u T L roots.toFinset) : ZtA u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := ZkV hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact Zjq run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
lemma ZaW {v : Sig} (hv : proper v) : ¬ZA (observe v) := by
  rintro ⟨b, h⟩
  have hr : ZaF false [] v := by
    apply ZaP
    cases b
    · exact Or.inl (Zam fun i => (congrFun h i).trans (Zap i).symm)
    · exact Or.inr (Zam fun i => (congrFun h i).trans (ZaA i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
lemma Zqp (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
lemma ZkW (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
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
lemma ZE (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
lemma ZR (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
lemma Zak (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
lemma ZaQ (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
lemma nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
lemma ZaH (w p : Nat) : ZcB w (Nat.pow 2 p) = w.testBit p := by
  unfold ZcB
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
lemma ZgC (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply Zam; intro r; rw [Zar, ZE, ZE, ZE]
  by_cases h0 : o = 0
  · subst h0; exact ZR a b _
  by_cases h1 : o = 1
  · subst h1; exact Zak a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [ZaQ, ZR]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [ZaQ, ZR]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
lemma Zsn (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
lemma Zqq : W full = one := by
  apply Zam; intro r; rw [ZE, ZaA]; revert r; decide +kernel
lemma ZcO {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def Zad (R : List Nat) : List Sig := R.map fun i => W (xN i)
def ZN (u : Bool) (R : List Nat) (T L : Nat) : Prop := ZtA u (Zad R) (W T) L
def Zw (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (Zad R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev ZAN (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ Zac (W T) = true ∧ (Zad R).Nodup ∧ (Zad R).all Zac = true ∧
  (∀ a ∈ Zad R, ZcA (W T) (Zad R) a) ∧ proper (W T)
lemma ZbC {T R E} (h : Zw T R E = true) : ZAN T R := by
  simp only [Zw, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ Zad R, ZcA (W T) (Zad R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [ZE, ZE]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [ZE, ZE]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (ZE 0 T).trans h0; simp only [Zac, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (ZE 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [Zac, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, Zap, Zap] at hd; exact hd rfl
      · intro hh; rw [hh, ZaA, ZaA] at hd; exact hd rfl
lemma ZAO {u T R E K} (hB : Zw T R E = true) (h : ZD u (W T) K (Zad R).toFinset) :
    ZN u R T (K + 1) := by
  have b := ZbC hB
  exact ZdE b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
lemma Zbn : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def Zai (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma Zbh {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
lemma Zqr {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (Zai ws a b d ka kb).length ≤ cap →
      ZD u T (cap - 1) (Zai ws a b d ka kb).toFinset) :
    ZD u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using ZT.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := Zdq tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, Zbh (hn.erase _) b, Zbh hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [ZaM, ZaM, er, he, her]
      exact ZaG a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := ZaC kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (Zai ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ZaC ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (Zai ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := Zqj tail
    have len : (Zai ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Zcd (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def Zaa (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def ZP (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def ZZ (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
lemma Zce (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((ZZ rest a b z ka kb).map W).toFinset = (Zaa rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [ZZ, Zaa, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
lemma ZdQ (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (ZZ rest a b z ka kb).length = (Zaa rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [ZZ, Zaa, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
lemma ZkX {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ ZZ rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [ZZ, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
lemma Zhy {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (Zaa rest a b z ka kb).Nodup) :
    ((ZZ rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((ZZ rest a b z ka kb).map W).toFinset.card = (Zaa rest a b z ka kb).length := by
    rw [Zce, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, ZdQ]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
lemma Zbu : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (Zbu h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
lemma Zjr {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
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
lemma Zhz {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := Zjr h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => ZcO (h2 x hx) (h2 y hy) e⟩
def Zr (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ZD u (W T) k (s.map W).toFinset
lemma Zq (u T k) : Zr u T k [] := fun _ h => by cases h
private lemma Zas {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || ZP z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || ZP z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact Zqq))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
lemma Zs {u R T E K W'} (hB : Zw T R E = true) (hI : Zr u T K W')
    (h : W'.contains (R.map xN) = true) : ZN u R T (K + 1) := by
  apply ZAO hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [Zad, List.map_map, Function.comp_def] using this
def Zn {R S : Type} (rows : S → R) (a : Zy R) : Zy S := fun r => a (rows r)
lemma Zit {R S : Type} (rows : S → R) (k : Bool) (a : Zy R) (ws) :
    (kept k a ws).map (Zn rows) = kept k (Zn rows a) (ws.map (Zn rows)) := by cases k <;> rfl
lemma Zbl {R S : Type} (rows : S → R) (d) (a b : Zy R) :
    Zn rows (comb d a b) = comb d (Zn rows a) (Zn rows b) := by unfold comb; split_ifs <;> rfl
lemma Zjs {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (Zn rows goal) s (ws.map (Zn rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, Zit, Zbl] at ih ⊢; exact Run.two op hd ka kb ih
lemma ZdR {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬ZA (Zn rows goal)) {roots : List (Zy S)} {p bank L}
    (hp : ZH u roots p bank) (hs : supply u bank (ws.map (Zn rows)))
    (hl : ∀ q bs, ZH u roots q bs → Zo u bs (Zn rows goal) → L ≤ q) :
    L + mass (ws.map (Zn rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (Zjs rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev ZB := Nat × Nat × List Nat × Bool
def Zc (u : Bool) (R : List Nat) (T : Nat) (s : ZB) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ Zad R, Zo u (roots.map observe) (Zn f (observe a))) ∧
    ¬ZA (Zn f (observe (W T))) ∧
    ∀ p bank, ZH u (roots.map observe) p bank → Zo u bank (Zn f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def ZdS : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && ZdS xs
lemma Zqs {l : List Nat} (h : ZdS l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [ZdS, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def Zbo : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => Zbo vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
lemma Zcf (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
lemma Zso (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    Zbo vs w r < 64 := by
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
lemma Zbv (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (Zbo vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [Zbo, ih _ _ hni, Zak, Zcf, decide_eq_false hne, Bool.and_false, Bool.or_false]
lemma Zjt (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (Zbo vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [Zbo, List.getElem_cons_zero]
      rw [Zbv vs _ _ v hv_not, Zak, Zcf, hw v (List.mem_cons_self ..), ZkW, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [Zbo, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [Zak, Zcf, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def Zju (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  ZdS vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := Zbo vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
lemma Zm {u R T E R' E' G d L vs w flip} (_hB : Zw T R E = true) (hB' : Zw G R' E' = true)
    (hL : ZN u R' G L) (h : Zju u R T R' G d vs w flip = true) : Zc u R T (d, L, vs, flip) := by
  have b' := ZbC hB'
  simp only [Zju, Zqp, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := Zqs hnd
  let f : Row → Row := fun r => ⟨Zbo vs w r.val, Zso vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := ZE _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ Zad R, Zo u ((Zad R').map observe) (Zn f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : Zn f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, ZE, Zbn ⟨vs[j], hi6⟩ (f r), Zbn ⟨j, hj6⟩ r]
        exact Zjt vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : Zn f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, Zbn ⟨i, hi6⟩ (f r)]
        exact Zbv vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, Zad R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : Zn f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZE]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact ZaW b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zn f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZE]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => ZaW b'.2.2.2.2.2 (by rw [← ZaL (observe (W G))]; exact Zav hc)
  · cases flip
    · have obs : Zn f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZE]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zn f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZE]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := ZaO hu ha
      rw [ZaL] at ha'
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
def Zjv (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => Zjv u (bif Zcd u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def Zjw (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Zy Row := Zn f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Zy Row)) (P : List Nat) : Prop := ∀ v ∈ P, Zo u bank (RF f v)
lemma Zbw (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := ZE _ _
lemma ZgD {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [ZE] at h; rw [Zbw, Zbw]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
lemma ZgE {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [Zbw]; exact Nat.zero_testBit _
lemma Zqt {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
lemma ZxT {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [ZE] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [Zbw, Zbw]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
lemma ZkY {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : ZA (RF f v) := by
      rw [← ZgD dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, ZgE]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, Zqt dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
lemma ZAP {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Zo u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← ZgD dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, ZgE]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, Zqt dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, ZxT dom] at e
    have e' := ZaO hu e; rwa [ZaL] at e'
lemma Zqu {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : Zcd u o = true) (hr : ZH u roots p bank) (hP : PS u f bank P)
    (ha : Zo u bank (RF f a)) (hb : Zo u bank (RF f b)) :
    ∃ next, ZH u roots (p + 1) next ∧ PS u f next P ∧ Zo u next (RF f (nb o a b)) ∧ ∀ v, Zo u bank v → Zo u next v := by
  obtain ⟨e, he, heq⟩ := Zsn u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [ZgC, heq, ZgA, Zbl]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := ZdP (d := e) he ha hb
  refine ⟨_, ZH.two op hr hx hy, fun v hv => ZaB _ (hP v hv), ?_, fun v hv => ZaB _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
lemma ZkH {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Zo u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, ZgE⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
lemma Zqv {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : ZH u roots p bank)
    (hP : PS u f bank P) : ∃ next, ZH u roots (p + cs.length) next ∧ PS u f next (Zjv u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, ZH u roots (p + 1) next ∧ PS u f next (bif Zcd u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : Zcd u c.1
      · refine ⟨_, ZH.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => ZaB _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := Zqu c.1 _ _ ho hr hP (ZkH hP c.2.1) (ZkH hP c.2.2)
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
def Zan (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then Zan u d P vs (Nat.add acc 1)
    else if avD u d P m then Zan u d P vs acc
    else none
def ZbD (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def ZgF (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : ZQ) : Bool :=
  match Zan u c.1 c.2.2.2 rest 0 with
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
lemma Zbx {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Zo u bank (RF f v) :=
  ZAP dom hP (by simpa only [av, avD] using h)
lemma Zbp {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), Zan u d P l acc = some s0 →
      (∀ v ∈ l, Zo u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [Zan, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold Zan at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := Zbp dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Zbx dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := Zbp dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Zbx dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
lemma ZkI {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, Zbg]; exact Nat.add_le_add (ZkY dom v) ih
lemma ZhA {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Zy Row)) :
    ZbD d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [ZbD, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (ZkY dom a) _
lemma ZkJ (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zaa rest a b z ka kb).map observe).map (Zn f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [Zaa, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def ZbV (u : Bool) (_R : List Nat) (T : Nat) (c : ZQ) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Zy Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬ZA (Zn f (observe (W T))) ∧ ZH u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, ZH u (roots.map observe) p bank → Zo u bank (Zn f (observe (W T))) → c.2.1 ≤ p
lemma Zqw {u R T c k rest a b o ka kb} (hc : ZbV u R T c) (ho : Zcd u o = true)
    (nd : (Zaa rest a b (nb o a b) ka kb).Nodup)
    (h : ZgF u k rest a b (nb o a b) ka kb c = true) :
    ZD u (W T) k (Zaa rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold ZgF at h
  cases hr0 : Zan u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := Zbp dom hP rest 0 s0 hr0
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
        (sumc c.1 rest + cn c.1 (nb o a b)) + (ZbD c.1 ka a + ZbD c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = ZbD c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = ZbD c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ZH u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Zo u bank' (RF f (nb o a b)) ∧
        (∀ v, Zo u bank v → Zo u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (ZbD c.1 ka a + ZbD c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := Zqu o a b ho hr hP (Zbx dom hP ha') (Zbx dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, Zbx dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((Zaa rest a b (nb o a b) ka kb).map observe).map (Zn f)) := by
      rw [ZkJ]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Zo u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact Zbx dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact Zbx dom r2 (hka rfl)
        · exact kb' v hv
    have bound := ZdR f (Zsm run _ nd rfl) nc r1 supp lo
    rw [ZkJ, Zbg] at bound
    have m1 := ZhA dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := ZhA dom kb b (rest.map (RF f))
    have m3 := ZkI dom rest
    have m4 := ZkY dom (nb o a b)
    omega
def ZK (u : Bool) (Z : List ZB) (c : Nat × List (Nat × Nat × Nat)) : ZQ :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, Zjv u (Zjw s.1 s.2.2.1) c.2)
lemma Zu {u R T} {Z : List ZB} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, Zc u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ZK u Z), ZbV u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (Zjw (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [ZgD dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := Zqv q.2 (ZH.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [ZK, Nat.zero_add] using b1, b2, lo⟩
def Zbc (_l : List Nat) (v : Nat) : Nat := v
lemma Zqx : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (Zbc l a) = W (Zbc l b) → W a = W b := by
  intro l hl a b h
  exact h
def Ziu (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
lemma ZkZ {u T k} (l : List Nat) (hT : Ziu T l = true) (s : List Nat)
    (h : ZD u (W T) k ((s.map (Zbc l)).map W).toFinset) : ZD u (W T) k (s.map W).toFinset := by
  rw [show (s.map (Zbc l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def Zx (q : KwD) : KwM := q
def Zla (_T : Nat) (_q : KwD) : Bool := false
def Zqy (_l : List Nat) (_q : KwM) : Bool := false
lemma Zsp {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : Zla T q = true) (h : Zqy l (Zx q) = true) : ZD false (W T) k (l.map W).toFinset := by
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
lemma ZgG (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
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
lemma Zbd {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
lemma ZaI (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := ZgG b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
lemma Zdt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
lemma Zjx {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [ZR, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
lemma Zdu {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← Zjx hv]
  rw [ZaI, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
lemma ZaX {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
def Zae (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif ZcB w m then blkM else 0) (Nat.mul (Zae blkM pow2N w ms) pow2N)
lemma Zjy (N w : Nat) : ∀ P : List Nat,
    Zae (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, Zae, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := Zjy N w ps
    simp only [List.map_cons, Zae, List.length_cons, Nat.succ_mul, ZaH]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change Zae (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
lemma Zjz (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (Zae (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, Zae, Zak, ZaH]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (Zae (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (Zae (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show Zae (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          Zae (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (Zae (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show Zae (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        Zae (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact Zjz N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def ZO (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif ZcB w m then 1 else 0) (Nat.mul (ZO w ms) 2)
lemma ZbW (w : Nat) : ∀ Q : List Nat, ZO w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, ZO, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := ZbW w qs
    simp only [List.map_cons, ZO, List.length_cons, Nat.pow_succ, ZaH]
    change ((bif w.testBit q then 1 else 0) ||| (ZO w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
lemma Zdv (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (ZO w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, ZO, Zak, ZaH]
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
      exact Zdv w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
lemma ZgH {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ZD uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := ZaX hlt hne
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
      (by rw [ZE]; exact hpi.2) (by rw [ZE]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [ZE] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := ZaV run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZE, ZE, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [ZE, ZE]; exact hw0 x hx
def Zcg : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: Zcg 15 [x] xs
  | n + 1, acc, x :: xs => Zcg n (x :: acc) xs
def Zf (l : List α) : List (List α) := Zcg 16 [] l
lemma Zqz {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ Zcg k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold Zcg at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold Zcg at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold Zcg at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
lemma ZqA {l b : List α} {x : α} (hb : b ∈ Zf l) (hx : x ∈ b) : x ∈ l := by
  rcases Zqz hb hx with h | h
  · cases h
  · exact h
def Zbq (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
lemma ZcE {l : List α} {i : Nat} {x : α} (h : Zbq (Zf l) i = some x) : x ∈ l := by
  unfold Zbq at h
  cases hb : nth (Zf l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact ZqA (Zbu hb) (Zbu h)
abbrev ZI := List ZQ × List KwD × List (List Nat) × List Nat × List Nat
def ZI.cuts (t : ZI) : List ZQ := t.1
def ZI.kws (t : ZI) : List KwD := t.2.1
def ZI.perms (t : ZI) : List (List Nat) := t.2.2.1
def ZI.mts (t : ZI) : List Nat := t.2.2.2.1
def ZI.xts (t : ZI) : List Nat := t.2.2.2.2
def ZdT (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List ZQ)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match Zbq cuts i with
    | some c => ZgF u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match Zbq kwms (Nat.sub i n0) with
      | some q => Zqy (ZZ rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), Zbq nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := ZZ rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => ZP w s) else kd.all (fun w => ZP (Zbc l w) s))
    | _, _ => false
def ZS : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match ZS ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def Zbr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZQ)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if ZdT u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def ZY (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZQ)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match Zbr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match Zbr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match Zbr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  Zbr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def Zay (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZQ)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZP z0 s then some hs
      else ZY true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || ZP z1 s then some hs1
      else ZY true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || ZP z2 s then some hs2
      else ZY true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || ZP z3 s then some hs3
    else ZY true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZP z0 s then some hs
      else ZY false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || ZP z1 s then some hs1
    else ZY false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def ZdF (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZQ)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match Zay u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => ZdF u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def ZgI (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZQ)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match ZdF u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => ZgI u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def ZxU (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := Zae blkM pow2N w PM
  let vw := Nat.mul (ZO w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def Zlb (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZQ)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(ZP T s)) then none
  else
    let winfo := s.map (ZxU u blkM pow2N repM allM PM QM)
    ZgI u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (ZS winfo) 0 hs
def ZbE (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZQ)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match Zlb u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => ZbE u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev ZG (u : Bool) (R : List Nat) (T : Nat) (t : ZI) : Prop :=
  (∀ c ∈ t.cuts, ZbV u R T c) ∧ t.kws.all (Zla T) = true ∧ t.perms.all (Ziu T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def ZdU (T : Nat) (t : ZI) : Bool :=
  t.kws.all (Zla T) && t.perms.all (Ziu T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
lemma Zz {u R T t} (hc : ∀ c ∈ t.cuts, ZbV u R T c) (h : ZdU T t = true) : ZG u R T t := by
  simp only [ZdU, Zqp, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
lemma Zlc {u R T t k next o rest a b ja jb i} (ht : ZG u R T t)
    (hn : ∀ s ∈ next, ZD u (W T) k (s.map W).toFinset)
    (ho4 : Zcd u o = true) (nk : (Zaa rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ ZZ rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : ZdT u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next) rest a b (nb o a b) ja jb i = true) :
    ZD u (W T) k (Zaa rest a b (nb o a b) ja jb).toFinset := by
  unfold ZdT at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : Zbq (Zf next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ ZZ rest a b (nb o a b) ja jb, ZP (Zbc l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (Zbu hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [Ziu, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← Zce]
          apply ZkZ l hsym
          have hsub : (((ZZ rest a b (nb o a b) ja jb).map (Zbc l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((ZZ rest a b (nb o a b) ja jb).map (Zbc l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (Zbc l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, Zqx l hlt5 he⟩
            exact hgen _ (Zhy nk)
          have hcard : (s.map W).toFinset.card ≤ (((ZZ rest a b (nb o a b) ja jb).map (Zbc l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (ZcE hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : Zbq (Zf (t.kws.map Zx)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← Zce]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (ZcE hg)
          have hqok : Zla T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (ZZ rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [ZdQ]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [Zaa, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact Zsp (Zhy nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : Zbq (Zf t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact Zqw (ht.1 q (ZcE hg)) ho4 nk hi
def ZaR (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ZL (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
lemma ZdV (u : Bool) (P Q : List Nat) : ZL u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
lemma ZV {u P Q m1 m2 l1 l2} (h1 : ZL u P Q m1 l1) (h2 : ZL u P Q m2 l2) :
    ZL u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [Zak, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
lemma Zaz {u P Q x} (hx : ZaR u P Q x) : ZL u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
lemma Zut (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (ZO w (Q.map (Nat.pow 2))) (ZU Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    ZaR u P Q (w, Zae (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (Zae (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (Zae (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := Zae (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (ZO w (Q.map (Nat.pow 2))) (ZU N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := Zjy N w P
  have hvw : vw < 2 ^ (M * N) := ZcC N M (ZO w (Q.map (Nat.pow 2))) (ZbW w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact Zdt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := Zjz N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [ZcD N M (ZO w (Q.map (Nat.pow 2))) (ZbW w Q) i j hi hj, Zdv w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, Zdu hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, ZR, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, ZaQ, etu, etv']
    simp only [↓reduceIte]
lemma ZhB (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, ZaR u P Q x) →
    ZL u P Q ((ZS ws).headD 0) (ws.map Prod.fst)
  | [], _ => ZdV u P Q
  | x :: xs, hxs => by
    have ih := ZhB u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := Zaz (hxs x (List.mem_cons_self ..))
    unfold ZS
    cases hs : ZS xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [Zak, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact ZV hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using ZV hx ih
lemma ZdW {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ZL u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
lemma ZdX {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ZL u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ Zdt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [ZR, Zdu hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [ZaQ, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
lemma Zat (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (Zaa rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [Zaa, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
lemma Zch {u : Bool} {R : List Nat} {T0 : Nat} {t : ZI} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : ZG u R T0 t) (hn : ∀ sx ∈ next, ZD u (W T0) k (sx.map W).toFinset)
    (ho4 : Zcd u o = true) (nk : (Zaa (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ ZZ (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : ZL u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (Zaa (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : Zbr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    ZD u (W T0) k (Zaa (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold Zbr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : ZdT u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact Zlc ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact ZgH ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
lemma ZjA {u : Bool} {R : List Nat} {T0 : Nat} {t : ZI} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : ZG u R T0 t) (hn : ∀ sx ∈ next, ZD u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : ZL u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : ZL u t.mts t.xts kaM [a]) (hkb : ZL u t.mts t.xts kbM [b])
    (hkz : ZL u t.mts t.xts kz [nb o a b])
    (hchk : ZY u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    ZD u (W T0) k (Zaa (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : Zcd u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [Zcd, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (Zaa (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := ZaC jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, ZaC ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases Zaw hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases Zaw h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ ZZ (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases ZkX hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold ZY at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := Zf t.cuts
  set kwms := Zf (t.kws.map Zx)
  set nx := Zf next
  set m0 := Nat.lor kRest kz
  cases h1 : Zbr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : Zbr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : Zbr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact Zch ht hn opk nk sub rlen_eq hfit (ZV hkR hkz) (Zat (prefWs ++ bsWs) a b z false false) hchk
        · exact Zch ht hn opk nk sub rlen_eq hfit (by have h := ZV (ZV hkR hkz) hkb; rwa [List.append_assoc] at h) (Zat (prefWs ++ bsWs) a b z false true) h3
        · exact Zch ht hn opk nk sub rlen_eq hfit (by have h := ZV (ZV hkR hkz) hka; rwa [List.append_assoc] at h) (Zat (prefWs ++ bsWs) a b z true false) h2
        · exact Zch ht hn opk nk sub rlen_eq hfit (by have h := ZV (ZV hkR hkz) (ZV hka hkb); rwa [List.append_assoc] at h) (Zat (prefWs ++ bsWs) a b z true true) h1
lemma Zkq {u : Bool} {R : List Nat} {T : Nat} {t : ZI} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : ZG u R T t) (hn : ∀ sx ∈ next, ZD u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : ZaR u t.mts t.xts (a, ua, va, kaM)) (hb : ZaR u t.mts t.xts (b, ub, vb, kbM))
    (hkR : ZL u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : Zay u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    ZD u (W T) k (Zaa (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    ZjA ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (Zaz ha) (Zaz hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold Zay at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZP (Nat.land a b) s then some hs
        else ZY false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := Zas hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZP (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := ZdW (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [ZR, ZR, Zak, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ZR, ZR]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := Zas hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZP (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := ZdW (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [ZR, Zak, ZR, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [Zak, Zak]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZP (Nat.land a b) s then some hs
        else ZY true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZP (Nat.lor a b) s then some hs1
          else ZY true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZP (Nat.xor a (Nat.land a b)) s then some hs2
            else ZY true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := Zas hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZP (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := ZdX (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [ZR, ZR]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := Zas hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZP (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := ZdX (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [Zak, Zak]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := Zas hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZP (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := ZdX (u := true) (z := nb 2 a b) (@Zbd ua ub _ ha.1) (@Zbd va vb _ ha.2.1) (fun i j hi hj => by
              rw [ZaI, ZaI, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [ZaQ, ZR, ZaQ, ZR]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := Zas hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || ZP (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := ZdX (u := true) (z := nb 3 a b) (@Zbd ub ua _ hb.1) (@Zbd vb va _ hb.2.1) (fun i j hi hj => by
              rw [ZaI, ZaI, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [ZaQ, ZR, ZaQ, ZR]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
lemma ZkK {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZQ)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaR u P Q x) → ZL u P Q prefK prefWs →
    ZdF u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (ZS ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      ZL u P Q kRest (pW ++ bW) ∧
      Zay u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaR u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, ZaR u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := ZhB u P Q tl htl
      unfold ZdF at hgo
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
        have hsf_cov : ZL u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := ZV hkP hsf_cov
        cases hpk_eq : Zay u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : ZL u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZV (Zaz hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : ZdF u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (ZS tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
lemma Zuu {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZQ)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaR u P Q x) → ZL u P Q prefK prefWs →
    ZgI u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (ZS ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZL u P Q kRest (pW ++ bW) ∧
        Zay u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZL u P Q kRest (pW ++ bW) ∧
        Zay u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaR u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, ZaR u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold ZgI at hgo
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
        cases hbk0 : ZdF u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : ZdF u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (ZS tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ZkK tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ZkK tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : ZL u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZV (Zaz hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : ZgI u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (ZS tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
lemma ZxV {u R T E t k next s hs hs_out} (hB : Zw T R E = true) (ht : ZG u R T t)
    (hn : ∀ sx ∈ next, ZD u (W T) k (sx.map W).toFinset)
    (h : Zlb u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next) s hs = some hs_out) :
    ZD u (W T) (k + 1) (s.map W).toFinset := by
  have b := ZbC hB
  unfold Zlb at h
  dsimp only at h
  cases hpre : asc s && !(ZP T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := Zhz ha
    have lt := (Zjr ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := ZcO (lt x hx) b.1 e; subst this
      have : ZP x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (ZxU u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (ZU t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, ZaR u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact Zut u t.mts t.xts (lt w hw)
    apply Zqr ndW hTm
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
    have hgo' : ZgI u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
        s [] winfo s (ZS winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := Zuu winfo s [] 0 hs hs_out hfst.symm hwinfo (ZdV u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        ZaR u t.mts t.xts (p1, u1, v1, k1) → ZaR u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ZL u t.mts t.xts kRest (pW ++ bW) →
        Zay u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ZD u (W T) k (Zaa (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact Zkq ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold Zai at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (ZgC d a c) fits
      have e : (Zai (s.map W) (W a) (W c) d ka kb).toFinset = (Zaa (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold Zai Zaa; rw [ZgC]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold Zai at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := Zqi hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [ZgC]; exact (Zjm hd _ _).symm) fits
      have e : (Zai (s.map W) (W a) (W c) d ka kb).toFinset = (Zaa (pW ++ bW) c a (nb (ZbY d) c a) kb ka).toFinset := by
        unfold Zai Zaa; rw [ZgC, Zjm hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
lemma ZcF {u R T E t k next} (hB : Zw T R E = true) (ht : ZG u R T t)
    (hn : ∀ sx ∈ next, ZD u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    ZbE u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next) Ws hs = true →
    Zr u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold ZbE at hl
    cases h1 : Zlb u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact ZxV hB ht hn h1
      · exact ZcF hB ht hn ss hs' hl st hst
def ZqB (t : ZI) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ZU t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ZF (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : ZI)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List ZQ)) (kwms : List (List KwM)) : Prop :=
  Zw T R E = true ∧ ZG u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = ZU t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = Zf t.cuts ∧ kwms = Zf (t.kws.map Zx)
lemma Zv {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : Zw T R E = true) (ht : ZG u R T t)
    (hc : ZqB t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    ZF u R T E t n0 n1 blkM M N pow2N repM allM PM QM (Zf t.cuts) (Zf (t.kws.map Zx)) := by
  simp only [ZqB, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
lemma Zj {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : ZF u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : Zr u T k next) (hnl : nl = next.length) (hnx : nx = Zf next)
    (h : ZbE u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    Zr u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact ZcF hB ht hI Wpart hs h
def ZdY (cs : List (List Nat)) (i : Nat) : Nat :=
  match Zbq cs i with | some v => v | none => 0
def ZjB : List Nat → List Nat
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
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: ZjB ws
def ZgJ (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => ZgJ v n (v :: acc)
def Zbs (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := ZdY pal b
      Zbs pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := ZdY pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        Zbs pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            Zbs pal prev n rest2 (ZgJ prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else Zbs pal prev n rest (ZgJ prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := ZdY pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            Zbs pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            Zbs pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            Zbs pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            Zbs pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def Zb (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  Zbs pal 0 tokens (ZjB ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ZW : List Sig := Zad [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (ZW.getD i.val zero)
lemma Zuv : List.ofFn (fun i : Fin 6 => ZW.getD i.val zero) = ZW := rfl
lemma sampled (r : Row) : List.ofFn (sample r) = ZW.map (bit r) := by rw [← Zuv, List.map_ofFn]; rfl
lemma ZqC : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
lemma ZhC (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (ZE r (xN 0)).trans (Zbn 0 r)
  | ⟨1, _⟩ => exact (ZE r (xN 1)).trans (Zbn 1 r)
  | ⟨2, _⟩ => exact (ZE r (xN 2)).trans (Zbn 2 r)
  | ⟨3, _⟩ => exact (ZE r (xN 3)).trans (Zbn 3 r)
  | ⟨4, _⟩ => exact (ZE r (xN 4)).trans (Zbn 4 r)
  | ⟨5, _⟩ => exact (ZE r (xN 5)).trans (Zbn 5 r)
lemma ZqD (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (ZhC r)
  rw [he]; exact ZqC r
lemma ZjC (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [ZE]; simp only [fOf, ZqD]
lemma ZkL (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates ZW).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← Zqn, Zjp _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def Ziv (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
lemma ZjD (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (Ziv b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [ZhC]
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
lemma Zkr (x : Fin 6 → Bool) :
    sample (Ziv (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [ZjD]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
lemma Zks {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates ZW).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates ZW).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← Zkr x]
  change (C.wires (List.ofFn (sample (Ziv (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← ZkL C h C.output (Ziv (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', ZjC]
lemma ZqE (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
lemma ZaD (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact ZqE g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma ZaY (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, ZM g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [ZM, h, Bool.true_eq_false] at this
private lemma ZdZ (gs : List Gate) (h : gs.countP ZM = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ ZM g = true ∧
      (∀ x ∈ pre, ZM x = false) ∧ (∀ x ∈ post, ZM x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : ZM g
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
      have hz0 : gs.countP ZM = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : ZM x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma ZbF (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma ZbG (p q : Nat) (hle : p &&& q = p) :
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
private lemma Zea {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma Zbm (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma ZjE (gs : List Gate) :
    gs.countP ZM + gs.countP (fun q => !ZM q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases ZM g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def Zld (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
def ZJ (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ ZJ T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        ZJ T n k (m - 1) (insert (neg a) U))
lemma ZJ.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, ZJ T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
lemma ZJ.stop' {T : Sig} (n k m : Nat) (hp : proper T) : ZJ T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
lemma ZJ.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : ZJ T n k m (insert (bin d a b) U)) :
    ZJ T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZJ.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : ZJ T n k m (insert (neg a) U)) : ZJ T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZJ.mono {T : Sig} : ∀ {n k m S}, ZJ T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → ZJ T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
lemma ZJ.proper_mem {T : Sig} {n k m S} (h : ZJ T n k m S) : ∀ x ∈ S, proper x := by
  refine ZJ.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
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
lemma ZJ.size {T : Sig} {n k m S} (h : ZJ T n k m S) : S.card ≤ k + 1 := by
  refine ZJ.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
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
lemma ZJ.diff {T : Sig} {n k m S} (h : ZJ T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine ZJ.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [Zar, Zar, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [Zah, Zah, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
lemma ZcP {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [Zar] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
lemma ZJ.markov {T : Sig} {n k m S} (h : ZJ T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine ZJ.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (ZcP hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (ZcP hd h12) (ZcP hd h23) (ZcP hd h34)⟩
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
        · rw [Zah, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [Zah, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this
noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (Zn f (observe s))
lemma ZaS (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (Zn f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
lemma ZcG (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (Zn f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
lemma Zaq (f : Row → Row) (a : Sig) :
    Zn f (observe (neg a)) = inv (Zn f (observe a)) := by
  rw [ZkG]; rfl
lemma ZJ.contract {T : Sig} {n k m S} (h : ZJ T n k m S) (f : Row → Row)
    (nc : ¬ZA (Zn f (observe T))) :
    ∀ {roots : List (Zy Row)} {p bank}, ZH true roots p bank →
      (∀ s ∈ S, Zo true bank (Zn f (observe s))) →
      ∃ q next, ZH true roots q next ∧ Zo true next (Zn f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine ZJ.ind (motive := fun k _ S => ∀ {roots : List (Zy Row)} {p bank}, ZH true roots p bank →
      (∀ s ∈ S, Zo true bank (Zn f (observe s))) →
      ∃ q next, ZH true roots q next ∧ Zo true next (Zn f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := Zds roots d (Or.inl hd) hp ha hb
    rw [← Zbl, ← ZgA] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Zo true n1 (Zn f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [ZcG f hu] at le2
    have m1 := ZaS f a (insert b U)
    have m2 := ZaS f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Zo true bank (Zn f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [Zaq]; exact ZaO rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [ZcG f hu, Zaq, ZdD] at le2
    have m1 := ZaS f a U
    exact ⟨q, nx, r2, hT, by omega⟩
def ZaJ (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
lemma Zeb {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply Zam; intro r; rw [Zah, ZE, ZE, ZaQ]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
lemma ZcQ {T Tp : Nat} (h : ZaJ T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [ZaJ, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, Zeb])
lemma ZhD {T Tp : Nat} (h : ZaJ T Tp = true) (f : Row → Row) {bank : List (Zy Row)}
    (ha : Zo true bank (Zn f (observe (W T)))) : Zo true bank (Zn f (observe (W Tp))) := by
  rcases ZcQ h with e | e
  · rwa [← e]
  · rw [e, Zaq] at ha
    have := ZaO rfl ha; rwa [ZaL] at this
lemma ZxW {T Tp : Nat} (h : ZaJ T Tp = true) (f : Row → Row)
    (nc : ¬ZA (Zn f (observe (W Tp)))) : ¬ZA (Zn f (observe (W T))) := by
  rcases ZcQ h with e | e
  · rwa [e]
  · rw [e, Zaq]; intro hc; exact nc (ZaL (Zn f (observe (W Tp))) ▸ Zav hc)
def Zby (k : Nat) (l : List Nat) (c : ZQ) : Bool :=
  match Zan true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma Zle (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
lemma Zsq {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : ZQ} (hc : ZbV true R Tp c) (hr : ZaJ T Tp = true)
    (nd : (l.map W).Nodup) (h : Zby k l c = true) : ∀ n m, ¬ZJ (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold Zby at h
  cases hr0 : Zan true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := Zbp dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Zo true bank (Zn f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (ZxW hr f nc) hreach hs
    have hb := lo q nx r2 (ZhD hr f hT)
    rw [Zle f nd] at le2
    have := ZkI dom l
    omega
def tbP (w r : Nat) : Bool := ZcB w (Nat.pow 2 r)
lemma ZqF (w r : Nat) : tbP w r = w.testBit r := ZaH w r
def ZcR (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma ZjF {T k m p q : Nat} {l : List Nat} (h : ZcR T m p q l = true) :
    ∀ n, ¬ZJ (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZcR, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, ZqF] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, tp⟩, tq⟩, hl⟩ := h
  let r : Row := ⟨p, hp⟩
  let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (ZE r T).trans tp
  have ts : bit s (W T) = false := (ZE s T).trans tq
  cases hm : Nat.beq m 0
  · obtain ⟨v, hv, hne⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have c := hl x hx
    simp only [hm, Bool.cond_false, beq_iff_eq] at c
    exact hne (by rw [ZE, ZE]; exact c)
  · have lr : LeS (l.map W).toFinset r s := by
      intro e he hre
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have c := hl x hx
      simp only [hm, Bool.cond_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rw [ZE] at hre ⊢
      rcases c with c | c
      · change x.testBit p = true at hre; rw [c] at hre; exact Bool.noConfusion hre
      · exact c
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def ZbZ (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
lemma ZhE {T k m c : Nat} {l : List Nat} (h : ZbZ T m c l = true) :
    ∀ n, ¬ZJ (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZbZ, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, ZqF, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, t1⟩, t2⟩, t3⟩, t4⟩, hl⟩ := h
  have l64 : ∀ x, x % 64 < 64 := fun x => Nat.mod_lt _ (by omega)
  let r1 : Row := ⟨c % 64, l64 _⟩
  let r2 : Row := ⟨c / 64 % 64, l64 _⟩
  let r3 : Row := ⟨c / 4096 % 64, l64 _⟩
  let r4 : Row := ⟨c / 262144 % 64, l64 _⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [ZE] at hre ⊢; exact hij x hx hre
  have imp : ∀ {a b : Bool}, (a = false ∨ b = true) → a = true → b = true := by
    intro a b h ha; rcases h with h | h
    · rw [ha] at h; exact Bool.noConfusion h
    · exact h
  exact (run.markov).2 hm r1 r2 r3 r4
    (le r1 r2 fun x hx => imp (hl x hx).1.1) (le r2 r3 fun x hx => imp (hl x hx).1.2) (le r3 r4 fun x hx => imp (hl x hx).2)
    ((ZE _ _).trans t1) ((ZE _ _).trans t2) ((ZE _ _).trans t3) ((ZE _ _).trans t4)
def Zlf (T p q : Nat) : Bool := Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q)
def Ziw (m p q : Nat) (l : List Nat) : Bool :=
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma Zsr {T m p q : Nat} {l : List Nat} (h1 : Zlf T p q = true) (h2 : Ziw m p q l = true) :
    ZcR T m p q l = true := by
  unfold ZcR; unfold Zlf at h1; unfold Ziw at h2; rw [h1, h2]; rfl
def ZjG (T c : Nat) : Bool :=
  tbP T (c % 64) && !(tbP T (c / 64 % 64)) && tbP T (c / 4096 % 64) && !(tbP T (c / 262144 % 64))
def Zec (m c : Nat) (l : List Nat) : Bool :=
  Nat.ble m 1 && l.all (fun e => (!(tbP e (c % 64)) || tbP e (c / 64 % 64)) && (!(tbP e (c / 64 % 64)) || tbP e (c / 4096 % 64)) &&
    (!(tbP e (c / 4096 % 64)) || tbP e (c / 262144 % 64)))
lemma ZqG {T m c : Nat} {l : List Nat} (h1 : ZjG T c = true) (h2 : Zec m c l = true) :
    ZbZ T m c l = true := by
  unfold ZjG at h1; unfold Zec at h2; unfold ZbZ
  simp only [Bool.and_eq_true] at h1 h2 ⊢
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  exact ⟨⟨⟨⟨⟨b1, a1⟩, a2⟩, a3⟩, a4⟩, b2⟩
def ZaT (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: ZaT w xs
def ZcS (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || ZP z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def ZcT (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif ZP z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def Zbi (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then ZcS s k m a b (ZaT b (ZaT a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => ZcT s k m a (ZaT a s)) else [])
abbrev Zi := List Nat × Nat × Nat
def ZaZ (T : Nat) (cuts : List ZQ) (D : List Zi) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => Zby k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => ZP x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then ZcR T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => ZbZ T m c kid
  | none => false
def ZcU (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then Ziw m (c / 64) (c % 64) kid else Zec m (c - 4096) kid)
def ZcV (T : Nat) (CP : List Nat) : Bool :=
  CP.all (fun c => bif Nat.blt c 4096 then Zlf T (c / 64) (c % 64) else ZjG T (c - 4096))
def Zao (T : Nat) (cuts : List ZQ) (D : List Zi) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || ZcU T CP kid m then Zao T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif ZaZ T cuts D CH kid k m h then Zao T cuts D CH CP ks hs' else none
def Zci (T : Nat) (cuts : List ZQ) (D : List Zi) (CH CP : List Nat) (e : Zi) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZP T e.1) then Zao T cuts D CH CP (Zbi e.1 e.2.1 e.2.2) hs else none
def ZcM (T : Nat) (cuts : List ZQ) (D : List Zi) (CH CP : List Nat) : List Zi → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match Zci T cuts D CH CP e hs with
    | none => false
    | some hs' => ZcM T cuts D CH CP es hs'
def ZtB (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else ZdY WS (c % B - 1) :: ZtB WS B f (c / B)
def Zl (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List Zi :=
  cs.map (fun c => (ZtB WS B 16 (c / 4), t - c % 4, c % 4))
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
def ZtC (T : Nat) (e : Zi) : Prop := ∀ n, ¬ZJ (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def Zd (T : Nat) (D : List Zi) : Prop := ∀ e ∈ D, ZtC T e
lemma Zed (T : Nat) : Zd T [] := fun _ h => by cases h
lemma Za {T D1 D2} (h1 : Zd T D1) (h2 : Zd T D2) : Zd T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
lemma Zbz {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    Zao T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || ZcU T CP x.1 x.2.2) = true ∨
      ∃ h, ZaZ T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold Zao at hc
    cases he : (Nat.blt (k + 1) kid.length || ZcU T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : ZaZ T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact Zbz ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact Zbz ks hs r hc x hx
lemma Zss {R : List Nat} {Tp T : Nat} {cuts : List ZQ} {D : List Zi} {CH CP : List Nat}
    (hraw : ZaJ T Tp = true) (hcuts : ∀ x ∈ cuts, ZbV true R Tp x) (hD : Zd T D) (hH : ZcV T CP = true)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || ZcU T CP kid m) = true ∨ ∃ h, ZaZ T cuts D CH kid k m h = true) :
    ∀ n, ¬ZJ (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, hcm, hc⟩ := List.any_eq_true.mp h
      have hh := List.all_eq_true.mp hH c hcm
      cases hb : Nat.blt c 4096
      · rw [hb] at hc hh; exact ZhE (ZqG hh hc) n run
      · rw [hb] at hc hh; exact ZjF (Zsr hh hc) n run
  unfold ZaZ at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact ZhE h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact ZjF h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (Zbu hn)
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
      exact Zsq (hcuts c (Zbu hn)) hraw nd h n m run
lemma Zcj {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (ZaT w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := Zcj hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [ZaT, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (ZcO (h x (List.mem_cons_self ..)) hw h')
      simp only [ZaT, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
lemma ZjH (w : Nat) : ∀ (l : List Nat), ∀ x ∈ ZaT w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold ZaT at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ZjH w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
lemma ZqH {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
lemma ZkM {z : Nat} {s : List Nat} (h : z ∈ s) : ZP z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
lemma Zst (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
lemma ZjI {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : ZP z s = false := by
  cases hm1 : ZP z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)
lemma Zlg {R : List Nat} {Tp T : Nat} {cuts : List ZQ} {D : List Zi} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaJ T Tp = true) (hcuts : ∀ x ∈ cuts, ZbV true R Tp x) (hD : Zd T D) (hH : ZcV T CP = true)
    {e : Zi} {hs r : List Nat} (h : Zci T cuts D CH CP e hs = some r) : ZtC T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold Zci at h
  cases hst : (asc s && !(ZP T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := Zhz hasc
  have s64 := (Zjr hasc).2
  have allk := Zbz _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ Zbi s k m, (x.1.map W).Nodup → ∀ n, ¬ZJ (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => Zss hraw hcuts hD hH nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcO (s64 a ha) hT ea] at ha
    rw [ZkM ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcO (s64 a ha) hT ea] at ha
    rw [ZkM ha] at hTs; exact Bool.noConfusion hTs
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
        rw [ZgC]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, ZqH hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := ZaT y (ZaT x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := Zcj (s64 x hx) s s64'
        have h2 := Zcj (s64 y hy) (ZaT x s) (fun t ht => s64 t (ZjH _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ Zbi s k m := by
        unfold Zbi
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold ZcS
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || ZP (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, Zqq])⟩, ZjI hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, Zcc, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [Zbh (swnd.erase _), Zbh swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (ZcO (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, ZaM, ZaM, restS, Zeq]
        congr 1
        exact ZaG (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, ZaC ka _ _ (ZaC kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases Zaw hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases Zaw hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases Zaw hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := Zeb.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := ZaT a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := Zcj (s64 a ha) s s64'
    have kmem : kid ∈ Zbi s k m := by
      unfold Zbi
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold ZcT
      dsimp only; rw [ZjI hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, Zcc, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, ZaM, Zbh swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact Zst (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, ZaC ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases Zaw hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
lemma ZjJ {R : List Nat} {Tp T : Nat} {cuts : List ZQ} {D : List Zi} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaJ T Tp = true) (hcuts : ∀ x ∈ cuts, ZbV true R Tp x) (hD : Zd T D) (hH : ZcV T CP = true) :
    ∀ (D' : List Zi) (hs : List Nat), ZcM T cuts D CH CP D' hs = true → Zd T D'
  | [], _, _ => Zed T
  | e :: es, hs, h => by
    unfold ZcM at h
    cases hst : Zci T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Zlg hT hraw hcuts hD hH hst
      · exact ZjJ hT hraw hcuts hD hH es hs' h x hx
lemma Zdw {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
lemma Zlh (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (ZM g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (ZM g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : ZM g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => ZbB a)
    have r := Zsl false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold ZaF represented at r; rw [ZbB] at r
      exact absurd hp (r.resolve_left hn)
    · rw [ZbB] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [ZM] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := Zcb hp
      exact ⟨w.getD i zero, Zdw rfl pa.1, pa, rfl⟩
lemma Zsu {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, ZJ T n (gs.countP (fun g => !ZM g)) (gs.countP ZM) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, ZJ.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !ZM g) = gs.countP (fun g => !ZM g) + (if ZM g then 0 else 1) := by
      rw [List.countP_cons]; try (cases ZM g <;> simp)
    have c2 : (g :: gs).countP ZM = gs.countP ZM + (if ZM g then 1 else 0) := by
      rw [List.countP_cons]; try (cases ZM g <;> simp)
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
      rcases Zlh w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply ZJ.two' hd pa pb hab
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
        · apply ZJ.one' pa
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
lemma Zkt {T p0 p1 p2 p3 : Nat} (hnm : Zld T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP ZM := by
  classical
  simp only [Zld, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  have twoNots : 2 ≤ C.gates.countP ZM := by
    by_contra hlt2
    have hle1 : C.gates.countP ZM ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ZqC ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP ZM) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, ZM g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        ZaD C.gates (ZaY C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (ZbG p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP ZM = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := ZdZ C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [ZM, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        ZaD pre (ZaY pre lgpre hpre) (x p0) (x p1) rfl (ZbG p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        ZaD pre (ZaY pre lgpre hpre) (x p1) (x p2) rfl (ZbG p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        ZaD pre (ZaY pre lgpre hpre) (x p2) (x p3) rfl (ZbG p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [ZbF, ZbF]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [ZbF, ZbF]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := Zbm g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := Zbm g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := Zea l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply ZaD post (ZaY post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := Zbm g hgop hpre01 hv1
        have hstep01 := Zea l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply ZaD post (ZaY post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
lemma ZdO {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : ZaJ T Tp = true) (hnm : Zld T p0 p1 p2 p3 = true)
    (hB : Zw Tp [0, 1, 2, 3, 4, 5] E = true) (hf : ZN true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : Zd T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := Zkt hnm C legal correct
  have hsum := ZjE C.gates
  have b := ZbC hB
  have hT64 : T < 2 ^ 64 := by simp only [ZaJ, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases ZcQ hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply Zcb; rw [Zjn]; exact b.2.2.2.2.2
  have goalEq : (execute C.gates ZW).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (ZkL C legal C.output r).trans ((correct (sample r)).trans (ZjC T r).symm)
  obtain ⟨n, S, run, sub⟩ := Zsu C.gates ZW legal pT (Zdw goalEq pT.1)
  have eqS : S = ZW.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases ZcQ hraw with e | e
        · rwa [e]
        · rw [e, Zah, Zah]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP ZM
  · have nc : ¬ZA (Zn id (observe (W T))) := ZaW pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (ZH.start (u := true) (roots := ZW.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (ZhD hraw id hT)
    omega
  · have m2 : C.gates.countP ZM = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = ZW.toFinset := by
      simp only [ZW, Zad, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
noncomputable def ZgK (p : Nat → Bool) (l : List Nat) : Bool := List.rec true (fun h _ r => p h && r) l
lemma ZcW (p : Nat → Bool) : ∀ l, ZgK p l = l.all p
  | [] => rfl
  | h :: t => by show (p h && ZgK p t) = _; rw [ZcW p t]; rfl
noncomputable def ZdG (z : Nat) (l : List Nat) : Bool := List.rec false (fun x _ r => Nat.beq x z || r) l
lemma Zca (z : Nat) : ∀ l, ZdG z l = ZP z l
  | [] => rfl
  | h :: t => by show (Nat.beq h z || ZdG z t) = _; rw [Zca z t]; unfold ZP; rfl
noncomputable def ZbX {α : Type} (l : List α) : Nat := List.rec 0 (fun _ _ r => r + 1) l
lemma ZcX {α : Type} : ∀ l : List α, ZbX l = l.length
  | [] => rfl
  | _ :: t => by show ZbX t + 1 = _; rw [ZcX t]; rfl
noncomputable def ZjK {α : Type} (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none) (fun x _ r n => bif Nat.beq n 0 then some x else r (n - 1)) l
lemma ZkN {α : Type} : ∀ (l : List α) (n : Nat), ZjK l n = nth l n
  | [], _ => rfl
  | x :: t, 0 => rfl
  | x :: t, n + 1 => by
    show (bif Nat.beq (n + 1) 0 then some x else ZjK t (n + 1 - 1)) = _
    rw [show Nat.beq (n + 1) 0 = false from rfl, Nat.add_sub_cancel, ZkN t n]; rfl
abbrev ZbA := List (List Nat × Nat × Nat)
noncomputable def ZgL (l1 l2 : ZbA) : ZbA := List.rec l2 (fun h _ r => h :: r) l1
lemma ZcY (l2 : ZbA) : ∀ l1, ZgL l1 l2 = l1 ++ l2
  | [] => rfl
  | h :: t => by show h :: ZgL t l2 = _; rw [ZcY l2 t]; rfl
noncomputable def fmR (f : Nat → ZbA) (l : List Nat) : ZbA := List.rec [] (fun h _ r => ZgL (f h) r) l
lemma ZqI (f : Nat → ZbA) : ∀ l, fmR f l = l.flatMap f
  | [] => rfl
  | h :: t => by show ZgL (f h) (fmR f t) = _; rw [ZcY, ZqI f t, List.flatMap_cons]
noncomputable def ZjL (w : Nat) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun x xs r => bif Nat.beq x w then xs else x :: r) l
lemma ZkO (w : Nat) : ∀ l, ZjL w l = ZaT w l
  | [] => rfl
  | x :: t => by show (bif Nat.beq x w then t else x :: ZjL w t) = _; rw [ZkO w t]; rfl
noncomputable def Zsv (s : List Nat) (k m a b : Nat) (rest : List Nat) : ZbA :=
  ZgL (let z := Nat.land a b
    bif Nat.beq z 0 || Nat.beq z full || ZdG z s then [] else
    [(z :: a :: b :: rest, k - 1, m), (z :: a :: rest, k - 1, m), (z :: b :: rest, k - 1, m), (z :: rest, k - 1, m)])
   (let z := Nat.lor a b
    bif Nat.beq z 0 || Nat.beq z full || ZdG z s then [] else
    [(z :: a :: b :: rest, k - 1, m), (z :: a :: rest, k - 1, m), (z :: b :: rest, k - 1, m), (z :: rest, k - 1, m)])
lemma Zuw (s : List Nat) (k m a b : Nat) (rest : List Nat) : Zsv s k m a b rest = ZcS s k m a b rest := by
  unfold Zsv ZcS
  have e10 : Nat.beq 1 0 = false := rfl
  simp only [e10, ZcY, Zca, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, nb, kept, List.append_nil,
    Nat.beq_refl, Bool.false_eq_true, cond_true, cond_false, ite_true, ite_false, List.cons_append, List.nil_append]
noncomputable def Zsw (s : List Nat) (k m a : Nat) (rest : List Nat) : ZbA :=
  let z := Nat.xor a full
  bif ZdG z s then [] else [(z :: a :: rest, k, m - 1), (z :: rest, k, m - 1)]
lemma Zux (s : List Nat) (k m a : Nat) (rest : List Nat) : Zsw s k m a rest = ZcT s k m a rest := by
  unfold Zsw ZcT
  simp only [Zca, List.map_cons, List.map_nil, kept, ite_true, Bool.false_eq_true, ite_false]
noncomputable def Zli (s : List Nat) (k m : Nat) : ZbA :=
  ZgL (bif Nat.blt 0 k then fmR (fun a => fmR (fun b =>
      bif Nat.blt a b then Zsv s k m a b (ZjL b (ZjL a s)) else []) s) s else [])
  (bif Nat.blt 0 m then fmR (fun a => Zsw s k m a (ZjL a s)) s else [])
lemma Zsx (s : List Nat) (k m : Nat) : Zli s k m = Zbi s k m := by
  unfold Zli Zbi
  simp only [ZcY, ZqI, ZkO, Zuw, Zux]
noncomputable def Zsy (p : Nat → Bool) (l : List Nat) : Bool := List.rec false (fun h _ r => p h || r) l
lemma ZkP (p : Nat → Bool) : ∀ l, Zsy p l = l.any p
  | [] => rfl
  | h :: t => by show (p h || Zsy p t) = _; rw [ZkP p t]; rfl
noncomputable def Zix (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  Zsy (fun c => bif Nat.blt c 4096 then
      (bif Nat.beq m 0 then ZgK (fun e => !(tbP e (c / 64)) || tbP e (c % 64)) kid else ZgK (fun e => !(xor (tbP e (c / 64)) (tbP e (c % 64)))) kid)
    else Nat.ble m 1 && ZgK (fun e => (!(tbP e ((c - 4096) % 64)) || tbP e ((c - 4096) / 64 % 64)) &&
      (!(tbP e ((c - 4096) / 64 % 64)) || tbP e ((c - 4096) / 4096 % 64)) &&
      (!(tbP e ((c - 4096) / 4096 % 64)) || tbP e ((c - 4096) / 262144 % 64))) kid) CP
lemma Zuy (x y : Bool) : (!(xor x y)) = (x == y) := by cases x <;> cases y <;> rfl
lemma ZjM (T : Nat) (CP kid : List Nat) (m : Nat) : Zix CP kid m = ZcU T CP kid m := by
  unfold Zix ZcU Ziw Zec; rw [ZkP]; congr 1; funext c
  cases Nat.blt c 4096
  · simp only [Bool.cond_false, ZcW]
  · cases Nat.beq m 0 <;> simp only [Bool.cond_true, Bool.cond_false, ZcW, Zuy]
noncomputable def avR (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ r => (Nat.beq x m || (u && Nat.beq x (Nat.xor d m))) || r) P
lemma ZqJ (u : Bool) (d : Nat) (m : Nat) : ∀ P, avR u d P m = avD u d P m
  | [] => rfl
  | x :: t => by
    show ((Nat.beq x m || (u && Nat.beq x (Nat.xor d m))) || avR u d t m) = _
    rw [ZqJ u d m t]; unfold avD; rfl
noncomputable def Ziy (u : Bool) (d : Nat) (P : List Nat) (l : List Nat) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun acc => some acc) (fun v _ r acc =>
    bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then r (Nat.add acc 1)
    else bif avR u d P (Nat.land v d) then r acc else none) l
lemma ZdH (u : Bool) (d : Nat) (P : List Nat) : ∀ (l : List Nat) (acc : Nat), Ziy u d P l acc = Zan u d P l acc
  | [], _ => rfl
  | v :: vs, acc => by
    show (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then Ziy u d P vs (Nat.add acc 1)
      else bif avR u d P (Nat.land v d) then Ziy u d P vs acc else none) = _
    rw [Zan, ZqJ, ZdH u d P vs, ZdH u d P vs]
    cases (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) <;> cases avD u d P (Nat.land v d) <;> rfl
noncomputable def ZjN (k : Nat) (l : List Nat) (c : ZQ) : Bool :=
  match Ziy true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma ZqK (k : Nat) (l : List Nat) (c : ZQ) : ZjN k l c = Zby k l c := by
  unfold ZjN Zby; rw [ZdH]
noncomputable def Ziz (T : Nat) (cuts : List ZQ) (D : List Zi) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h (ZbX cuts) then (match ZjK cuts h with | some c => ZjN k kid c | none => false) else
  let h1 := h - ZbX cuts
  bif Nat.blt h1 (ZbX D) then (match ZjK D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq (ZbX e.1) (ZbX kid) && ZgK (fun x => ZdG x e.1) kid
    | none => false) else
  let h2 := h1 - ZbX D
  bif Nat.blt h2 4096 then ZcR T m (h2 / 64) (h2 % 64) kid else
  match ZjK CH (h2 - 4096) with
  | some c => ZbZ T m c kid
  | none => false
lemma Zsz (T : Nat) (cuts : List ZQ) (D : List Zi) (CH : List Nat) (kid : List Nat) (k m h : Nat) :
    Ziz T cuts D CH kid k m h = ZaZ T cuts D CH kid k m h := by
  unfold Ziz ZaZ; simp only [ZcX, ZkN, ZcW, Zca, ZqK]
noncomputable def Zee (T : Nat) (cuts : List ZQ) (D : List Zi) (CH CP : List Nat) (ks : ZbA) : List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → Option (List Nat)) (fun hs => some hs) (fun x _ r hs =>
    bif Nat.blt (x.2.1 + 1) (ZbX x.1) || Zix CP x.1 x.2.2 then r hs else
    match hs with
    | [] => none
    | h :: hs' => bif Ziz T cuts D CH x.1 x.2.1 x.2.2 h then r hs' else none) ks
lemma ZcH (T : Nat) (cuts : List ZQ) (D : List Zi) (CH CP : List Nat) :
    ∀ (ks : ZbA) (hs : List Nat), Zee T cuts D CH CP ks hs = Zao T cuts D CH CP ks hs
  | [], _ => rfl
  | (kid, k, m) :: ks, hs => by
    show (bif Nat.blt (k + 1) (ZbX kid) || Zix CP kid m then Zee T cuts D CH CP ks hs else
      match hs with
      | [] => none
      | h :: hs' => bif Ziz T cuts D CH kid k m h then Zee T cuts D CH CP ks hs' else none) = _
    cases hs with
    | nil => rw [Zao.eq_2, ZcX, ZjM T]; simp only [ZcH T cuts D CH CP ks]
    | cons h hs' => rw [Zao.eq_3, ZcX, ZjM T]; simp only [Zsz, ZcH T cuts D CH CP ks]
noncomputable def stR (T : Nat) (cuts : List ZQ) (D : List Zi) (CH CP : List Nat) (e : Zi) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZdG T e.1) then Zee T cuts D CH CP (Zli e.1 e.2.1 e.2.2) hs else none
noncomputable def Zef (T : Nat) (cuts : List ZQ) (D : List Zi) (CH CP : List Nat) (D' : List Zi) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true) (fun e _ r hs =>
    match stR T cuts D CH CP e hs with
    | none => false
    | some hs' => r hs') D'
lemma ZjO (T : Nat) (cuts : List ZQ) (D : List Zi) (CH CP : List Nat) :
    ∀ (D' : List Zi) (hs : List Nat), Zef T cuts D CH CP D' hs = ZcM T cuts D CH CP D' hs
  | [], _ => rfl
  | e :: es, hs => by
    have hst : stR T cuts D CH CP e hs = Zci T cuts D CH CP e hs := by
      unfold stR Zci; rw [Zca, Zsx, ZcH]
    show (match stR T cuts D CH CP e hs with
      | none => false
      | some hs' => Zef T cuts D CH CP es hs') = _
    rw [hst, ZcM]
    cases Zci T cuts D CH CP e hs with
    | none => rfl
    | some hs' => exact ZjO T cuts D CH CP es hs'
lemma ZjP {R : List Nat} {Tp T : Nat} {cuts : List ZQ} {D : List Zi} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaJ T Tp = true) (hcuts : ∀ x ∈ cuts, ZbV true R Tp x) (hD : Zd T D) (hH : ZcV T CP = true)
    (D' : List Zi) (hs : List Nat) (h : Zef T cuts D CH CP D' hs = true) : Zd T D' :=
  ZjJ hT hraw hcuts hD hH D' hs (by rw [← ZjO]; exact h)
def w0 : Nat := 0xffff0000ffff0000
def w1 : Nat := 0xcccccccccccccccc
def w2 : Nat := 0xff00ff00ff00ff00
def w3 : Nat := 0xffffffff00000000
def w4 : Nat := 0xf0f0f0f0f0f0f0f0
def w5 : Nat := 0xaaaaaaaaaaaaaaaa
def w6 : Nat := 0x8888888888888888
def w7 : Nat := 0xfffff0f0fffff0f0
def w8 : Nat := 0xff88ff88ff88ff88
def w9 : Nat := 0xffffccccffffcccc
def w10 : Nat := 0xccccc0c0ccccc0c0
def w11 : Nat := 0x77007700770077
def w12 : Nat := 0x333300003333
def w13 : Nat := 0xffff8888ffff8888
def w14 : Nat := 0xffffffffffff0000
def w15 : Nat := 0xcccccccc00000000
def w16 : Nat := 0xc0c0c0c0c0c0c0c0
def w17 : Nat := 0x3f3f00003f3f
def w18 : Nat := 0xffffc0c0ffffc0c0
def w19 : Nat := 0x777700007777
def w20 : Nat := 0xaaaaa0a0aaaaa0a0
def w21 : Nat := 0x8888808088888080
def w22 : Nat := 0xffccffccffccffcc
def w23 : Nat := 0x33003300330033
def w24 : Nat := 0xfffffffff0f0f0f0
def w25 : Nat := 0xf0f0f0f000000000
def w26 : Nat := 0xfcfcfcfcfcfcfcfc
def w27 : Nat := 0xffffffffc0c0c0c0
def w28 : Nat := 0xaaaa8080aaaa8080
def w29 : Nat := 0xaa88aa88aa88aa88
def w30 : Nat := 0xaaaa8888aaaa8888
def w31 : Nat := 0xccccccccc0c0c0c0
def w32 : Nat := 0xcccc0000cccc0000
def w33 : Nat := 0xfcfcfcfc00000000
def w34 : Nat := 0xffffffffccccc0c0
def w35 : Nat := 0xfff0fff0fff0fff0
def w36 : Nat := 0x3f3f00000000
def w37 : Nat := 0xffffccccffff0000
def w38 : Nat := 0xcccc0000cccc
def w39 : Nat := 0xffffff00ffffff00
def w40 : Nat := 0xfffffffffffff0f0
def w41 : Nat := 0xffff00000000
def w42 : Nat := 0xcccccccccccc0000
def w43 : Nat := 0xffffcccc00000000
def w44 : Nat := 0xffccf0c0ffccf0c0
def w45 : Nat := 0x330f3f00330f3f
def w46 : Nat := 0xf8f8f8f8f8f8f8f8
def w47 : Nat := 0xff00f000ff00f000
def w48 : Nat := 0xf0f0c0c0f0f0c0c0
def w49 : Nat := 0xa0a0a0a0a0a0a0a0
def w50 : Nat := 0xa8a8a8a8a8a8a8a8
def w51 : Nat := 0xffffffffcccccccc
def w52 : Nat := 0xfcfcf0f0fcfcf0f0
def w53 : Nat := 0xff00ffccff00ffcc
def w54 : Nat := 0xffffffffff00ff00
def w55 : Nat := 0xffffffffffffc0c0
def w56 : Nat := 0x707000007070
def w57 : Nat := 0xf0f00000f0f0
def w58 : Nat := 0x33333333
def w59 : Nat := 0xffffa0a0ffffa0a0
def w60 : Nat := 0xfffff8f8fffff8f8
def w61 : Nat := 0x33333f3f
def w62 : Nat := 0xff00ffffff00ff00
def w63 : Nat := 0xff00ff
def w64 : Nat := 0xccccccccccccc0c0
def w65 : Nat := 0xffff0000ffff3333
def w66 : Nat := 0x3c3c00003c3c
def w67 : Nat := 0xaa00aa00aa00aa
def w68 : Nat := 0xfffff0f0f0f0f0f0
def w69 : Nat := 0xeeeeececeeeeecec
def w70 : Nat := 0xffccffc0ffccffc0
def w71 : Nat := 0xffffccccffffc0c0
def w72 : Nat := 0xc0c0c0c0c0c0c0c
def w73 : Nat := 0xf0f0fffff0f0f0f0
def w74 : Nat := 0xffff000000000000
def w75 : Nat := 0xfffff0f000000000
def w76 : Nat := 0xffff3333ffff3333
def w77 : Nat := 0xaaaa0000aaaa0000
def w78 : Nat := 0xf0f00000f0f00000
def w79 : Nat := 0xf0c0f0c0f0c0f0c0
def w80 : Nat := 0xf0f0f0f0f0f00000
def w81 : Nat := 0xffccffcc00000000
def w82 : Nat := 0x33003f0033003f
def w83 : Nat := 0xffff8080ffff8080
def w84 : Nat := 0xffffffff88888888
def w85 : Nat := 0xffccffccff00ff00
def w86 : Nat := 0xfffff0f0ffff0000
def w87 : Nat := 0x303000003030
def w88 : Nat := 0x33003300ff00ff
def w89 : Nat := 0x333300003f3f
def w90 : Nat := 0xaaaabfbfaaaabfbf
def w91 : Nat := 0xaaaaaaaa00000000
def w92 : Nat := 0xcccccccccc00cc00
def w93 : Nat := 0xf0f3f3f0f0f3f3f
def w94 : Nat := 0xffffccccf0f0c0c0
def w95 : Nat := 0xfffffffff0f0c0c0
def w96 : Nat := 0xecececececececec
def w97 : Nat := 0x3f3f3f3f00000000
def w98 : Nat := 0xff00f000ff00f0
def w99 : Nat := 0xfcfcfcfcf0f0f0f0
def w100 : Nat := 0xffff0000ffff00ff
def w101 : Nat := 16191
def w102 : Nat := 0xf3f00000f3f
def w103 : Nat := 0x88888c8c88888c8c
def w104 : Nat := 0x33333f3f00000000
def w105 : Nat := 0xffff3030ffff3030
def w106 : Nat := 0xfafaf0f0fafaf0f0
def w107 : Nat := 0xfffffff0fffffff0
def w108 : Nat := 0xffffffffffff8888
def w109 : Nat := 0xfffff0c0fffff0c0
def w110 : Nat := 0x33330f0f3f3f
def w111 : Nat := 0xff88ff80ff88ff80
def w112 : Nat := 0x77007000770070
def w113 : Nat := 0x7777707077777070
def w114 : Nat := 0xf0f0f3f3f0f0f3f3
def w115 : Nat := 0xccccccccccffccff
def w116 : Nat := 0x777700000000
def w117 : Nat := 0x77007700000000
def w118 : Nat := 0x88888888bbbbbbbb
def w119 : Nat := 0xff88f080ff88f080
def w120 : Nat := 0xaa88a080aa88a080
def w121 : Nat := 0xffffffffffccf0c0
def w122 : Nat := 0x77007f0077007f
def w123 : Nat := 0x3030303030303030
def w124 : Nat := 0xff000000ff00
def w125 : Nat := 0xc0c0ccccc0c0c0c0
def w126 : Nat := 0xc0c0ffffc0c0c0c0
def w127 : Nat := 0xf0f0f0f00000000
def w128 : Nat := 0xc0c00000c0c
def w129 : Nat := 0xf0f0f0f0c0c0c0c0
def w130 : Nat := 0xfffffcfcfffffcfc
def w131 : Nat := 0xff33ff33ff33ff33
def w132 : Nat := 0xf0f0f0f3f3f3f3f
def w133 : Nat := 0xf080f080f080f080
def w134 : Nat := 0xff88ff8800000000
def w135 : Nat := 0xfff8fff8fff8fff8
def w136 : Nat := 0xffffff88ffffff88
def w137 : Nat := 0xffaaffa0ffaaffa0
def w138 : Nat := 0xaaaaaaaaaaaaa0a0
def w139 : Nat := 0xccccc0c000000000
def w140 : Nat := 0xfffffffff0c0f0c0
def w141 : Nat := 0x70007000700070
def w142 : Nat := 0xff00ff3fff00ff00
def w143 : Nat := 0x770f7f00770f7f
def w144 : Nat := 0xaa00aa00aa00aa00
def w145 : Nat := 0xcccc0000cccccccc
def w146 : Nat := 0xaaaaaaaa88888888
def w147 : Nat := 0xc0c0c0c000000000
def w148 : Nat := 0xf0f0f0f0f000f000
def w149 : Nat := 0xfcfcccccfcfccccc
def w150 : Nat := 0xffc0ffc0ffc0ffc0
def w151 : Nat := 0xffffcccccccccccc
def w152 : Nat := 0xffffffffcccc0000
def w153 : Nat := 0xfffffffff0f00000
def w154 : Nat := 0xffffffff00003333
def w155 : Nat := 0xf0f0f0f0fff0fff
def w156 : Nat := 0xf3f0f3f0f3f0f3f
def w157 : Nat := 0xcc88cc88cc88cc88
def w158 : Nat := 0xff880000ff880000
def w159 : Nat := 0xffffffffff88ff88
def w160 : Nat := 0xffffa8a8ffffa8a8
def w161 : Nat := 0xffffaa88ffffaa88
def w162 : Nat := 0xccccc0c0c0c0c0c0
def w163 : Nat := 0xffffffc0ffffffc0
def w164 : Nat := 0xfffff3f3fffff3f3
def w165 : Nat := 0x3f3f3f3f3f3f
def w166 : Nat := 0x8888888888888080
def w167 : Nat := 0x8888888888ff88ff
def w168 : Nat := 0xfffffffff080f080
def w169 : Nat := 0xfff8f0f0fff8f0f0
def w170 : Nat := 0xff00ff77ff00ff00
def w171 : Nat := 0x7f7f00007f7f
def w172 : Nat := 0x88888080bbbbbfbf
def w173 : Nat := 0x8888b3b38888b3b3
def w174 : Nat := 0xa0a0a0a0a0a0a0a
def w175 : Nat := 0xffff00aaffff00aa
def w176 : Nat := 0xffff3f3f00000000
def w177 : Nat := 0xccccffffcccccccc
def w178 : Nat := 0xc0c00000c0c0
def w179 : Nat := 0xcccc00000000
def w180 : Nat := 0xf0f00000f0f0f0f0
def w181 : Nat := 0x3333333300000000
def w182 : Nat := 0xccc0ccc0ccc0ccc0
def w183 : Nat := 0xfcfc0000fcfc0000
def w184 : Nat := 0xfff0fff0ff00ff00
def w185 : Nat := 0x333333333333
def w186 : Nat := 0xf000f00ff00ff
def w187 : Nat := 0x30003000300030
def w188 : Nat := 0xf0f3f0f3f0f3f0f3
def w189 : Nat := 0xf0f08080f0f08080
def w190 : Nat := 0xf8f88888f8f88888
def w191 : Nat := 0xffff888888888888
def w192 : Nat := 0xffffc0c0c0c0c0c0
def w193 : Nat := 0xfffffcfc00000000
def w194 : Nat := 30583
def w195 : Nat := 0x3f0000003f
def w196 : Nat := 0x7700000077
def w197 : Nat := 0x33003000330030
def w198 : Nat := 0xffff0077ffff0077
def w199 : Nat := 0xf7f0f7f0f7f0f7f
def w200 : Nat := 0xff88f888ff88f888
def w201 : Nat := 0x330f3f
def w202 : Nat := 0x777700007070
def w203 : Nat := 0xf0f0f7f7f0f0f0f0
def w204 : Nat := 0x5050505050505050
def w205 : Nat := 0xeeeeeeeeeeeeeeee
def w206 : Nat := 0xf000f000f000f00
def w207 : Nat := 0xf0faf0faf0faf0fa
def w208 : Nat := 0xaaa0aaa0aaa0aaa0
def w209 : Nat := 0xff0cff0cff0cff0c
def w210 : Nat := 0xcc00cc00cc00cc
def w211 : Nat := 0xf000f0f0f000f000
def w212 : Nat := 0xcccc0c0ccccc0c0c
def w213 : Nat := 0xeeeeeeeecccccccc
def w214 : Nat := 0xfff0fff000000000
def w215 : Nat := 0xff00ff33ff00ff33
def w216 : Nat := 0xffffffff00330033
def w217 : Nat := 0x3f003f003f003f
def w218 : Nat := 0xa8a8a0a0a8a8a0a0
def w219 : Nat := 0xc8c8c0c0c8c8c0c0
def w220 : Nat := 0xcccc0000c0c00000
def w221 : Nat := 0xcccc8080cccc8080
def w222 : Nat := 0xccccc0c0cccc0000
def w223 : Nat := 0xccccccc0ccccccc0
def w224 : Nat := 0xececececa0a0a0a0
def w225 : Nat := 0xfcfcfcfcfcfc0000
def w226 : Nat := 0xffccffccf0c0f0c0
def w227 : Nat := 0xffccffccffcc0000
def w228 : Nat := 0xffccffccffccff00
def w229 : Nat := 0xffffececffffecec
def w230 : Nat := 0xffffc0c000000000
def w231 : Nat := 0xffffc0c0ffff0000
def w232 : Nat := 0xffffccccff00cc00
def w233 : Nat := 0xffffccccffffcc00
def w234 : Nat := 0xfffffcfcffff0000
def w235 : Nat := 0x770077
def w236 : Nat := 0x3333000033ff
def w237 : Nat := 0x333300ff33ff
def w238 : Nat := 0xff00ff3fff00ff3f
def w239 : Nat := 0x557700005577
def w240 : Nat := 0xfffff0f3fffff0f3
def w241 : Nat := 0x330033003300ff
def w242 : Nat := 0x3300330f3f0f3f
def w243 : Nat := 0xf0f7f0f7f0f7f0f7
def w244 : Nat := 0xffffffff00770077
def w245 : Nat := 0x707777707077777
def w246 : Nat := 0xf0f7f7f0f0f7f7f
def w247 : Nat := 0xffffffff88888080
def w248 : Nat := 0xffffffffff880000
def w249 : Nat := 0xaa88aa80aa88aa80
def w250 : Nat := 0xffffffffaaaa8080
def w251 : Nat := 0xaaaaa080aaaaa080
def w252 : Nat := 0xeeeeececaaaaa0a0
def w253 : Nat := 0xaaaaaa80aaaaaa80
def w254 : Nat := 0xff000000ff003300
def w255 : Nat := 0xffccf0c0ff00f000
def w256 : Nat := 0x3f3f00003030
def w257 : Nat := 0x8888f8f88888f8f8
def w258 : Nat := 0x8888ffff88888888
def w259 : Nat := 0x330f3f00000000
def w260 : Nat := 0xff33ff3fff33ff3f
def w261 : Nat := 0x330f3f00ff0fff
def w262 : Nat := 0xf0f7f0f7f0f0f0f0
def w263 : Nat := 0x77077700770777
def w264 : Nat := 0xffff8888ffffbbbb
def w265 : Nat := 0xccccc0c0ccffc0f0
def w266 : Nat := 0xffffc0c0ffffc0f0
def w267 : Nat := 0xffff8c8cffff8c8c
def w268 : Nat := 0xff88ff8cff88ff8c
def w269 : Nat := 0xa8a8bcbca8a8bcbc
def w270 : Nat := 0xaaaa8080aaaabfbf

def ZdI : Nat := 7378697629483820646
def ZjQ : List Nat := [0,1]
def ZxX : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
lemma ZdJ : Zw ZdI ZjQ ZxX = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZxY : List ZB := []
lemma Zuz : ∀ p ∈ ZxY, Zc true ZjQ ZdI p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZCB : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zlj : ZI := (ZCB.map (ZK true ZxY),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAQ : ZG true ZjQ ZdI Zlj := Zz (Zu Zuz (by decide +kernel)) (by decide +kernel)
def ZAR : List Nat := [2,4]
def ZAS : List Nat := [1,8]
def ZxZ := Zf Zlj.cuts
def Zya := Zf (Zlj.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyb : ZF true ZjQ ZdI ZxX Zlj 0 0 3 2 2 4 5 15 ZAR ZAS ZxZ Zya := Zv ZdJ ZAQ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCC : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjR : List (List Nat) := [[w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyc : Zr true ZdI 2 ZjR := Zj (nl := 0) (nx := []) (Zb ZCC 0 []) Zyb (Zq true ZdI 1) rfl rfl (by decide +kernel)
def ZDT := Zf ZjR
set_option maxRecDepth 16384 in
lemma ZDU : 1 = ZjR.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjS : ZN true ZjQ ZdI 3 := Zs ZdJ Zyc (by decide +kernel)

def ZcI : Nat := 3182967604875373612
def ZgM : List Nat := [0,1,2]
def Zyd : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma ZjT : Zw ZcI ZgM Zyd = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zye : Zc true ZgM ZcI (170,3,[1,2],false) := Zm (w := 1) ZjT ZdJ ZjS (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZsA : List ZB := [(170,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuA : ∀ p ∈ ZsA, Zc true ZgM ZcI p := by
  intro p hp
  simp only [ZsA, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zye
set_option maxRecDepth 16384 in
def ZCD : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zlk : ZI := (ZCD.map (ZK true ZsA),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAT : ZG true ZgM ZcI Zlk := Zz (Zu ZuA (by decide +kernel)) (by decide +kernel)
def ZAU : List Nat := [4,8,32]
def ZAV : List Nat := [1,2,16,64,128]
def Zyf := Zf Zlk.cuts
def Zyg := Zf (Zlk.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyh : ZF true ZgM ZcI Zyd Zlk 1 1 31 3 5 32 1057 32767 ZAU ZAV Zyf Zyg := Zv ZjT ZAT (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCE : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjU : List (List Nat) := [[w5,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyi : Zr true ZcI 3 ZjU := Zj (nl := 0) (nx := []) (Zb ZCE 2 [480]) Zyh (Zq true ZcI 2) rfl rfl (by decide +kernel)
def ZDV := Zf ZjU
set_option maxRecDepth 16384 in
lemma ZDW : 1 = ZjU.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyj : ZN true ZgM ZcI 4 := Zs ZjT Zyi (by decide +kernel)

def ZcJ : Nat := 1880844493789993498
def ZgN : List Nat := [0,1,2]
def Zyk : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZgO : Zw ZcJ ZgN Zyk = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zyl : Zc true ZgN ZcJ (51,3,[0,2],false) := Zm (w := 0) ZgO ZdJ ZjS (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZsB : List ZB := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuB : ∀ p ∈ ZsB, Zc true ZgN ZcJ p := by
  intro p hp
  simp only [ZsB, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zyl
set_option maxRecDepth 16384 in
def ZCF : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zll : ZI := (ZCF.map (ZK true ZsB),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAW : ZG true ZgN ZcJ Zll := Zz (Zu ZuB (by decide +kernel)) (by decide +kernel)
def ZAX : List Nat := [2,8,16]
def ZAY : List Nat := [1,4,32,64,128]
def Zym := Zf Zll.cuts
def Zyn := Zf (Zll.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyo : ZF true ZgN ZcJ Zyk Zll 1 1 31 3 5 32 1057 32767 ZAX ZAY Zym Zyn := Zv ZgO ZAW (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCG : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjV : List (List Nat) := [[w5,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyp : Zr true ZcJ 3 ZjV := Zj (nl := 0) (nx := []) (Zb ZCG 2 [480]) Zyo (Zq true ZcJ 2) rfl rfl (by decide +kernel)
def ZDX := Zf ZjV
set_option maxRecDepth 16384 in
lemma ZDY : 1 = ZjV.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsC : ZN true ZgN ZcJ 4 := Zs ZgO Zyp (by decide +kernel)

def Zck : Nat := 1736164148113840152
def ZjW : List Nat := [0,1,2]
def Zyq : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZjX : Zw Zck ZjW Zyq = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zyr : List ZB := []
lemma ZuC : ∀ p ∈ Zyr, Zc true ZjW Zck p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZCH : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zlm : ZI := (ZCH.map (ZK true Zyr),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAZ : ZG true ZjW Zck Zlm := Zz (Zu ZuC (by decide +kernel)) (by decide +kernel)
def ZBa : List Nat := [8,16]
def ZBb : List Nat := [1,2,4,32,64,128]
def Zys := Zf Zlm.cuts
def Zyt := Zf (Zlm.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjY : ZF true ZjW Zck Zyq Zlm 0 0 63 2 6 64 65 4095 ZBa ZBb Zys Zyt := Zv ZjX ZAZ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZsD : List (List Nat) := [[0,1,2,11,10,8,5,3,9,4,7,6,12,13,14]]
set_option maxRecDepth 16384 in
def ZjZ : List (List Nat) := [[w174,w204,w1],[w72,w123,w5],[w6,w205,w4],[0x2a2a2a2a2a2a2a2a,w1,w4],[0x3232323232323232,w5,w4],[0x4c4c4c4c4c4c4c4c,w5,w4],[0x5454545454545454,w1,w4],[w50,w1,w4],[w5,0xb0b0b0b0b0b0b0b0,w1],[w5,0xc8c8c8c8c8c8c8c8,w4],[w5,w1,0xd0d0d0d0d0d0d0d0],[w5,w1,0xf2f2f2f2f2f2f2f2],[w5,w1,0xf4f4f4f4f4f4f4f4],[w5,w96,w4],[w1,0xeaeaeaeaeaeaeaea,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyu : Zr true Zck 2 ZjZ := Zj (nl := 0) (nx := []) (Zb ZsD 0 []) ZjY (Zq true Zck 1) rfl rfl (by decide +kernel)
def Zyv := Zf ZjZ
set_option maxRecDepth 16384 in
lemma Zyw : 15 = ZjZ.length := rfl
set_option maxRecDepth 16384 in
def Zka : List (List Nat) := [[w174,w5,w1,w4],[w72,w5,w1,w4],[0x2222222222222222,w5,w1,w4],[w123,w5,w1,w4],[0x4444444444444444,w5,w1,w4],[w204,w5,w1,w4],[w6,w5,w1,w4],[w49,w5,w1,w4],[w5,w16,w1,w4],[w5,w1,w205,w4],[w5,w1,w4,0xfafafafafafafafa],[w5,w1,w4,w26]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyx : Zr true Zck 3 Zka := Zj (nl := 15) (nx := Zyv) (Zb ZsD 18 [0x73b62b2051b14310,764290]) ZjY Zyu Zyw rfl (by decide +kernel)
def Zyy := Zf Zka
set_option maxRecDepth 16384 in
lemma Zyz : 12 = Zka.length := rfl
set_option maxRecDepth 16384 in
def Zkb : List (List Nat) := [[w5,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyA : Zr true Zck 4 Zkb := Zj (nl := 12) (nx := Zyy) (Zb ZsD 12 [0x7135604a9280b]) ZjY Zyx Zyz rfl (by decide +kernel)
def ZDZ := Zf Zkb
set_option maxRecDepth 16384 in
lemma ZEa : 1 = Zkb.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsE : ZN true ZjW Zck 5 := Zs ZjX ZyA (by decide +kernel)

def Zba : Nat := 206042826916233948
def Zcl : List Nat := [0,1,2,3]
def ZyB : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zcm : Zw Zba Zcl ZyB = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZyC : Zc true Zcl Zba (3855,4,[0,1,3],false) := Zm (w := 0) Zcm ZjT Zyj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZyD : Zc true Zcl Zba (43690,4,[1,2,3],false) := Zm (w := 1) Zcm ZgO ZsC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZyE : Zc true Zcl Zba (13107,5,[0,3,2],false) := Zm (w := 0) Zcm ZjX ZsE (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZyF : Zc true Zcl Zba (2570,3,[1,3],false) := Zm (w := 1) Zcm ZdJ ZjS (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZsF : List ZB := [(3855,4,[0,1,3],false),(43690,4,[1,2,3],false),(13107,5,[0,3,2],false),(2570,3,[1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuD : ∀ p ∈ ZsF, Zc true Zcl Zba p := by
  intro p hp
  simp only [ZsF, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ZyC
  · exact ZyD
  · exact ZyE
  · exact ZyF
set_option maxRecDepth 16384 in
def ZCI : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,0,1)]),(2,[(2,0,1)]),(2,[(2,0,1),(1,2,3)]),(2,[(1,1,2)]),(2,[(1,1,2),(0,0,3)]),(2,[(2,1,2)])]
set_option maxRecDepth 16384 in
def Zln : ZI := (ZCI.map (ZK true ZsF),[],[[]],[2,3,4,6,7,9],[0,1,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBc : ZG true Zcl Zba Zln := Zz (Zu ZuD (by decide +kernel)) (by decide +kernel)
def ZBd : List Nat := [4,8,16,64,128,512]
def ZBe : List Nat := [1,2,32,256,1024,2048,4096,8192,16384,32768]
def ZyG := Zf Zln.cuts
def ZyH := Zf (Zln.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkc : ZF true Zcl Zba ZyB Zln 10 10 1023 6 10 1024 1127000493261825 1152921504606846975 ZBd ZBe ZyG ZyH := Zv Zcm ZBc (by decide +kernel)
set_option maxRecDepth 16384 in
def ZsG : List (List Nat) := [[3,2,4,7,9,5,10,0,1,11,8,6,12,13,15,14]]
set_option maxRecDepth 16384 in
def Zkd : List (List Nat) := [[w67,w144,w1,w4,w2],[w206,w5,w1,w2,w35],[w67,w5,w1,w207,w2],[w208,w1,w4,w2],[w208,w1,w4,w2,w35],[w5,w1,w207,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyI : Zr true Zba 4 Zkd := Zj (nl := 0) (nx := []) (Zb ZsG 7 [0x1e0b01ea2e0]) Zkc (Zq true Zba 3) rfl rfl (by decide +kernel)
def ZyJ := Zf Zkd
set_option maxRecDepth 16384 in
lemma ZyK : 6 = Zkd.length := rfl
set_option maxRecDepth 16384 in
def Zke : List (List Nat) := [[w67,w5,w1,w4,w2],[w206,w5,w1,w4,w2],[w144,w5,w1,w4,w2],[w5,w1,w4,w2,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyL : Zr true Zba 5 Zke := Zj (nl := 6) (nx := ZyJ) (Zb ZsG 65 [0x54e03b01b70e5226,0x91e41e0550e8600,0x1e2867790440041e,0xe03322061e024e0,0x9090e03e32e02b4b,0]) Zkc ZyI ZyK rfl (by decide +kernel)
def ZyM := Zf Zke
set_option maxRecDepth 16384 in
lemma ZyN : 4 = Zke.length := rfl
set_option maxRecDepth 16384 in
def Zkf : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyO : Zr true Zba 6 Zkf := Zj (nl := 4) (nx := ZyM) (Zb ZsG 15 [0x76e100681b1e03e1,38699]) Zkc ZyL ZyN rfl (by decide +kernel)
def ZEb := Zf Zkf
set_option maxRecDepth 16384 in
lemma ZEc : 1 = Zkf.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsH : ZN true Zcl Zba 7 := Zs Zcm ZyO (by decide +kernel)

def ZcK : Nat := 2305916402151736
def ZgP : List Nat := [0,1,2,3,4]
def ZyP : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
lemma Zlo : Zw ZcK ZgP ZyP = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZyQ : Zc true ZgP ZcK (65535,7,[0,2,3,1],false) := Zm (w := 0) Zlo Zcm ZsH (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZsI : List ZB := [(65535,7,[0,2,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuE : ∀ p ∈ ZsI, Zc true ZgP ZcK p := by
  intro p hp
  simp only [ZsI, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZyQ
set_option maxRecDepth 16384 in
def ZCJ : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zlp : ZI := (ZCJ.map (ZK true ZsI),[],[[]],[3,4,5,8,12,13,19],[0,1,2,6,7,9,10,11,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBf : ZG true ZgP ZcK Zlp := Zz (Zu ZuE (by decide +kernel)) (by decide +kernel)
def ZBg : List Nat := [8,16,32,256,4096,8192,524288]
def ZBh : List Nat := [1,2,4,64,128,512,1024,2048,16384,32768,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZyR := Zf Zlp.cuts
def ZyS := Zf (Zlp.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyT : ZF true ZgP ZcK ZyP Zlp 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) ZBg ZBh ZyR ZyS := Zv Zlo ZBf (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCK : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zkg : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyU : Zr true ZcK 7 Zkg := Zj (nl := 0) (nx := []) (Zb ZCK 2 [118752]) ZyT (Zq true ZcK 6) rfl rfl (by decide +kernel)
def ZEd := Zf Zkg
set_option maxRecDepth 16384 in
lemma ZEe : 1 = Zkg.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZCL : ZN true ZgP ZcK 8 := Zs Zlo ZyU (by decide +kernel)

def ZdK : Nat := 12154274953883855020
def Zkh : List Nat := [0,1,2,3]
def ZyV : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZsJ : Zw ZdK Zkh ZyV = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZyW : List ZB := []
lemma ZuF : ∀ p ∈ ZyW, Zc true Zkh ZdK p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZCM : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zlq : ZI := (ZCM.map (ZK true ZyW),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBi : ZG true Zkh ZdK Zlq := Zz (Zu ZuF (by decide +kernel)) (by decide +kernel)
def ZBj : List Nat := [4,8,32,128,2048,8192,32768]
def ZBk : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def ZyX := Zf Zlq.cuts
def ZyY := Zf (Zlq.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyZ : ZF true Zkh ZdK ZyV Zlq 0 0 511 7 9 512 18049651735527937 9223372036854775807 ZBj ZBk ZyX ZyY := Zv ZsJ ZBi (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCN : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zki : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zza : Zr true ZdK 3 Zki := Zj (nl := 0) (nx := []) (Zb ZCN 0 []) ZyZ (Zq true ZdK 2) rfl rfl (by decide +kernel)
def ZEf := Zf Zki
set_option maxRecDepth 16384 in
lemma ZEg : 1 = Zki.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZCO : ZN true Zkh ZdK 4 := Zs ZsJ Zza (by decide +kernel)

def ZdL : Nat := 646839366466537722
def Zkj : List Nat := [0,1,2,3]
def Zzb : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZsK : Zw ZdL Zkj Zzb = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zzc : List ZB := []
lemma ZuG : ∀ p ∈ Zzc, Zc true Zkj ZdL p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZCP : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zlr : ZI := (ZCP.map (ZK true Zzc),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBl : ZG true Zkj ZdL Zlr := Zz (Zu ZuG (by decide +kernel)) (by decide +kernel)
def ZBm : List Nat := [2,8,16,32,64,128,2048]
def ZBn : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def Zzd := Zf Zlr.cuts
def Zze := Zf (Zlr.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzf : ZF true Zkj ZdL Zzb Zlr 0 0 511 7 9 512 18049651735527937 9223372036854775807 ZBm ZBn Zzd Zze := Zv ZsK ZBl (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCQ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zkk : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzg : Zr true ZdL 3 Zkk := Zj (nl := 0) (nx := []) (Zb ZCQ 0 []) Zzf (Zq true ZdL 2) rfl rfl (by decide +kernel)
def ZEh := Zf Zkk
set_option maxRecDepth 16384 in
lemma ZEi : 1 = Zkk.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZCR : ZN true Zkj ZdL 4 := Zs ZsK Zzg (by decide +kernel)

def ZdM : Nat := 3327647950551526958
def Zkl : List Nat := [0,1,2]
def Zzh : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
lemma Zaf : Zw ZdM Zkl Zzh = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zzi : List ZB := []
lemma ZuH : ∀ p ∈ Zzi, Zc true Zkl ZdM p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZCS : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zls : ZI := (ZCS.map (ZK true Zzi),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBo : ZG true Zkl ZdM Zls := Zz (Zu ZuH (by decide +kernel)) (by decide +kernel)
def ZBp : List Nat := [2,4,8,32]
def ZBq : List Nat := [1,16,64,128]
def Zzj := Zf Zls.cuts
def Zzk := Zf (Zls.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzl : ZF true Zkl ZdM Zzh Zls 0 0 15 4 4 16 4369 65535 ZBp ZBq Zzj Zzk := Zv Zaf ZBo (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCT : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zkm : List (List Nat) := [[w5,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzm : Zr true ZdM 2 Zkm := Zj (nl := 0) (nx := []) (Zb ZCT 0 []) Zzl (Zq true ZdM 1) rfl rfl (by decide +kernel)
def ZEj := Zf Zkm
set_option maxRecDepth 16384 in
lemma ZEk : 1 = Zkm.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zaj : ZN true Zkl ZdM 3 := Zs Zaf Zzm (by decide +kernel)

def ZcL : Nat := 646276407923050744
def ZgQ : List Nat := [0,1,2,3]
def Zzn : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma Zlt : Zw ZcL ZgQ Zzn = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zzo : Zc true ZgQ ZcL (52428,3,[0,2,3],false) := Zm (w := 2) Zlt Zaf Zaj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZsL : List ZB := [(52428,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuI : ∀ p ∈ ZsL, Zc true ZgQ ZcL p := by
  intro p hp
  simp only [ZsL, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zzo
set_option maxRecDepth 16384 in
def ZCU : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zlu : ZI := (ZCU.map (ZK true ZsL),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBr : ZG true ZgQ ZcL Zlu := Zz (Zu ZuI (by decide +kernel)) (by decide +kernel)
def ZBs : List Nat := [8,16,32,64,128,2048]
def ZBt : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def Zzp := Zf Zlu.cuts
def Zzq := Zf (Zlu.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzr : ZF true ZgQ ZcL Zzn Zlu 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 ZBs ZBt Zzp Zzq := Zv Zlt ZBr (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCV : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zkn : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzs : Zr true ZcL 3 Zkn := Zj (nl := 0) (nx := []) (Zb ZCV 1 [0]) Zzr (Zq true ZcL 2) rfl rfl (by decide +kernel)
def ZEl := Zf Zkn
set_option maxRecDepth 16384 in
lemma ZEm : 1 = Zkn.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZCW : ZN true ZgQ ZcL 4 := Zs Zlt Zzs (by decide +kernel)

def Zcn : Nat := 9852337469565601978
def Zeg : List Nat := [0,1,2,3]
def ZtD : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zlv : Zw Zcn Zeg ZtD = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZtE : List ZB := []
lemma ZsM : ∀ p ∈ ZtE, Zc true Zeg Zcn p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBu : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiA : ZI := (ZBu.map (ZK true ZtE),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzt : ZG true Zeg Zcn ZiA := Zz (Zu ZsM (by decide +kernel)) (by decide +kernel)
def Zzu : List Nat := [2,8,16,32,128,2048,32768]
def Zzv : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def ZuJ := Zf ZiA.cuts
def ZuK := Zf (ZiA.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuL : ZF true Zeg Zcn ZtD ZiA 0 0 511 7 9 512 18049651735527937 9223372036854775807 Zzu Zzv ZuJ ZuK := Zv Zlv Zzt (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBv : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgR : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuM : Zr true Zcn 3 ZgR := Zj (nl := 0) (nx := []) (Zb ZBv 0 []) ZuL (Zq true Zcn 2) rfl rfl (by decide +kernel)
def ZCX := Zf ZgR
set_option maxRecDepth 16384 in
lemma ZCY : 1 = ZgR.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBw : ZN true Zeg Zcn 4 := Zs Zlv ZuM (by decide +kernel)

def ZbH : Nat := 1080317444951510782
def ZcZ : List Nat := [0,1,2,3]
def ZtF : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma ZiB : Zw ZbH ZcZ ZtF = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuN : Zc true ZcZ ZbH (13107,3,[0,2,3],false) := Zm (w := 0) ZiB Zaf Zaj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlw : List ZB := [(13107,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsN : ∀ p ∈ Zlw, Zc true ZcZ ZbH p := by
  intro p hp
  simp only [Zlw, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuN
set_option maxRecDepth 16384 in
def ZBx : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiC : ZI := (ZBx.map (ZK true Zlw),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzw : ZG true ZcZ ZbH ZiC := Zz (Zu ZsN (by decide +kernel)) (by decide +kernel)
def Zzx : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def Zzy : List Nat := [1,256,4096,8192,16384,32768]
def ZuO := Zf ZiC.cuts
def ZuP := Zf (ZiC.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuQ : ZF true ZcZ ZbH ZtF ZiC 1 1 63 10 6 64 18300341342965825 1152921504606846975 Zzx Zzy ZuO ZuP := Zv ZiB Zzw (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBy : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgS : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuR : Zr true ZbH 3 ZgS := Zj (nl := 0) (nx := []) (Zb ZBy 1 [0]) ZuQ (Zq true ZbH 2) rfl rfl (by decide +kernel)
def ZCZ := Zf ZgS
set_option maxRecDepth 16384 in
lemma ZDa : 1 = ZgS.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBz : ZN true ZcZ ZbH 4 := Zs ZiB ZuR (by decide +kernel)

def Zco : Nat := 17220338886723170042
def Zeh : List Nat := [0,1,2,3]
def ZtG : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zlx : Zw Zco Zeh ZtG = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZtH : List ZB := []
lemma ZsO : ∀ p ∈ ZtH, Zc true Zeh Zco p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBA : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiD : ZI := (ZBA.map (ZK true ZtH),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzz : ZG true Zeh Zco ZiD := Zz (Zu ZsO (by decide +kernel)) (by decide +kernel)
def ZzA : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def ZzB : List Nat := [1,4,256,4096]
def ZuS := Zf ZiD.cuts
def ZuT := Zf (ZiD.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuU : ZF true Zeh Zco ZtG ZiD 0 0 15 12 4 16 18764998447377 281474976710655 ZzA ZzB ZuS ZuT := Zv Zlx Zzz (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBB : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgT : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuV : Zr true Zco 3 ZgT := Zj (nl := 0) (nx := []) (Zb ZBB 0 []) ZuU (Zq true Zco 2) rfl rfl (by decide +kernel)
def ZDb := Zf ZgT
set_option maxRecDepth 16384 in
lemma ZDc : 1 = ZgT.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBC : ZN true Zeh Zco 4 := Zs Zlx ZuV (by decide +kernel)

def Zcp : Nat := 12442509728149187756
def Zei : List Nat := [0,1,2]
def ZtI : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zda : Zw Zcp Zei ZtI = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZtJ : List ZB := []
lemma ZsP : ∀ p ∈ ZtJ, Zc true Zei Zcp p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBD : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiE : ZI := (ZBD.map (ZK true ZtJ),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzC : ZG true Zei Zcp ZiE := Zz (Zu ZsP (by decide +kernel)) (by decide +kernel)
def ZzD : List Nat := [4,8,32,128]
def ZzE : List Nat := [1,2,16,64]
def ZuW := Zf ZiE.cuts
def ZuX := Zf (ZiE.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuY : ZF true Zei Zcp ZtI ZiE 0 0 15 4 4 16 4369 65535 ZzD ZzE ZuW ZuX := Zv Zda ZzC (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBE : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgU : List (List Nat) := [[w5,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuZ : Zr true Zcp 2 ZgU := Zj (nl := 0) (nx := []) (Zb ZBE 0 []) ZuY (Zq true Zcp 1) rfl rfl (by decide +kernel)
def ZDd := Zf ZgU
set_option maxRecDepth 16384 in
lemma ZDe : 1 = ZgU.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZiF : ZN true Zei Zcp 3 := Zs Zda ZuZ (by decide +kernel)

def Zag : Nat := 47568910297923500
def Zau : List Nat := [0,1,2,3,4]
def ZtK : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
lemma ZaE : Zw Zag Zau ZtK = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zva : Zc true Zau Zag (16711935,4,[0,1,2,4],false) := Zm (w := 0) ZaE ZsJ ZCO (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvb : Zc true Zau Zag (252645135,4,[1,0,3,4],false) := Zm (w := 0) ZaE ZsK ZCR (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvc : Zc true Zau Zag (858993459,4,[0,2,3,4],false) := Zm (w := 0) ZaE Zlt ZCW (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvd : Zc true Zau Zag (3435973836,4,[4,3,2,0],true) := Zm (w := 2) ZaE Zlv ZBw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zve : Zc true Zau Zag (2863311530,4,[1,2,3,4],false) := Zm (w := 1) ZaE ZiB ZBz (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvf : Zc true Zau Zag (808464432,3,[0,3,4],false) := Zm (w := 4) ZaE Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvg : Zc true Zau Zag (168430090,3,[1,3,4],false) := Zm (w := 1) ZaE Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvh : Zc true Zau Zag (65535,4,[3,0,1,2],false) := Zm (w := 0) ZaE Zlx ZBC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvi : Zc true Zau Zag (255,3,[0,1,2],false) := Zm (w := 0) ZaE Zda ZiF (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zly : List ZB := [(16711935,4,[0,1,2,4],false),(252645135,4,[1,0,3,4],false),(858993459,4,[0,2,3,4],false),(3435973836,4,[4,3,2,0],true),(2863311530,4,[1,2,3,4],false),(808464432,3,[0,3,4],false),(168430090,3,[1,3,4],false),(65535,4,[3,0,1,2],false),(255,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsQ : ∀ p ∈ Zly, Zc true Zau Zag p := by
  intro p hp
  simp only [Zly, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zva
  · exact Zvb
  · exact Zvc
  · exact Zvd
  · exact Zve
  · exact Zvf
  · exact Zvg
  · exact Zvh
  · exact Zvi
set_option maxRecDepth 16384 in
def ZBF : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
set_option maxRecDepth 16384 in
def ZiG : ZI := (ZBF.map (ZK true Zly),[],[[]],[2,3,5,7,8,9,10,11,12,13,14,15,19,21,23],[0,1,4,6,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzF : ZG true Zau Zag ZiG := Zz (Zu ZsQ (by decide +kernel)) (by decide +kernel)
def ZzG : List Nat := [4,8,32,128,256,512,1024,2048,4096,8192,16384,32768,524288,2097152,8388608]
def ZzH : List Nat := [1,2,16,64,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zvj := Zf ZiG.cuts
def Zvk := Zf (ZiG.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zdb : ZF true Zau Zag ZtK ZiG 9 9 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) ZzG ZzH Zvj Zvk := Zv ZaE ZzF (by decide +kernel)
set_option maxRecDepth 16384 in
def ZiH : List (List Nat) := [[5,0,8,6,1,3,4,9,2,10,13,11,14,12,7,18],[16,17,15]]
set_option maxRecDepth 16384 in
def ZgV : List (List Nat) := [[w67,w4,w209,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvl : Zr true Zag 3 ZgV := Zj (nl := 0) (nx := []) (Zb ZiH 0 []) Zdb (Zq true Zag 2) rfl rfl (by decide +kernel)
def Zvm := Zf ZgV
set_option maxRecDepth 16384 in
lemma Zvn : 1 = ZgV.length := rfl
set_option maxRecDepth 16384 in
def ZgW : List (List Nat) := [[w67,w72,w4,w2,w0],[w67,w4,w26,w2,w0],[w67,w1,w4,w2,w175],[0xfc00fc00fc00fc,w5,w4,w2,w0],[w5,w1,w4,w2,w175],[w5,w4,w2,w209,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvo : Zr true Zag 4 ZgW := Zj (nl := 1) (nx := Zvm) (Zb ZiH 4 [1799]) Zdb Zvl Zvn rfl (by decide +kernel)
def Zvp := Zf ZgW
set_option maxRecDepth 16384 in
lemma Zvq : 6 = ZgW.length := rfl
set_option maxRecDepth 16384 in
def ZgX : List (List Nat) := [[0xaaaa0000aaaa,w5,w1,w4,w2,w0],[w67,w5,w1,w4,w2,w0],[w67,w1,w4,w2,w0],[w210,w5,w4,w2,w0],[0xf000f000f000f0,w5,w1,w2,w0],[w72,w5,w4,w2,w0],[w5,w1,w2,w35,w0],[w5,w4,w26,w2,w0],[w5,w4,w2,w22,w0],[w1,w4,w2,0xffaaffaaffaaffaa,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvr : Zr true Zag 5 ZgX := Zj (nl := 6) (nx := Zvp) (Zb ZiH 60 [0xe03e27920b0e63ba,0xe10e310e42e10,0x44001e14070e301b,0x12b04040e0930033,0x62e133551e01e]) Zdb Zvo Zvq rfl (by decide +kernel)
def Zvs := Zf ZgX
set_option maxRecDepth 16384 in
lemma Zvt : 10 = ZgX.length := rfl
set_option maxRecDepth 16384 in
def ZgY : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvu : Zr true Zag 6 ZgY := Zj (nl := 10) (nx := Zvs) (Zb ZiH 42 [0x6220b94b612e3558,0xb86b5001b85b5337,0x4022a47b02285222,738]) Zdb Zvr Zvt rfl (by decide +kernel)
def ZDf := Zf ZgY
set_option maxRecDepth 16384 in
lemma ZDg : 1 = ZgY.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtL : ZN true Zau Zag 7 := Zs ZaE Zvu (by decide +kernel)

def ZbI : Nat := 3237011625050123500
def Zdc : List Nat := [0,1,2,3]
def ZtM : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
lemma ZiI : Zw ZbI Zdc ZtM = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvv : Zc true Zdc ZbI (65280,4,[0,1,2],false) := Zm (w := 8) ZiI ZjT Zyj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlz : List ZB := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsR : ∀ p ∈ Zlz, Zc true Zdc ZbI p := by
  intro p hp
  simp only [Zlz, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zvv
set_option maxRecDepth 16384 in
def ZBG : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiJ : ZI := (ZBG.map (ZK true Zlz),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzI : ZG true Zdc ZbI ZiJ := Zz (Zu ZsR (by decide +kernel)) (by decide +kernel)
def ZzJ : List Nat := [4,8,32,64,128,1024,2048,8192]
def ZzK : List Nat := [1,2,16,256,512,4096,16384,32768]
def Zvw := Zf ZiJ.cuts
def Zvx := Zf (ZiJ.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvy : ZF true Zdc ZbI ZtM ZiJ 1 1 255 8 8 256 72340172838076673 18446744073709551615 ZzJ ZzK Zvw Zvx := Zv ZiI ZzI (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBH : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgZ : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvz : Zr true ZbI 4 ZgZ := Zj (nl := 0) (nx := []) (Zb ZBH 2 [1504]) Zvy (Zq true ZbI 3) rfl rfl (by decide +kernel)
def ZDh := Zf ZgZ
set_option maxRecDepth 16384 in
lemma ZDi : 1 = ZgZ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBI : ZN true Zdc ZbI 5 := Zs ZiI Zvz (by decide +kernel)

def ZbJ : Nat := 17883041233864840
def Zdd : List Nat := [0,1,2,3,4]
def ZtN : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,18,22),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
lemma ZiK : Zw ZbJ Zdd ZtN = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvA : Zc true Zdd ZbJ (16711935,5,[0,4,1,2],false) := Zm (w := 0) ZiK ZiI ZBI (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlA : List ZB := [(16711935,5,[0,4,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsS : ∀ p ∈ ZlA, Zc true Zdd ZbJ p := by
  intro p hp
  simp only [ZlA, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZvA
set_option maxRecDepth 16384 in
def ZBJ : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiL : ZI := (ZBJ.map (ZK true ZlA),[],[[]],[3,7,11,15,16,17,18,19,20,21],[0,1,2,4,5,6,8,9,10,12,13,14,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzL : ZG true Zdd ZbJ ZiL := Zz (Zu ZsS (by decide +kernel)) (by decide +kernel)
def ZzM : List Nat := [8,128,2048,32768,65536,131072,262144,524288,1048576,2097152]
def ZzN : List Nat := [1,2,4,16,32,64,256,512,1024,4096,8192,16384,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZvB := Zf ZiL.cuts
def ZvC := Zf (ZiL.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvD : ZF true Zdd ZbJ ZtN ZiL 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) ZzM ZzN ZvB ZvC := Zv ZiK ZzL (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBK : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zha : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvE : Zr true ZbJ 5 Zha := Zj (nl := 0) (nx := []) (Zb ZBK 2 [2528]) ZvD (Zq true ZbJ 4) rfl rfl (by decide +kernel)
def ZDj := Zf Zha
set_option maxRecDepth 16384 in
lemma ZDk : 1 = Zha.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBL : ZN true Zdd ZbJ 6 := Zs ZiK ZvE (by decide +kernel)

def ZbK : Nat := 206319903846498012
def Zde : List Nat := [0,1,2,3,4]
def ZtO : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
lemma ZiM : Zw ZbK Zde ZtO = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvF : Zc true Zde ZbK (4294901760,7,[0,1,2,3],false) := Zm (w := 16) ZiM Zcm ZsH (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlB : List ZB := [(4294901760,7,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsT : ∀ p ∈ ZlB, Zc true Zde ZbK p := by
  intro p hp
  simp only [ZlB, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZvF
set_option maxRecDepth 16384 in
def ZBM : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiN : ZI := (ZBM.map (ZK true ZlB),[],[[]],[2,3,4,6,7,9,10,11,12,13,14,15,18,19,20,22,23,25],[0,1,5,8,16,17,21,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzO : ZG true Zde ZbK ZiN := Zz (Zu ZsT (by decide +kernel)) (by decide +kernel)
def ZzP : List Nat := [4,8,16,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,4194304,8388608,33554432]
def ZzQ : List Nat := [1,2,32,256,65536,131072,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZvG := Zf ZiN.cuts
def ZvH := Zf (ZiN.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvI : ZF true Zde ZbK ZtO ZiN 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) ZzP ZzQ ZvG ZvH := Zv ZiM ZzO (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBN : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhb : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvJ : Zr true ZbK 7 Zhb := Zj (nl := 0) (nx := []) (Zb ZBN 2 [118752]) ZvI (Zq true ZbK 6) rfl rfl (by decide +kernel)
def ZDl := Zf Zhb
set_option maxRecDepth 16384 in
lemma ZDm : 1 = Zhb.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBO : ZN true Zde ZbK 8 := Zs ZiM ZvJ (by decide +kernel)

def ZbL : Nat := 1943895850660535034
def Zdf : List Nat := [0,1,2,3]
def ZtP : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
lemma Zej : Zw ZbL Zdf ZtP = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvK : Zc true Zdf ZbL (65280,4,[0,1,2],false) := Zm (w := 8) Zej ZgO ZsC (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlC : List ZB := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsU : ∀ p ∈ ZlC, Zc true Zdf ZbL p := by
  intro p hp
  simp only [ZlC, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZvK
set_option maxRecDepth 16384 in
def ZBP : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiO : ZI := (ZBP.map (ZK true ZlC),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzR : ZG true Zdf ZbL ZiO := Zz (Zu ZsU (by decide +kernel)) (by decide +kernel)
def ZzS : List Nat := [2,8,16,32,64,128,512,2048,4096]
def ZzT : List Nat := [1,4,256,1024,8192,16384,32768]
def ZvL := Zf ZiO.cuts
def ZvM := Zf (ZiO.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvN : ZF true Zdf ZbL ZtP ZiO 1 1 127 9 7 128 72624976668147841 9223372036854775807 ZzS ZzT ZvL ZvM := Zv Zej ZzR (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBQ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhc : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvO : Zr true ZbL 4 Zhc := Zj (nl := 0) (nx := []) (Zb ZBQ 2 [1504]) ZvN (Zq true ZbL 3) rfl rfl (by decide +kernel)
def ZDn := Zf Zhc
set_option maxRecDepth 16384 in
lemma ZDo : 1 = Zhc.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtQ : ZN true Zdf ZbL 5 := Zs Zej ZvO (by decide +kernel)

def Zcq : Nat := 182961526633267850
def Zek : List Nat := [0,1,2,3]
def ZtR : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
lemma ZlD : Zw Zcq Zek ZtR = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZtS : List ZB := []
lemma ZsV : ∀ p ∈ ZtS, Zc true Zek Zcq p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBR : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiP : ZI := (ZBR.map (ZK true ZtS),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzU : ZG true Zek Zcq ZiP := Zz (Zu ZsV (by decide +kernel)) (by decide +kernel)
def ZzV : List Nat := [2,8,128,512]
def ZzW : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def ZvP := Zf ZiP.cuts
def ZvQ := Zf (ZiP.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvR : ZF true Zek Zcq ZtR ZiP 0 0 4095 4 12 4096 68736258049 281474976710655 ZzV ZzW ZvP ZvQ := Zv ZlD ZzU (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBS : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhd : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvS : Zr true Zcq 3 Zhd := Zj (nl := 0) (nx := []) (Zb ZBS 0 []) ZvR (Zq true Zcq 2) rfl rfl (by decide +kernel)
def ZDp := Zf Zhd
set_option maxRecDepth 16384 in
lemma ZDq : 1 = Zhd.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBT : ZN true Zek Zcq 4 := Zs ZlD ZvS (by decide +kernel)

def Zcr : Nat := 12948046500200494
def Zel : List Nat := [0,1,2,3]
def ZtT : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zdg : Zw Zcr Zel ZtT = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZtU : List ZB := []
lemma ZsW : ∀ p ∈ ZtU, Zc true Zel Zcr p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBU : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiQ : ZI := (ZBU.map (ZK true ZtU),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzX : ZG true Zel Zcr ZiQ := Zz (Zu ZsW (by decide +kernel)) (by decide +kernel)
def ZzY : List Nat := [2,4,8,32]
def ZzZ : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def ZvT := Zf ZiQ.cuts
def ZvU := Zf (ZiQ.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvV : ZF true Zel Zcr ZtT ZiQ 0 0 4095 4 12 4096 68736258049 281474976710655 ZzY ZzZ ZvT ZvU := Zv Zdg ZzX (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBV : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhe : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvW : Zr true Zcr 3 Zhe := Zj (nl := 0) (nx := []) (Zb ZBV 0 []) ZvV (Zq true Zcr 2) rfl rfl (by decide +kernel)
def ZDr := Zf Zhe
set_option maxRecDepth 16384 in
lemma ZDs : 1 = Zhe.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZiR : ZN true Zel Zcr 4 := Zs Zdg ZvW (by decide +kernel)

def Zbt : Nat := 2307849137435386
def Zcs : List Nat := [0,1,2,3,4]
def ZtV : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
lemma Zdh : Zw Zbt Zcs ZtV = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvX : Zc true Zcs Zbt (252645135,4,[0,1,4,3],false) := Zm (w := 0) Zdh ZlD ZBT (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvY : Zc true Zcs Zbt (3435973836,4,[0,2,4,3],false) := Zm (w := 2) Zdh Zdg ZiR (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlE : List ZB := [(252645135,4,[0,1,4,3],false),(3435973836,4,[0,2,4,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsX : ∀ p ∈ ZlE, Zc true Zcs Zbt p := by
  intro p hp
  simp only [ZlE, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ZvX
  · exact ZvY
set_option maxRecDepth 16384 in
def ZBW : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def ZiS : ZI := (ZBW.map (ZK true ZlE),[],[[]],[1,3,4,5,6,7,9,12,13,19],[0,2,8,10,11,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAa : ZG true Zcs Zbt ZiS := Zz (Zu ZsX (by decide +kernel)) (by decide +kernel)
def ZAb : List Nat := [2,8,16,32,64,128,512,4096,8192,524288]
def ZAc : List Nat := [1,4,256,1024,2048,16384,32768,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZvZ := Zf ZiS.cuts
def Zwa := Zf (ZiS.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwb : ZF true Zcs Zbt ZtV ZiS 2 2 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) ZAb ZAc ZvZ Zwa := Zv Zdh ZAa (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBX : List (List Nat) := [[0,1]]
set_option maxRecDepth 16384 in
def Zhf : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwc : Zr true Zbt 5 Zhf := Zj (nl := 0) (nx := []) (Zb ZBX 4 [4352]) Zwb (Zq true Zbt 4) rfl rfl (by decide +kernel)
def ZDt := Zf Zhf
set_option maxRecDepth 16384 in
lemma ZDu : 1 = Zhf.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtW : ZN true Zcs Zbt 6 := Zs Zdh Zwc (by decide +kernel)

def ZbM : Nat := 110339874523447688
def Zdi : List Nat := [0,1,2,3]
def ZtX : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
lemma ZiT : Zw ZbM Zdi ZtX = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwd : Zc true Zdi ZbM (3855,5,[0,1,3],false) := Zm (w := 0) ZiT ZjX ZsE (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlF : List ZB := [(3855,5,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsY : ∀ p ∈ ZlF, Zc true Zdi ZbM p := by
  intro p hp
  simp only [ZlF, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zwd
set_option maxRecDepth 16384 in
def ZBY : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiU : ZI := (ZBY.map (ZK true ZlF),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAd : ZG true Zdi ZbM ZiU := Zz (Zu ZsY (by decide +kernel)) (by decide +kernel)
def ZAe : List Nat := [8,128,256]
def ZAf : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def Zwe := Zf ZiU.cuts
def Zwf := Zf (ZiU.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwg : ZF true Zdi ZbM ZtX ZiU 1 1 8191 3 13 8192 67117057 549755813887 ZAe ZAf Zwe Zwf := Zv ZiT ZAd (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBZ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhg : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwh : Zr true ZbM 5 Zhg := Zj (nl := 0) (nx := []) (Zb ZBZ 2 [53216]) Zwg (Zq true ZbM 4) rfl rfl (by decide +kernel)
def ZDv := Zf Zhg
set_option maxRecDepth 16384 in
lemma ZDw : 1 = Zhg.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZCa : ZN true Zdi ZbM 6 := Zs ZiT Zwh (by decide +kernel)

def ZbN : Nat := 110526791500213128
def Zdj : List Nat := [0,1,2,3,4]
def ZtY : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,9,25)]
set_option maxHeartbeats 0 in
lemma ZiV : Zw ZbN Zdj ZtY = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwi : Zc true Zdj ZbN (4294901760,6,[0,1,2,3],false) := Zm (w := 16) ZiV ZiT ZCa (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlG : List ZB := [(4294901760,6,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsZ : ∀ p ∈ ZlG, Zc true Zdj ZbN p := by
  intro p hp
  simp only [ZlG, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zwi
set_option maxRecDepth 16384 in
def ZCb : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiW : ZI := (ZCb.map (ZK true ZlG),[],[[]],[3,7,8,9,11,13,15,19,23,24],[0,1,2,4,5,6,10,12,14,16,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAg : ZG true Zdj ZbN ZiW := Zz (Zu ZsZ (by decide +kernel)) (by decide +kernel)
def ZAh : List Nat := [8,128,256,512,2048,8192,32768,524288,8388608,16777216]
def ZAi : List Nat := [1,2,4,16,32,64,1024,4096,16384,65536,131072,262144,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zwj := Zf ZiW.cuts
def Zwk := Zf (ZiW.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwl : ZF true Zdj ZbN ZtY ZiW 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) ZAh ZAi Zwj Zwk := Zv ZiV ZAg (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCc : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhh : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwm : Zr true ZbN 6 Zhh := Zj (nl := 0) (nx := []) (Zb ZCc 2 [135136]) Zwl (Zq true ZbN 5) rfl rfl (by decide +kernel)
def ZDx := Zf Zhh
set_option maxRecDepth 16384 in
lemma ZDy : 1 = Zhh.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZCd : ZN true Zdj ZbN 7 := Zs ZiV Zwm (by decide +kernel)

def ZbO : Nat := 7957419012188434030
def Zdk : List Nat := [0,1,2]
def ZtZ : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
lemma ZiX : Zw ZbO Zdk ZtZ = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwn : Zc true Zdk ZbO (240,3,[0,1],false) := Zm (w := 4) ZiX ZdJ ZjS (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlH : List ZB := [(240,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zta : ∀ p ∈ ZlH, Zc true Zdk ZbO p := by
  intro p hp
  simp only [ZlH, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zwn
set_option maxRecDepth 16384 in
def ZCe : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiY : ZI := (ZCe.map (ZK true ZlH),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAj : ZG true Zdk ZbO ZiY := Zz (Zu Zta (by decide +kernel)) (by decide +kernel)
def ZAk : List Nat := [2,4,8,32,64]
def ZAl : List Nat := [1,16,128]
def Zwo := Zf ZiY.cuts
def Zwp := Zf (ZiY.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwq : ZF true Zdk ZbO ZtZ ZiY 1 1 7 5 3 8 4681 32767 ZAk ZAl Zwo Zwp := Zv ZiX ZAj (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCf : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhi : List (List Nat) := [[w5,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwr : Zr true ZbO 3 Zhi := Zj (nl := 0) (nx := []) (Zb ZCf 2 [480]) Zwq (Zq true ZbO 2) rfl rfl (by decide +kernel)
def ZDz := Zf Zhi
set_option maxRecDepth 16384 in
lemma ZDA : 1 = Zhi.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZCg : ZN true Zdk ZbO 4 := Zs ZiX Zwr (by decide +kernel)

def ZbP : Nat := 552262331160725418
def Zdl : List Nat := [0,1,2,3]
def Zua : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zem : Zw ZbP Zdl Zua = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zws : Zc true Zdl ZbP (3855,4,[0,3,1],false) := Zm (w := 0) Zem ZiX ZCg (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlI : List ZB := [(3855,4,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztb : ∀ p ∈ ZlI, Zc true Zdl ZbP p := by
  intro p hp
  simp only [ZlI, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zws
set_option maxRecDepth 16384 in
def ZCh : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiZ : ZI := (ZCh.map (ZK true ZlI),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAm : ZG true Zdl ZbP ZiZ := Zz (Zu Ztb (by decide +kernel)) (by decide +kernel)
def ZAn : List Nat := [2,8,32,128,256,512,1024]
def ZAo : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def Zwt := Zf ZiZ.cuts
def Zwu := Zf (ZiZ.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwv : ZF true Zdl ZbP Zua ZiZ 1 1 511 7 9 512 18049651735527937 9223372036854775807 ZAn ZAo Zwt Zwu := Zv Zem ZAm (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCi : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhj : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zww : Zr true ZbP 4 Zhj := Zj (nl := 0) (nx := []) (Zb ZCi 2 [1504]) Zwv (Zq true ZbP 3) rfl rfl (by decide +kernel)
def ZDB := Zf Zhj
set_option maxRecDepth 16384 in
lemma ZDC : 1 = Zhj.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zub : ZN true Zdl ZbP 5 := Zs Zem Zww (by decide +kernel)

def Zbe : Nat := 166072770328658510
def Zct : List Nat := [0,1,2,3]
def Zuc : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZbQ : Zw Zbe Zct Zuc = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwx : Zc true Zct Zbe (3855,3,[0,1,3],false) := Zm (w := 0) ZbQ Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwy : Zc true Zct Zbe (255,3,[1,0,2],false) := Zm (w := 0) ZbQ Zaf Zaj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlJ : List ZB := [(3855,3,[0,1,3],false),(255,3,[1,0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztc : ∀ p ∈ ZlJ, Zc true Zct Zbe p := by
  intro p hp
  simp only [ZlJ, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Zwx
  · exact Zwy
set_option maxRecDepth 16384 in
def ZCj : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def Zja : ZI := (ZCj.map (ZK true ZlJ),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAp : ZG true Zct Zbe Zja := Zz (Zu Ztc (by decide +kernel)) (by decide +kernel)
def ZAq : List Nat := [2,4,8,64,512]
def ZAr : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def Zwz := Zf Zja.cuts
def ZwA := Zf (Zja.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkQ : ZF true Zct Zbe Zuc Zja 2 2 2047 5 11 2048 17600780175361 36028797018963967 ZAq ZAr Zwz ZwA := Zv ZbQ ZAp (by decide +kernel)
set_option maxRecDepth 16384 in
def Zud : List (List Nat) := [[0,3,1,2]]
set_option maxRecDepth 16384 in
def Zhk : List (List Nat) := [[w210,w5,w1,w4],[w174,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwB : Zr true Zbe 3 Zhk := Zj (nl := 0) (nx := []) (Zb Zud 0 []) ZkQ (Zq true Zbe 2) rfl rfl (by decide +kernel)
def ZwC := Zf Zhk
set_option maxRecDepth 16384 in
lemma ZwD : 2 = Zhk.length := rfl
set_option maxRecDepth 16384 in
def Zhl : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwE : Zr true Zbe 4 Zhl := Zj (nl := 2) (nx := ZwC) (Zb Zud 4 [12816]) ZkQ ZwB ZwD rfl (by decide +kernel)
def ZDD := Zf Zhl
set_option maxRecDepth 16384 in
lemma ZDE : 1 = Zhl.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjb : ZN true Zct Zbe 5 := Zs ZbQ ZwE (by decide +kernel)

def ZbR : Nat := 163820936154710598
def Zdm : List Nat := [0,1,2,3]
def Zue : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zjc : Zw ZbR Zdm Zue = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwF : Zc true Zdm ZbR (255,4,[1,2,0],false) := Zm (w := 0) Zjc ZgO ZsC (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlK : List ZB := [(255,4,[1,2,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztd : ∀ p ∈ ZlK, Zc true Zdm ZbR p := by
  intro p hp
  simp only [ZlK, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZwF
set_option maxRecDepth 16384 in
def ZCk : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zjd : ZI := (ZCk.map (ZK true ZlK),[],[[]],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAs : ZG true Zdm ZbR Zjd := Zz (Zu Ztd (by decide +kernel)) (by decide +kernel)
def ZAt : List Nat := [2,4,64,512]
def ZAu : List Nat := [1,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def ZwG := Zf Zjd.cuts
def ZwH := Zf (Zjd.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwI : ZF true Zdm ZbR Zue Zjd 1 1 4095 4 12 4096 68736258049 281474976710655 ZAt ZAu ZwG ZwH := Zv Zjc ZAs (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCl : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhm : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwJ : Zr true ZbR 4 Zhm := Zj (nl := 0) (nx := []) (Zb ZCl 2 [1504]) ZwI (Zq true ZbR 3) rfl rfl (by decide +kernel)
def ZDF := Zf Zhm
set_option maxRecDepth 16384 in
lemma ZDG : 1 = Zhm.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZCm : ZN true Zdm ZbR 5 := Zs Zjc ZwJ (by decide +kernel)

def Zcu : Nat := 16918030148870662856
def Zen : List Nat := [0,1,2,3]
def Zuf : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zeo : Zw Zcu Zen Zuf = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zug : List ZB := []
lemma Zte : ∀ p ∈ Zug, Zc true Zen Zcu p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZCn : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zje : ZI := (ZCn.map (ZK true Zug),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAv : ZG true Zen Zcu Zje := Zz (Zu Zte (by decide +kernel)) (by decide +kernel)
def ZAw : List Nat := [8,64,128,512,2048,8192,16384,32768]
def ZAx : List Nat := [1,2,4,16,32,256,1024,4096]
def ZwK := Zf Zje.cuts
def ZwL := Zf (Zje.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwM : ZF true Zen Zcu Zuf Zje 0 0 255 8 8 256 72340172838076673 18446744073709551615 ZAw ZAx ZwK ZwL := Zv Zeo ZAv (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCo : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhn : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwN : Zr true Zcu 3 Zhn := Zj (nl := 0) (nx := []) (Zb ZCo 0 []) ZwM (Zq true Zcu 2) rfl rfl (by decide +kernel)
def ZDH := Zf Zhn
set_option maxRecDepth 16384 in
lemma ZDI : 1 = Zhn.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZlL : ZN true Zen Zcu 4 := Zs Zeo ZwN (by decide +kernel)

def Zal : Nat := 11926583017889578
def ZaK : List Nat := [0,1,2,3,4]
def Zuh : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
lemma ZaU : Zw Zal ZaK Zuh = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwO : Zc true ZaK Zal (65535,5,[3,1,0,2],false) := Zm (w := 0) ZaU Zej ZtQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwP : Zc true ZaK Zal (858993459,5,[0,2,4,3],false) := Zm (w := 0) ZaU Zem Zub (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwQ : Zc true ZaK Zal (3435973836,5,[0,3,2,4],false) := Zm (w := 2) ZaU ZbQ Zjb (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwR : Zc true ZaK Zal (4042322160,5,[0,3,1,4],false) := Zm (w := 4) ZaU Zjc ZCm (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwS : Zc true ZaK Zal (50529027,3,[0,3,4],false) := Zm (w := 0) ZaU Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwT : Zc true ZaK Zal (202116108,3,[0,3,4],false) := Zm (w := 2) ZaU Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwU : Zc true ZaK Zal (2863311530,4,[2,3,4,1],true) := Zm (w := 1) ZaU Zeo ZlL (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlM : List ZB := [(65535,5,[3,1,0,2],false),(858993459,5,[0,2,4,3],false),(3435973836,5,[0,3,2,4],false),(4042322160,5,[0,3,1,4],false),(50529027,3,[0,3,4],false),(202116108,3,[0,3,4],false),(2863311530,4,[2,3,4,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztf : ∀ p ∈ ZlM, Zc true ZaK Zal p := by
  intro p hp
  simp only [ZlM, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZwO
  · exact ZwP
  · exact ZwQ
  · exact ZwR
  · exact ZwS
  · exact ZwT
  · exact ZwU
set_option maxRecDepth 16384 in
def ZCp : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[(0,2,3)]),(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,1)]),(4,[]),(5,[]),(6,[]),(2,[(2,1,3)]),(1,[(3,2,3)]),(3,[(2,1,3)])]
set_option maxRecDepth 16384 in
def Zjf : ZI := (ZCp.map (ZK true ZlM),[],[[]],[1,3,5,8,9,10,11,12,14,17,19,21],[0,2,4,6,7,13,15,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAy : ZG true ZaK Zal Zjf := Zz (Zu Ztf (by decide +kernel)) (by decide +kernel)
def ZAz : List Nat := [2,8,32,256,512,1024,2048,4096,16384,131072,524288,2097152]
def ZAA : List Nat := [1,4,16,64,128,8192,32768,65536,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZwV := Zf Zjf.cuts
def ZwW := Zf (Zjf.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zdn : ZF true ZaK Zal Zuh Zjf 13 13 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) ZAz ZAA ZwV ZwW := Zv ZaU ZAy (by decide +kernel)
set_option maxRecDepth 16384 in
def Zjg : List (List Nat) := [[5,3,2,4,13,7,9,10,11,14,12,15,16,0,17,8],[6,1]]
set_option maxRecDepth 16384 in
def Zho : List (List Nat) := [[w124,w67,w49,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwX : Zr true Zal 3 Zho := Zj (nl := 0) (nx := []) (Zb Zjg 0 []) Zdn (Zq true Zal 2) rfl rfl (by decide +kernel)
def ZwY := Zf Zho
set_option maxRecDepth 16384 in
lemma ZwZ : 1 = Zho.length := rfl
set_option maxRecDepth 16384 in
def Zhp : List (List Nat) := [[w124,w67,w5,w1,w4],[w124,w49,w5,w1,w2],[w124,w144,w5,w1,w4],[w67,w49,w1,w2,w0],[w5,w1,w4,w2,w175]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxa : Zr true Zal 4 Zhp := Zj (nl := 1) (nx := ZwY) (Zb Zjg 2 [228]) Zdn ZwX ZwZ rfl (by decide +kernel)
def Zxb := Zf Zhp
set_option maxRecDepth 16384 in
lemma Zxc : 5 = Zhp.length := rfl
set_option maxRecDepth 16384 in
def Zhq : List (List Nat) := [[w124,w5,w1,w4,w2],[w67,w5,w1,w4,w2,w0],[w49,w5,w1,w2,w0],[w144,w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxd : Zr true Zal 5 Zhq := Zj (nl := 5) (nx := Zxb) (Zb Zjg 34 [0x7aa40ba9782b2b87,0x662e50041b23b318,0xb1396b5b4b1b]) Zdn Zxa Zxc rfl (by decide +kernel)
def Zxe := Zf Zhq
set_option maxRecDepth 16384 in
lemma Zxf : 4 = Zhq.length := rfl
set_option maxRecDepth 16384 in
def Zhr : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxg : Zr true Zal 6 Zhr := Zj (nl := 4) (nx := Zxe) (Zb Zjg 26 [0x6961b1e00b0331e1,0x25e03e11e33e01e2,9246]) Zdn Zxd Zxf rfl (by decide +kernel)
def ZDJ := Zf Zhr
set_option maxRecDepth 16384 in
lemma ZDK : 1 = Zhr.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zui : ZN true ZaK Zal 7 := Zs ZaU Zxg (by decide +kernel)

def ZbS : Nat := 264027556895392682
def Zdo : List Nat := [0,1,2,3]
def Zuj : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zep : Zw ZbS Zdo Zuj = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zxh : Zc true Zdo ZbS (3855,3,[0,3,1],false) := Zm (w := 0) Zep Zaf Zaj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlN : List ZB := [(3855,3,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztg : ∀ p ∈ ZlN, Zc true Zdo ZbS p := by
  intro p hp
  simp only [ZlN, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zxh
set_option maxRecDepth 16384 in
def ZCq : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zjh : ZI := (ZCq.map (ZK true ZlN),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAB : ZG true Zdo ZbS Zjh := Zz (Zu Ztg (by decide +kernel)) (by decide +kernel)
def ZAC : List Nat := [2,8,32,128,256,512]
def ZAD : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def Zxi := Zf Zjh.cuts
def Zxj := Zf (Zjh.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxk : ZF true Zdo ZbS Zuj Zjh 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 ZAC ZAD Zxi Zxj := Zv Zep ZAB (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCr : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhs : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxl : Zr true ZbS 3 Zhs := Zj (nl := 0) (nx := []) (Zb ZCr 1 [0]) Zxk (Zq true ZbS 2) rfl rfl (by decide +kernel)
def ZDL := Zf Zhs
set_option maxRecDepth 16384 in
lemma ZDM : 1 = Zhs.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuk : ZN true Zdo ZbS 4 := Zs Zep Zxl (by decide +kernel)

def Zbf : Nat := 2871898602615802
def ZbT : List Nat := [0,1,2,3,4]
def Zul : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
lemma Zcv : Zw Zbf ZbT Zul = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zxm : Zc true ZbT Zbf (252645135,4,[0,1,4,3],false) := Zm (w := 0) Zcv Zep Zuk (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxn : Zc true ZbT Zbf (3435973836,4,[0,2,4,3],false) := Zm (w := 2) Zcv Zdg ZiR (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxo : Zc true ZbT Zbf (3342387,3,[0,2,4],false) := Zm (w := 0) Zcv Zaf Zaj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlO : List ZB := [(252645135,4,[0,1,4,3],false),(3435973836,4,[0,2,4,3],false),(3342387,3,[0,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zth : ∀ p ∈ ZlO, Zc true ZbT Zbf p := by
  intro p hp
  simp only [ZlO, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Zxm
  · exact Zxn
  · exact Zxo
set_option maxRecDepth 16384 in
def ZCs : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def Zji : ZI := (ZCs.map (ZK true ZlO),[],[[]],[1,3,4,5,6,7,8,9,12,13,17,19],[0,2,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAE : ZG true ZbT Zbf Zji := Zz (Zu Zth (by decide +kernel)) (by decide +kernel)
def ZAF : List Nat := [2,8,16,32,64,128,256,512,4096,8192,131072,524288]
def ZAG : List Nat := [1,4,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zxp := Zf Zji.cuts
def Zxq := Zf (Zji.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxr : ZF true ZbT Zbf Zul Zji 3 3 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) ZAF ZAG Zxp Zxq := Zv Zcv ZAE (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCt : List (List Nat) := [[2,0,1]]
set_option maxRecDepth 16384 in
def Zht : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxs : Zr true Zbf 5 Zht := Zj (nl := 0) (nx := []) (Zb ZCt 7 [0xe021e011]) Zxr (Zq true Zbf 4) rfl rfl (by decide +kernel)
def ZDN := Zf Zht
set_option maxRecDepth 16384 in
lemma ZDO : 1 = Zht.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zum : ZN true ZbT Zbf 6 := Zs Zcv Zxs (by decide +kernel)

def ZbU : Nat := 16920000482298030794
def Zdp : List Nat := [0,1,2,3,4]
def Zun : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
lemma Zjj : Zw ZbU Zdp Zun = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zxt : Zc true Zdp ZbU (4294901760,5,[2,3,1,0],true) := Zm (w := 16) Zjj ZbQ Zjb (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlP : List ZB := [(4294901760,5,[2,3,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zti : ∀ p ∈ ZlP, Zc true Zdp ZbU p := by
  intro p hp
  simp only [ZlP, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zxt
set_option maxRecDepth 16384 in
def ZCu : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zjk : ZI := (ZCu.map (ZK true ZlP),[],[[]],[1,3,6,7,9,11,13,14,15,16,17,18,19,22,23,25,27,29,30,31],[0,2,4,5,8,10,12,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAH : ZG true Zdp ZbU Zjk := Zz (Zu Zti (by decide +kernel)) (by decide +kernel)
def ZAI : List Nat := [2,8,64,128,512,2048,8192,16384,32768,65536,131072,262144,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def ZAJ : List Nat := [1,4,16,32,256,1024,4096,1048576,2097152,16777216,67108864,268435456]
def Zxu := Zf Zjk.cuts
def Zxv := Zf (Zjk.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxw : ZF true Zdp ZbU Zun Zjk 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) ZAI ZAJ Zxu Zxv := Zv Zjj ZAH (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCv : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhu : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxx : Zr true ZbU 5 Zhu := Zj (nl := 0) (nx := []) (Zb ZCv 2 [1504]) Zxw (Zq true ZbU 4) rfl rfl (by decide +kernel)
def ZDP := Zf Zhu
set_option maxRecDepth 16384 in
lemma ZDQ : 1 = Zhu.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZCw : ZN true Zdp ZbU 6 := Zs Zjj Zxx (by decide +kernel)

def Zcw : Nat := 16918593107414149834
def Zer : List Nat := [0,1,2,3]
def Zuo : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
lemma ZlQ : Zw Zcw Zer Zuo = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zup : List ZB := []
lemma Ztj : ∀ p ∈ Zup, Zc true Zer Zcw p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZCx : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zjl : ZI := (ZCx.map (ZK true Zup),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAK : ZG true Zer Zcw Zjl := Zz (Zu Ztj (by decide +kernel)) (by decide +kernel)
def ZAL : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def ZAM : List Nat := [1,4,16,32,256,1024,4096]
def Zxy := Zf Zjl.cuts
def Zxz := Zf (Zjl.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxA : ZF true Zer Zcw Zuo Zjl 0 0 127 9 7 128 72624976668147841 9223372036854775807 ZAL ZAM Zxy Zxz := Zv ZlQ ZAK (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCy : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhv : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxB : Zr true Zcw 3 Zhv := Zj (nl := 0) (nx := []) (Zb ZCy 0 []) ZxA (Zq true Zcw 2) rfl rfl (by decide +kernel)
def ZDR := Zf Zhv
set_option maxRecDepth 16384 in
lemma ZDS : 1 = Zhv.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZCz : ZN true Zer Zcw 4 := Zs ZlQ ZxB (by decide +kernel)

def stop_T : Nat := 33579411537608816
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,4,12),(4,0,16),(5,2,34)]
set_option maxHeartbeats 0 in
lemma stop_B : Zw stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma stop_s_0 : Zc true stop_R stop_T (12297829382473034410,8,[5,1,4,2,3],false) := Zm (w := 1) stop_B Zlo ZCL (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_1 : Zc true stop_R stop_T (6148914691236517205,7,[1,2,5,4,3],false) := Zm (w := 0) stop_B ZaE ZtL (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_2 : Zc true stop_R stop_T (1085102592571150095,6,[5,1,0,3,4],false) := Zm (w := 0) stop_B ZiK ZBL (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_3 : Zc true stop_R stop_T (71777214294589695,8,[5,4,2,1,0],false) := Zm (w := 0) stop_B ZiM ZBO (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_4 : Zc true stop_R stop_T (71777214277877760,5,[4,2,1,0],false) := Zm (w := 32) stop_B Zej ZtQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_5 : Zc true stop_R stop_T (4294967295,6,[2,1,4,0,3],false) := Zm (w := 0) stop_B Zdh ZtW (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_6 : Zc true stop_R stop_T (281470681808895,7,[1,5,3,2,0],false) := Zm (w := 0) stop_B ZiV ZCd (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_7 : Zc true stop_R stop_T (18446744069414584320,7,[1,2,0,4,3],false) := Zm (w := 32) stop_B ZaU Zui (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_8 : Zc true stop_R stop_T (1085102592318504960,5,[1,0,3,4],false) := Zm (w := 32) stop_B Zem Zub (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_9 : Zc true stop_R stop_T (14757395258967641292,6,[5,3,2,4,0],false) := Zm (w := 2) stop_B Zcv Zum (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_10 : Zc true stop_R stop_T (14699973487531969536,4,[5,2,0,4],false) := Zm (w := 10) stop_B Zdg ZiR (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_11 : Zc true stop_R stop_T (868082074056920076,4,[5,0,3,4],false) := Zm (w := 2) stop_B Zep Zuk (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_12 : Zc true stop_R stop_T (17361641481138401520,6,[3,0,1,4,5],true) := Zm (w := 4) stop_B Zjj ZCw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_13 : Zc true stop_R stop_T (5787213825698693120,3,[1,4,3],false) := Zm (w := 36) stop_B Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_14 : Zc true stop_R stop_T (289360691352306692,3,[5,4,3],false) := Zm (w := 2) stop_B Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_15 : Zc true stop_R stop_T (1145324612,3,[2,4,3],false) := Zm (w := 2) stop_B Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_16 : Zc true stop_R stop_T (3435973836,4,[2,4,3,0],false) := Zm (w := 2) stop_B Zdg ZiR (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_17 : Zc true stop_R stop_T (876173328588,3,[5,2,0],false) := Zm (w := 2) stop_B Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_18 : Zc true stop_R stop_T (224300372118528,3,[5,2,0],false) := Zm (w := 10) stop_B Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_19 : Zc true stop_R stop_T (14757395255531667456,4,[0,4,3,2],true) := Zm (w := 34) stop_B Zeo ZlL (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_20 : Zc true stop_R stop_T (361700864106168320,3,[1,4,3],false) := Zm (w := 32) stop_B Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_21 : Zc true stop_R stop_T (17361641477096079360,5,[1,4,0,3],false) := Zm (w := 36) stop_B ZbQ Zjb (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_22 : Zc true stop_R stop_T (4042322160,4,[3,0,1,4],true) := Zm (w := 4) stop_B ZlQ ZCz (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List ZB := [(12297829382473034410,8,[5,1,4,2,3],false),(6148914691236517205,7,[1,2,5,4,3],false),(1085102592571150095,6,[5,1,0,3,4],false),(71777214294589695,8,[5,4,2,1,0],false),(71777214277877760,5,[4,2,1,0],false),(4294967295,6,[2,1,4,0,3],false),(281470681808895,7,[1,5,3,2,0],false),(18446744069414584320,7,[1,2,0,4,3],false),(1085102592318504960,5,[1,0,3,4],false),(14757395258967641292,6,[5,3,2,4,0],false),(14699973487531969536,4,[5,2,0,4],false),(868082074056920076,4,[5,0,3,4],false),(17361641481138401520,6,[3,0,1,4,5],true),(5787213825698693120,3,[1,4,3],false),(289360691352306692,3,[5,4,3],false),(1145324612,3,[2,4,3],false),(3435973836,4,[2,4,3,0],false),(876173328588,3,[5,2,0],false),(224300372118528,3,[5,2,0],false),(14757395255531667456,4,[0,4,3,2],true),(361700864106168320,3,[1,4,3],false),(17361641477096079360,5,[1,4,0,3],false),(4042322160,4,[3,0,1,4],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_Z_ok : ∀ p ∈ stop_Z, Zc true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact stop_s_22
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,1,3)]),(1,[(0,0,1)]),(2,[(0,1,2)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(3,[(0,3,4),(0,2,3)]),(3,[(0,3,4)]),(0,[(3,1,2)]),(3,[(0,3,4),(1,1,3)]),(3,[(0,3,4),(1,1,2)]),(4,[(0,2,3)]),(5,[(0,1,3)]),(6,[(0,0,4)]),(7,[(0,0,2)]),(8,[(0,0,1)]),(0,[(0,0,1),(0,1,3),(2,0,6)]),(3,[(2,3,4),(0,2,3),(2,0,6)]),(1,[(0,0,1),(2,2,5)]),(9,[(2,0,2)]),(9,[]),(7,[(2,0,3),(0,0,2)]),(7,[(0,0,2),(1,1,3)]),(10,[]),(11,[]),(12,[(0,1,2)]),(3,[(3,2,3),(0,3,4)]),(13,[]),(14,[]),(15,[]),(1,[(1,0,3)]),(16,[]),(7,[(0,0,2),(1,0,3)]),(17,[]),(0,[(0,0,1),(2,1,2),(1,4,6)]),(0,[(3,1,4)]),(3,[(0,3,4),(3,1,3)]),(0,[(2,1,2)]),(18,[]),(1,[(2,0,3)]),(19,[]),(1,[(2,0,3),(1,4,5)]),(3,[(0,3,4),(2,0,1),(0,3,6)]),(3,[(1,1,2),(2,3,4)]),(6,[(0,0,4),(2,3,5)]),(0,[(1,2,3)]),(1,[(1,1,3)]),(0,[(3,2,3)]),(1,[(2,1,3)]),(3,[(3,1,2),(0,3,4)]),(20,[]),(0,[(1,0,2)]),(1,[(1,2,3)]),(3,[(1,0,1),(0,3,4)]),(7,[(0,0,2),(2,3,4)]),(3,[(0,3,4),(2,0,1)]),(0,[(2,0,2)]),(1,[(2,2,3)]),(3,[]),(2,[]),(3,[(0,2,3)]),(0,[(0,1,3),(1,2,5)]),(6,[(0,0,3)]),(3,[(0,0,1),(0,2,3),(1,1,6)]),(3,[(1,1,2),(0,3,5)]),(8,[]),(0,[(2,0,2),(0,1,3),(2,5,6)]),(6,[(0,0,3),(2,1,5)]),(5,[]),(7,[]),(0,[(0,1,3),(2,0,5)]),(3,[(0,2,3),(2,0,5)]),(0,[(1,2,3),(0,1,3),(2,0,6)]),(12,[(3,2,4)]),(7,[(2,0,3),(1,4,5)]),(7,[(2,0,3)]),(0,[(0,1,3),(1,2,3)]),(12,[]),(7,[(1,1,3)]),(3,[(0,2,3),(1,1,2)]),(2,[(3,3,4)]),(3,[(2,0,1),(0,2,3),(1,5,6)]),(0,[(2,0,2),(0,1,3),(1,5,6)]),(6,[(0,0,3),(1,1,5)]),(3,[(0,2,3),(2,0,1)]),(0,[(2,0,2),(0,1,3)]),(3,[(2,0,1),(3,2,3)]),(0,[(1,1,3)]),(3,[(1,2,3)]),(0,[(0,0,1),(0,0,3),(1,5,6)]),(21,[]),(3,[(3,2,3)]),(6,[(2,0,3)]),(22,[]),(0,[(2,0,2),(2,1,3)]),(3,[(2,2,3)]),(6,[]),(3,[(1,1,3)]),(3,[(3,1,2),(0,3,5),(2,0,6)]),(3,[(1,1,2),(2,3,5)]),(3,[(3,1,2),(0,3,5)]),(3,[(3,1,3)]),(0,[(2,1,2),(1,4,5)]),(6,[(1,0,2)]),(6,[(2,0,1)]),(3,[(2,0,1),(0,3,5)]),(3,[(0,0,3)]),(3,[(0,0,2)]),(3,[(2,0,2)]),(0,[(0,0,1)]),(6,[(0,0,1)]),(0,[(0,0,1),(1,2,3)]),(0,[(3,2,3),(0,0,1)]),(0,[(0,0,1),(2,0,1),(1,3,6)]),(0,[(0,0,1),(2,0,1),(2,3,6)]),(0,[(2,0,1),(2,3,5),(1,2,6)]),(3,[(2,0,3)]),(0,[(2,0,1)]),(3,[(1,1,2)]),(12,[(3,1,2)]),(0,[(1,2,3),(0,1,5)]),(0,[(1,2,3),(0,1,5),(2,0,6)]),(0,[(3,2,3),(1,2,3)]),(3,[(3,1,2),(1,1,2)]),(0,[(1,2,3),(3,4,5)]),(6,[(3,2,3)]),(3,[(1,1,2),(0,4,5),(2,3,6)]),(6,[(0,3,4),(2,0,5)]),(21,[(2,0,2)]),(3,[(1,1,2),(0,4,5)]),(6,[(0,3,4)]),(0,[(1,2,3),(3,4,5),(0,1,5),(2,0,7)]),(0,[(1,2,3),(3,4,5),(0,1,5)]),(3,[(3,1,2)]),(0,[(0,0,3)]),(6,[(0,1,3)]),(0,[(2,0,3)]),(6,[(2,1,3)]),(3,[(1,0,1)]),(7,[(0,0,3)]),(3,[(2,0,1)]),(0,[(2,0,2),(1,4,5)]),(8,[(3,2,3)]),(7,[(2,3,4)]),(6,[(1,1,2)]),(3,[(2,0,1),(1,2,5)]),(0,[(2,0,2),(1,3,5),(1,4,5)]),(6,[(1,1,3),(1,1,2)]),(0,[(2,0,2),(1,3,5)]),(6,[(1,1,3)]),(0,[(2,0,2),(2,3,5)])]
set_option maxRecDepth 16384 in
def stop_t : ZI := (stop_C.map (ZK true stop_Z),[],[[]],[4,5,6,14,16,17,18,20,21,22,34,35,38,42,43,46,48,49,50,52,53,54],[0,1,2,3,7,8,9,10,11,12,13,15,19,23,24,25,26,27,28,29,30,31,32,33,36,37,39,40,41,44,45,47,51,55,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_tp : ZG true stop_R stop_T stop_t := Zz (Zu stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,64,16384,65536,131072,262144,1048576,2097152,4194304,17179869184,34359738368,274877906944,4398046511104,8796093022208,70368744177664,281474976710656,562949953421312,1125899906842624,4503599627370496,9007199254740992,18014398509481984]
def stop_QM : List Nat := [1,2,4,8,128,256,512,1024,2048,4096,8192,32768,524288,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,68719476736,137438953472,549755813888,1099511627776,2199023255552,17592186044416,35184372088832,140737488355328,2251799813685248,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := Zf stop_t.cuts
def stop_K16 := Zf (stop_t.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_cfg : ZF true stop_R stop_T stop_E stop_t 152 152 4398046511103 22 42 4398046511104 (ofL [4398046511105,16777216,281474976710720,1073741824,18014398509486080,68719476736,262144,4398046511105,16777216,281474976710720,1073741824,18014398509486080,68719476736,262144,4398046511105]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,16777215]) stop_PM stop_QM stop_C16 stop_K16 := Zv stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[34,91,66,21,30,29,28,39,97,14,78,69,60,94,46,57],[48,16,70,119,63,141,40,47,2,134,142,38,25,93,125,24],[5,110,15,137,135,0,107,102,41,1,88,6,118,98,52,145],[109,11,37,105,61,144,31,103,10,111,58,92,117,76,108,49],[53,152,13,71,8,139,59,89,26,130,96,153,54,121,154,75],[56,104,12,42,120,156,157,4,155,45,123,7,3,65,62,22],[158,159,161,160,163,162,72,166,165,164,169,68,168,167,87,80],[151,149,35,171,170,50,150,64,172,77,79,112,146,126,131,19],[74,84,124,183,184,113,95,178,174,173,175,177,176,85,86,27],[51,179,180,181,182,129,55,20,147,122,190,192,195,197,191,189],[185,187,188,186,193,194,196,198,101,100,81,17,127,128,116,211],[204,213,214,33,200,201,203,205,212,140,215,208,209,210,206,199],[207,143,202,132,23,43,18,133,73,9,36,148,67,99,82,83],[218,221,219,44,32,106,115,223,216,90,217,220,222,114,138,136]]
set_option maxRecDepth 16384 in
def stop_d_4 : List (List Nat) := [[w104,w113,w1,w2,w0],[w6,w125,w4,w62,w0],[w97,w113,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_4 : Zr true stop_T 4 stop_d_4 := Zj (nl := 0) (nx := []) (Zb stop_P 0 []) stop_cfg (Zq true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := Zf stop_d_4
set_option maxRecDepth 16384 in
lemma stop_n_4 : 3 = stop_d_4.length := rfl
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := [[w38,w6,w4,w2,w18,w3],[w38,w97,w6,w4,w2,w0],[w97,w6,w1,w2,w0,w7],[w113,w10,w1,w2,w0,w3],[w6,w1,w4,w73,w62,w0],[w5,w16,w1,w73,w62,w0],[w38,w6,w4,w2,w0,w176],[w41,w6,w125,w4,w2,w0],[w98,w104,w5,w10,w1,w0],[w98,w21,w10,w1,w0,w3],[w104,w21,w1,w2,w0,w7],[w104,w6,w1,w2,w0,w7],[w97,w5,w1,w4,w53,w0],[w113,w16,w1,w2,w0,w3],[w6,w126,w1,w4,w2,w0],[w5,w125,w1,w4,w62,w0],[w5,w125,w177,w4,w2,w0],[w5,w126,w1,w4,w62,w0],[w5,w1,w211,w73,w62,w0],[w5,w1,w4,w53,w0,w176],[0xfff0f3f00000000,w5,w1,w4,w53,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_5 : Zr true stop_T 5 stop_d_5 := Zj (nl := 3) (nx := stop_x_4) (Zb stop_P 12 [0xf88f01f01f60f31f,0xf31f60f60fa5f691,1]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := Zf stop_d_5
set_option maxRecDepth 16384 in
lemma stop_n_5 : 21 = stop_d_5.length := rfl
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := [[w57,w6,w1,w2,w7,w3],[w38,w72,w6,w4,w2,w0,w3],[w38,w127,w6,w4,w2,w0,w3],[w38,w6,w16,w4,w2,w0,w3],[w38,w6,w15,w4,w2,w0,w3],[w38,w6,w25,w4,w2,w0,w3],[w38,w5,w1,w4,w2,w18,w3],[w57,w6,w15,w1,w2,w0,w3],[w41,w72,w6,w1,w4,w2,w0],[w41,w6,w16,w1,w4,w2,w0],[w6,w16,w1,w2,w0,w7,w3],[w6,w15,w1,w2,w0,w7,w3],[w128,w38,w6,w4,w2,w0,w3],[w128,w5,w1,w4,w53,w0,w3],[w178,w38,w6,w4,w2,w0,w3],[w178,w5,w1,w4,w53,w0,w3],[w179,w38,w6,w4,w2,w0,w3],[w179,w5,w1,w4,w53,w0,w3],[w38,w97,w5,w1,w4,w2,w0],[w38,w6,w4,w53,w0,w3],[w57,w5,w1,w33,w2,w0],[w41,w6,w1,w180,w4,w2,w0],[w41,w6,w1,w4,w73,w2,w0],[w41,w6,w1,w4,w62,w0],[w41,w5,w16,w1,w4,w62,w0],[w41,w5,w16,w1,w73,w2,w0],[w41,w5,w1,w4,w2,w105],[w98,w6,w1,w4,w0,w3],[w98,w6,w1,w0,w7,w3],[w98,w5,w16,w1,w0,w3],[w98,w5,w10,w1,w0,w3],[w72,w5,w1,w4,w53,w0,w3],[w127,w5,w1,w4,w53,w0,w3],[w97,w6,w1,w4,w2,w0],[w97,w5,w1,w2,w0,w7],[w6,w10,w1,w4,w2,w0,w3],[w6,w10,w1,w2,w0,w7,w3],[w6,w1,w4,w2,w0,w18,w3],[w6,w1,w4,w53,w0,w3],[w6,w1,w4,w62,w0,w3],[w5,w16,w1,w4,w53,w0,w3],[w5,w145,w1,w180,w4,w2,w0],[w5,w145,w1,w4,w62,w0],[w5,w15,w1,w4,w53,w0,w3],[w5,w1,w177,w4,w73,w2,w0],[w5,w1,w25,w4,w53,w0,w3],[w5,w1,w4,w73,w62,w0],[w36,w5,w1,w4,w2,w0,w18],[w38,w5,w1,w4,w2,w0,w176],[w57,w5,w1,0xccccfcfc00000000,w2,w0],[0xf3f30000f0f0,w5,w1,w2,w0,w3],[w41,w5,w125,w1,w4,w2,w0],[w41,w5,w126,w1,w4,w2,w0],[w41,w5,w1,w211,w4,w62,w0],[0xff003000ff0030,w5,w1,w4,w0,w3],[0xf000f0c0f000f0c,w5,w1,w4,w53,w0,w3],[w104,w5,w10,w1,w4,w2,w0],[w104,w5,w10,w1,w2,w0,w7],[w104,w5,w1,w2,w0,w7],[0x3333f3f30000f0f0,w5,w1,w2,w0,w3],[0x44444c4c44444c4c,w1,w2,w0,w7,w3],[w113,w1,w4,w2,w0,w3],[w113,w1,w2,w0,w7,w3],[w21,w10,w1,w4,w2,w0,w3],[w21,w10,w1,w2,w0,w7,w3],[w28,w1,w4,w2,w0,w18,w3],[w5,w126,w1,w4,w2,w0],[w5,0xccccc0c0fffff0f0,w1,w2,w0,w3],[w5,w1,0xf000f0c0f000f0c0,w4,w53,w0,w3],[w5,w1,w4,0xfcfc0000fcfcfcfc,w2,w0],[w5,w1,w4,0xff00ffcc00000000,w53,w0,w3],[w5,w1,w2,w0,0xffffc0c0fffff0f0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_6 : Zr true stop_T 6 stop_d_6 := Zj (nl := 21) (nx := stop_x_5) (Zb stop_P 347 [0x91c1c0e61e5660e5,0xc71f71f01f42f60f,0x70fc2f60fc3fc3fd,0x7bb0c4c31f98fd2f,0xf07d6f81f73f1c0,0x83f41fe6f52f42f6,0xb8fe2f71fa8fdc07,0xe81f2e081f81f01f,0x62fa1f1e0663e00,0xe4b5fb5f044a1f44,0x4b1f4b1f4f2f3e73,0x666e7600e61e05e,0x1e4c7662e71e6760,0xe7f6ff6f77d0fd0f,0x7d0fd0f77c8f72f3,0xf0e6b70e17782f17,0xc5f1e44f07f07f70,0xb03f03fc1f31f01f,0x1f1e54fd8f31f6b6,0xd1f3b6466ac6c1fc,0xfdd60fe8fec792f6,0x73f73f70f71f6dc1,0x5f5e71e45e0f8f4c,0xe2f41f0e770f70fb,0xa1f213f7e72b2e40,0xe2b23f2bb1f0ed5f,0x1f51f09f2b2b93f0,0x3f219f46b6badad5,0xe02b2b52f29f83f0,0x62f23f13f21e0661,0x7e093f433f39ff2f,0xa2f61e5f4681f73f,0x3f03f2b2b82fe5f,0x3f1e1e5f92f2b2b,0x17f17f3b3b663e01,0xa5f27f27f551e91f,0x1f6d2f1e6acaca5f,0x3e63b3be1f0e61ee,0x6e1f0e6d1fe1fe1f,0xf46691f91f66e1f6,0xb72fa2f6d1f91f91,0x1e64f49fc2f4665d,0x1f0e00e2b1e02b2b,0xb2b37f37f7e0d3f4,0xe2b22774e02]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := Zf stop_d_6
set_option maxRecDepth 16384 in
lemma stop_n_6 : 72 = stop_d_6.length := rfl
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := [[w57,w5,w1,w2,w7,w3],[w38,w72,w5,w1,w4,w2,w0,w3],[w38,w127,w5,w1,w4,w2,w0,w3],[w38,w6,w1,w4,w2,w0,w3],[w38,w6,w4,w2,w0,w3],[w38,w5,w16,w1,w4,w2,w0,w3],[w38,w5,w15,w1,w4,w2,w0,w3],[w38,w5,w1,w25,w4,w2,w0,w3],[w57,w72,w5,w1,w2,w0,w3],[w57,w181,w5,w1,w2,w0,w3],[w57,w6,w1,w4,w2,w0,w3],[w57,w6,w1,w2,w0,w3],[w57,w5,w15,w1,w2,w0,w3],[w57,w5,w1,w26,w2,w0,w3],[w41,w72,w5,w1,w4,w2,w0],[w41,w123,w5,w1,w4,w2,w0],[w41,w6,w1,w4,w2,w0],[w41,w6,w1,w4,w2,w0,w3],[w41,w5,w16,w1,w4,w2,w0],[w41,w5,w1,w4,w26,w2,w0],[w72,w6,w1,w4,w2,w0,w3],[w127,w6,w1,w4,w2,w0,w3],[w123,w5,w1,w2,w0,w7,w3],[w181,w5,w1,w2,w0,w7,w3],[w6,w16,w1,w4,w2,w0,w3],[w6,w15,w1,w4,w2,w0,w3],[w6,w1,w25,w4,w2,w0,w3],[w6,w1,w4,w2,w0,w7,w3],[w6,w1,w4,w2,w0,w14],[w6,w1,w2,w0,w7,w3],[w6,w4,w2,w0,w9,w3],[w5,w16,w1,w2,w0,w7,w3],[w5,w15,w1,w2,w0,w7,w3],[w128,w38,w5,w1,w4,w2,w0,w3],[w178,w38,w5,w1,w4,w2,w0,w3],[w179,w38,w5,w1,w4,w2,w0,w3],[w38,w5,w1,w4,w53,w0,w3],[w57,w5,w212,w1,w2,w0,w3],[w57,w5,w1,0xccccfcfcccccfcfc,w2,w0,w3],[0xfcfc0000fcfc,w5,w1,w4,w2,w0,w3],[w41,w5,w145,w1,w4,w2,w0],[w41,w5,w1,w177,w4,w2,w0],[w41,w5,w1,w180,w4,w2,w0],[w41,w5,w1,w4,w73,w2,w0],[w41,w5,w1,w4,w62,w0],[w98,w5,w1,w4,w0,w3],[w98,w5,w1,w0,w7,w3],[0x3333303033333030,w5,w1,w2,w0,w7,w3],[w97,w5,w1,w4,w2,w0],[w20,w1,w2,w0,w7,w3],[w5,0xc0c0c0c0f0f0f0f0,w1,w2,w0,w3],[w5,w145,w1,w4,w2,w0,w3],[w5,w212,w1,w4,w2,w0,w3],[w5,w10,w1,w4,w2,w0,w3],[w5,w10,w1,w2,w0,w7,w3],[w5,w1,w4,w33,w2,w0],[w5,w1,w4,w2,w0,0xffff0c0cffff0c0c,w3],[w5,w1,w4,w2,w0,w105,w3],[w5,w1,w4,w2,w0,0xffff3333ffff0000,w3],[w5,w1,w4,w2,w0,w18,w3],[w5,w1,w4,w2,w0,w37,w3],[w5,w1,w4,w53,w0,w3],[w5,w1,w4,w62,w0,w3],[w5,w1,0xf3f3f3f3f0f0f0f0,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_7 : Zr true stop_T 7 stop_d_7 := Zj (nl := 72) (nx := stop_x_6) (Zb stop_P 1522 [0x6ef1f60f62e1be1b,0xc2c04fe11e74f6e1,0xf5533f84f009b9b2,0xf465d94f06b6b601,0xd0fd0f1c991ebb31,0x71f0e41e7df5f1e0,0x1f1ebb0c0c70f71f,0x2fa1f0e35e001f3d,0xf0c2f3ebb4e042f4,0xf0e30e7d83f0e0e2,0xd02febb042f42f13,0xf42f42fb1f3e91e7,0xe069b9b3e97e7d31,0xf952fd1f02f06f0,0xbc16f00e20f93f2,0xf26f0665dcdca1f0,0x2e52e13e7b1f6430,0x2c551e20e2c00770,0xb2e502e247f0e52c,0x22e028e040f555b5,0x1e6b6604c4c8e502,0x9960f96007709ae5,0xf90ea3f6e592e6b,0xbe40f0e5b1e6b96,0xf3e06b6b62f1e93e,0x4f0e512e23e90ea3,0x7706b6ba4f62f0ea,0xe76b6b0e1c0eed00,0x40f550e02e5eded0,0x3e2d3f28e05b1e5,0xe0220eb4f116e2b,0x1b4f82f1e2c0e33f,0xb0e04e42c2c71101,0xf3e0220e0fd440e4,0xf6e40022e090e0c4,0xff4f51f51fe4f4d4,0xdefd0e4b0e7c0e51,0x51f1e94e082f072f,0xf5d0fd0f6e47e91e,0xf70f70f36f770f70,0x49ae471f71f02f02,0xc70f70f7c7c4991e,0x7f42e7c70f70f7c7,0x5f205f20b2459f25,0xf72f0e35f0e225f1,0x9b0e25f0e033f235,0xb449b9b770e201e,0xfd440e00e469f1e4,0xe00e1000e104b1e4,0xf1c91e45f0e32e66,0x1f0e33e65c2e69d0,0x82f0e61cd0f4c4c0,0xe55f66b0077666e4,0x643e6b65531f5e41,0x18e0cbcb00e3b004,0xe022770e011002e,0xb0e19e0cbcb00e3b,0x3e2b002b2b79f2b2,0xdb2e12f1100551e1,0x1e02f0e3c1f1e12f,0x7c0e6b9c1f46fc1f,0x1fc1f3356f6b6b7c,0xf02f02f6b6bd1f3c,0xfd0fae472f1e6ba2,0xe04dc004c4c01cd0,0x4a1f371f71f6b6b0,0x4c4c1c1c62f92f1e,0x772e5b1fce54dc,0xe689f643e6b1e656,0x9066a2f67f1e6bb7,0x1c990e6d006666f9,0xc65f63e6d4e660f9,0xe50f0e3d1e6991c1,0xe7c1e94e0666b00f,0x11f1e7c3e91e11f1,0x7feecb0e3b7c995e,0x6676f1e93e01e67,0xd75f1e6d3e06692f,0xbd1e63e960f991e6,0xe1c3e91edd1e43de,0x999edd99f87f87f2,0xfa2f1ee3f1e33e93,0x1e9b1e43f1eae3,0x5f86f22f3ff3f0e2,0xe285fa0e43fc5fc,0x4f92f1e04f6b6b9b,0xe2b0eed007701e10,0xed22770e2b0ef3f5,0x5079bbb0c511ed,0xf072c2ce2fe6fd2f,0xd6f23f0097f20f52,0x9ff2fdc078d8dc2f,0x73f73f81f13f00a,0xdd0e0d2f023f0e,0x3f081f041f41ff2f,0xe5222c5773e5be08,0xe2c1e20e2c007705,0xb1e540f550e04e51,0xbdb603e2a7f2ae05,0xb0b4e01ea993e0d,0x4e43e00ea4e02200,0x5e48d0e4a6f7496f,0x3e44e8d007704112,0x1e4fd440e01e4b6f,0x96f0b8e01121e04b,0x2b24e53fe4f16e2b,0xb7b007700e2b222b,0x14f5e2bb6f22b2b7,0x4e63fd4f10e0bc6f,0xfb3f0e411b7f105f,0x6e0b1eb3f1e14fb3,0x3f2e0bc6f0b0ba6f,0x15fdefbf4f40ead3,0x4d2b77c7f6e72b2b,0xe8b1ea2e4c1e3c7e,0x1de3c65f60e10e70,0xf24f5e11e71ea85f,0xd5e71e3c24f6e124,0xe16e3c75f61e10e6,0xe124f6e195f11e76,0xcb00e3b001e624f3,0x12e011002e18e0cb,0x40b0b04fe200552e,0xeb2f0e1cee80f56f,0x2e1b1c1c93f403f1,0x2ecb1eb2f0e1b86f,0xf1ee0f2e17ecbd7f,0xf3e16ee0f5e11e34,0xe32e53e134f3e140,0xbe205b9f004c4c02,0x5e22e0be36e1bc9f,0x4c05d0fd0f55e40b,0x40e8d2e41e8d004c,0x8d7e7fe7f48d8d1e,0x20e2c007702be58d,0xe22c2c772c1e52e,0x66f2e21fbbf7f62c,0x9b0e22f0e04ea21f,0xea0b0b08f2e11e,0x19b22f22f0e19b9b,0xf2e21fcbd9f69b0e,0xe9b1e22f1ea21f76,0xb9b28f118f2e1001,0x19b95f171e100ea9,0x4c4c6e63e3119b1,0x1d3f9eade306e9f0,0xea77be51e00b0b6e,0x1c1c0112c2c4e1c0,0x6db0e01e12c0e17,0xdd3e09b9b02e28e,0x1e2c4f42e038f1e,0xf02051069e06db0e,0x1e20f0e0b8e00b20,0xbf9f1e32f46f0b0b,0xb9b52f9b002e32fb,0xb9b2e1b9b9b0e769,0xb0e27070ec3f2e29,0x6dcdc0b0b48f2e29,0xc5eded5edcdbdcdc,0xe7dcdc0dc0b6dcd,0xeed0e0beded0e70f,0xf02fecdf5f81f001,0xf41f16f6e084f006,0x61f58f4c4c0af041,0xe094f41f41f26f3e,0xe61f0041f41f1af1,0x2b68f02fefb36f42,0x68fadad1e0b6e72b,0xb2ead3e4d2b4c4c,0x2e63e30b5ead4e4d,0x19e35e1062af0077,0xb5e12e02e678f5e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := Zf stop_d_7
set_option maxRecDepth 16384 in
lemma stop_n_7 : 64 = stop_d_7.length := rfl
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := [[w38,w5,w1,w4,w2,w0,w3],[w57,w5,w1,w4,w2,w0,w3],[w57,w5,w1,w2,w0,w3],[w41,w5,w1,w4,w2,w0],[w41,w5,w1,w4,w2,w0,w3],[w72,w5,w1,w4,w2,w0,w3],[w127,w5,w1,w4,w2,w0,w3],[w123,w5,w1,w4,w2,w0,w3],[w181,w5,w1,w4,w2,w0,w3],[w6,w1,w4,w2,w0,w3],[w5,w16,w1,w4,w2,w0,w3],[w5,w15,w1,w4,w2,w0,w3],[w5,w1,w25,w4,w2,w0,w3],[w5,w1,w4,w26,w2,w0,w3],[w5,w1,w4,w2,w0,w9,w3],[w5,w1,w4,w2,w0,w7,w3],[w5,w1,w4,w2,w0,w14],[w5,w1,w2,w0,w7,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_8 : Zr true stop_T 8 stop_d_8 := Zj (nl := 64) (nx := stop_x_7) (Zb stop_P 777 [0x56f10286f0e95e0c,0xc67fcc76f0ecc201,0x1e20f0b66f0e33ec,0xe0ca1fd1f0c0c0b0,0xecc0e001f0b1f03f,0xf20f52f90e30e81,0x20f62f3e80ecc002,0xe5b3e87ecc31f20f,0xe1b57f0e1b30e1b5,0xba2f55e20ea2eeb3,0x82f1d2f0e1b06fe5,0xeb4e21e81eeb1b1b,0x5e20e860f81e1b2e,0x2f5f21e5b3e85eeb,0x1e23b60f81eeb46f,0x1e81eebde5b92f5b,0xb3e85eeb72f22e2f,0xf0b06f0b96f0b1e4,0xabb6fababa6f0b16,0xfde4b13f4b0e7b0e,0x81eab23fc2f83f93,0xe0b5e4b7e81eab1e,0xe10e0bb7f0e0b30,0xb3eab77fab1e0b22,0x206fe4bf2f4991e7,0x7b0e0b1e81eab211,0xb0e0b3e81eab0b1e,0x2e7b1e89eab0b1e7,0x2e00f3ea0e1b5e5c,0x3f65e190ea08f0ea,0xe00f232ea02fe5cd,0xf00f5e1501f52c1,0x15e00f4e182f1ea0,0xb220e0b5e8cc2f2e,0x220e0b4e5d2e20b0,0x2fe8ce4f61e20b0b,0x431f43af1e5d1e20,0xe5d6e25ea0b0e20e,0x3ecec36e0d0b2e27,0x18f0e32ef0f1e22e,0xe3de0d3e35e290e3,0xf4e2d4f3e29e323,0xec36e1d23f2e25ef,0x78f21e3f7f14e3ec,0xb90e328f0e35e10f,0x200fe3de1d3e30e0,0x172f5f4f100e10f2,0xe7b5e10f0b0e7b0e,0x15f00feec0eac0b2,0xf95f391e90f3d3f3,0xf37c7c05f9a1fd1,0x92fa2f85f65f91e9,0x5e90fe4f7c7cc4f9,0xedb13ff2f975f7c9,0xe1b0ea02fedb15f6,0xe1b47f0e1b2e9d3,0x1b3397f2e27b2e29,0x3e25b1f59b1e9d2e,0x9d6e284f1b1b1e9d,0xc05f6e6c93f2e25e,0xebc221e12e202fe6,0xe390e0bd7f0e0b5,0xe352f4ed1ebc4112,0xf294f121ebc2e0b0,0x7ebc7b7b0e0b11e2,0xafe9cc4f60b2e7b,0x1e30f2e1b1e10e1b,0x5e20e0b4462f54af,0x11b1b110e1b2e30f,0x30b2e25e30f6e29e,0x302fefcec33efc3e,0x3ead2f7eace33ea3,0x2e136f0e3934ec0f,0x15ec0f337b2e158f,0x2e395f3bdbd83f2e,0xc3bdbd1e80e2d2e5,0xd5e31e4db3db2e3e,0x3e81e2d7e31e82d2,0xde2d4dcdc512e325,0x63320e30b43e8388,0x9e3bec104fe3b65f,0xe81e8bd4f2ea84f2,0x4e8b2e132eac7f11,0x1be8bae160f821e8,0x5e13e81b1b2e126f,0xf211202fe3d75f3d,0x1ea0f1e7b1e81ea0,0xb7b885ea0f1e23e8,0xb5e3ba7fae3b85f3,0x4f48f1138f1e81e8,0xe8bc6f6e8bf4f119,0x1e13e860f881]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := Zf stop_d_8
set_option maxRecDepth 16384 in
lemma stop_n_8 : 18 = stop_d_8.length := rfl
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w5,w1,w4,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_9 : Zr true stop_T 9 stop_d_9 := Zj (nl := 18) (nx := stop_x_8) (Zb stop_P 38 [0x2fa2f02feac72fac,0xc2f81eb0f62fb1fd,0xf82f7b7b92f860f,0x31f01ff2f23f81eb,0x5eb0f52f7b7be2f8,0xd1fa1f813f7b8]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := Zf stop_d_9
set_option maxRecDepth 16384 in
lemma stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_L : ZN true stop_R stop_T 10 := Zs stop_B stop_l_9 (by decide +kernel)

def Zg : Nat := 33579411537608816
set_option maxHeartbeats 0 in
lemma ZkR : Zg < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZkS : ZaJ Zg stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZxC : Zc true stop_R stop_T (6148914691236517205,7,[1,2,5,4,3],false) := Zm (w := 0) stop_B ZaE ZtL (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxD : Zc true stop_R stop_T (2814792716779520,3,[1,4],false) := Zm (w := 33) stop_B ZdJ ZjS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxE : Zc true stop_R stop_T (17361641477096079360,5,[1,4,0,3],false) := Zm (w := 36) stop_B ZbQ Zjb (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxF : Zc true stop_R stop_T (730144440490,5,[1,5,2],false) := Zm (w := 1) stop_B ZjX ZsE (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxG : Zc true stop_R stop_T (289360691352306692,3,[5,4,3],false) := Zm (w := 2) stop_B Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxH : Zc true stop_R stop_T (47851476196393130,7,[5,4,2,1],false) := Zm (w := 1) stop_B Zcm ZsH (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxI : Zc true stop_R stop_T (5787213825698693120,3,[1,4,3],false) := Zm (w := 36) stop_B Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxJ : Zc true stop_R stop_T (224300372118528,3,[5,2,0],false) := Zm (w := 10) stop_B Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxK : Zc true stop_R stop_T (365072220245,3,[1,2,5],false) := Zm (w := 0) stop_B Zda ZiF (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxL : Zc true stop_R stop_T (1145324612,3,[2,4,3],false) := Zm (w := 2) stop_B Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztk : Zc true stop_R stop_T (4294967295,6,[2,1,4,0,3],false) := Zm (w := 0) stop_B Zdh ZtW (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztl : Zc true stop_R stop_T (18446744069414584320,7,[1,2,0,4,3],false) := Zm (w := 32) stop_B ZaU Zui (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztm : Zc true stop_R stop_T (14757395255531667456,4,[0,4,3,2],true) := Zm (w := 34) stop_B Zeo ZlL (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztn : Zc true stop_R stop_T (361700864106168320,3,[1,4,3],false) := Zm (w := 32) stop_B Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zto : Zc true stop_R stop_T (14757395258967641292,6,[5,3,2,4,0],false) := Zm (w := 2) stop_B Zcv Zum (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztp : Zc true stop_R stop_T (61680,3,[0,3,1],true) := Zm (w := 4) stop_B Zda ZiF (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztq : Zc true stop_R stop_T (876173328588,3,[5,2,0],false) := Zm (w := 2) stop_B Zaf Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztr : Zc true stop_R stop_T (1030792151280,3,[0,5,1],true) := Zm (w := 4) stop_B Zda ZiF (by decide +kernel)
set_option maxRecDepth 16384 in
def ZlR : List ZB := [(6148914691236517205,7,[1,2,5,4,3],false),(2814792716779520,3,[1,4],false),(17361641477096079360,5,[1,4,0,3],false),(730144440490,5,[1,5,2],false),(289360691352306692,3,[5,4,3],false),(47851476196393130,7,[5,4,2,1],false),(5787213825698693120,3,[1,4,3],false),(224300372118528,3,[5,2,0],false),(365072220245,3,[1,2,5],false),(1145324612,3,[2,4,3],false),(4294967295,6,[2,1,4,0,3],false),(18446744069414584320,7,[1,2,0,4,3],false),(14757395255531667456,4,[0,4,3,2],true),(361700864106168320,3,[1,4,3],false),(14757395258967641292,6,[5,3,2,4,0],false),(61680,3,[0,3,1],true),(876173328588,3,[5,2,0],false),(1030792151280,3,[0,5,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zts : ∀ p ∈ ZlR, Zc true stop_R stop_T p := by
  intro p hp
  simp only [ZlR, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZxC
  · exact ZxD
  · exact ZxE
  · exact ZxF
  · exact ZxG
  · exact ZxH
  · exact ZxI
  · exact ZxJ
  · exact ZxK
  · exact ZxL
  · exact Ztk
  · exact Ztl
  · exact Ztm
  · exact Ztn
  · exact Zto
  · exact Ztp
  · exact Ztq
  · exact Ztr
set_option maxRecDepth 16384 in
def ZCA : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,1)]),(2,[]),(3,[]),(4,[]),(3,[(1,0,2)]),(5,[]),(6,[]),(7,[]),(8,[]),(0,[(1,0,3)]),(9,[]),(5,[(0,0,3)]),(0,[(1,1,3)]),(0,[(1,1,2)]),(5,[(2,0,3)]),(0,[(1,2,3)]),(3,[(3,0,1)]),(10,[]),(11,[]),(5,[(1,2,3)]),(5,[(1,2,3),(0,0,4)]),(12,[]),(13,[]),(14,[]),(11,[(0,0,2)]),(3,[(3,0,2)]),(3,[(0,0,2),(1,1,3)]),(3,[(0,0,2)]),(3,[(0,0,2),(2,1,3)]),(3,[(2,0,2)]),(3,[(0,0,1)]),(15,[]),(3,[(1,1,2)]),(11,[(0,0,3)]),(3,[(1,0,2),(0,1,3)]),(16,[]),(5,[(3,2,3)]),(3,[(0,1,2)]),(3,[(1,1,2),(0,0,3)]),(17,[]),(2,[(0,1,3)])]
set_option maxRecDepth 16384 in
def ZdN : List ZQ := ZCA.map (ZK true ZlR)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zdx : ∀ x ∈ ZdN, ZbV true stop_R stop_T x := Zu Zts (by decide +kernel)
set_option maxRecDepth 16384 in
def ZqL : List Nat := []
set_option maxRecDepth 16384 in
def ZqM : List Nat := [5046434,3162146,3162128,6357154,14637316,13572356,13568260,3162566,1980450,3990276,10369058,5126178,9635874,10367184,5048354,6359074,5054596,3162118,3428432,5125648,10414890,9720270,10415331,10415786,15378979,5124550,1859728,10381574,7365091,6316515,3991044,5054626,3991056,7922436,10367202,10381572,14641038,14637380,5047856,6121358,5056142,6113038,6989360,6991408,3162274,1851408,6113540,9453584,9719888,3162246,5054598,3428806,6989328,14633220,13568034,3164194,9594914,14632994,10367174,6112464,12498978,10659874,3203526,6112784,12497350,6111686,3204624,9593286,3203746,13567504,10368208,6246854,5056528,3428420,13576452,12511492,8054288,540688,806992,2113552,2379856,7424260,14641634,7255568,6121955,13576675,10422532,7398148,14633443,14641635,13577898,6113076,9720262,3990278,1893126,3992098,7948548,12512004,12495394,5048580,14626474,14575876,14509966,10414862,10367182,10367438,8055267,10413966,12511715,15412451,6873860,15377038,15643076,15643078,12509956,13513158,5046406,15262468,15376900,13527300,15643598,13512910,13513166,14878754,15943940,14878980,14633284,1859746,10367186,1893124,6119878,12496432,12495408,5056170,8053508,1910414,13572420,6115780,10369122,3990162,7422724,6120656,10379718,6116560,14635462,10367430,14641412,3990178,12494352,12512034,12512006,3991186,10368210,7688646,1861892,12512014,6624466,13513156,5054608,6115782,5056016,6121732,14637381,6359300]
set_option maxRecDepth 16384 in
def Zh : List (List Nat) := [[1,4,3,8,9,5,0,10,23,12,1048705,25,29,7,1048706,1119],[1875,1777,3059,20,33,1773,4956,32,1719,1958,1048707,6,1759,1802,1242,1757],[1237,3029,2022,1048703,1899,1109,14,13,1178,19,963,26,1022,1048708,1048702,1172],[1048710,1619,1536,3130,1420,1048711,770,4610,3142,1271,1560,932,1143,1754,1415,1601],[4982,2873,1603,1086,2690,1434,11,1139,951,1621,2,3579,1743,898,1775,2029],[1048709,2903,1866,3322,1048700,4915,1048712,1081,2803,1115,4109,1048713,3319,1873,1052,1048714],[1208,1048715,903,2720,839,800,1016,1048699,953,2986,3166,1048701,1048723,4639,4215,4949],[1247,1907,3423,1048698,4643,1418,1683,2771,24,2006,3094,2282,2938,1606,2974,983],[1048695,1048717,17,1617,28,1048716,2980,1438,3393,1048697,1048696,3210,3640,908,1849,1048704],[1667,804,1048718,2755,780,1048694,1048722,1432,3644,1877,1048720,1048721,4998,1048692,1436,2218],[3549,987,1538,869,3110,4124,1048724,1048726,1048687,4038,3959,1964,4102,3240,1048727,4661],[4662,15,1108,21,1751,1048689,1048725,1883,2289,2133,4826,1048693,564,4647,3620,4615],[4006,3124,524,1192,1048691,4614,1048729,1048728,3597,3098,3163,3953,402,1048688,3132,3882],[2126,2793,1048756,3662,39,1238,2062,1048684,1048682,833,1048686,1048753,3979,1760,4083,1168],[1048685,1048690,4640,1048730,4655,4621,1048762,3495,1048719,1048740,3037,4978,1091,530,1048761,1048757],[1048681,3770,1625,1048661,3868,1048673,4984,4239,3834,583,2266,4280,3488,407,1048732,1048683],[1048738,1048787,1423,1666,1568,1048640,768,1421,2005,1207,1771]]
set_option maxHeartbeats 0 in
lemma ZxM : ZcV Zg ZqL = true := by decide +kernel
lemma capStep {D D' : List Zi} (hD : Zd Zg D) (hs : List Nat) (h : Zef Zg ZdN D ZqM ZqL D' hs = true) : Zd Zg D' := ZjP ZkR ZkS Zdx hD ZxM D' hs h
lemma capStepP (CP : List Nat) (hH : ZcV Zg CP = true) {D D' : List Zi} (hD : Zd Zg D) (hs : List Nat) (h : Zef Zg ZdN D ZqM CP D' hs = true) : Zd Zg D' := ZjP ZkR ZkS Zdx hD hH D' hs h
set_option maxRecDepth 16384 in
def Ze : List (List Nat) := [[w0,w1,w3,w2,w4,w5,w6,w7,w8,w9,w11,w12,w10,w13,w14,w15],[w17,w16,w18,w19,w20,w22,w23,w21,w24,w25,w27,w26,w28,w29,w30,w31],[w32,w33,w34,w36,w37,w40,w35,w39,w42,w44,w43,w45,w46,w47,w48,w52],[w51,w55,w56,w50,w54,w61,w60,w59,w58,w49,w66,w64,w65,w63,w71,w68],[w70,w69,w76,w75,w74,w83,w80,w82,w79,w81,w78,w77,w89,w90,w87,w86],[w84,w88,w85,w95,w94,w92,w93,w91,w101,w103,w102,w99,w100,w112,w110,w111],[w106,w108,w109,w107,w96,w116,w119,w117,w122,w114,w120,w121,w115,w118,w105,w142],[w143,w138,w131,w137,w140,w132,w141,w133,w134,w135,w136,w139,w130,w129,w173,w166],[w73,w170,w171,w169,w172,w164,w154,w165,w161,w157,w152,w168,w153,w149,w151,w158],[w155,w167,w163,w159,w156,w147,w162,w160,w150,w148,w146,w202,w203,w200,w194,w201],[w195,w185,w187,w197,w189,w190,w191,w198,w196,w192,w186,w188,w199,w193,w182,w184],[w183,w269,w268,w267,w257,w258,w263,w265,w266,w270,w128,w251,w238,w236,w237,w256],[w250,w253,w239,w242,w259,w260,w261,w248,w262,w245,w246,w264,w254,w235,w215,w230],[w240,w216,w241,w217,w243,w244,w247,w220,w222,w225,w231,w234,w232,w233,w218,w249],[w252,w229,w221,w224,w255,w226,w214,w219,w223,w213,w227,w228,0xffff3c3cffff0000,0x3c3c00000000,0xaaaabebeaaaabebe,0x88888c8c88888888],[0xf8f8fcfcf8f8fcfc,0x8888808088aa80a0,0xaaaa8080aaaa80a0,0xf3f00000000,0xaaaaa2a2aaaaa2a2,0xaaaab3b3aaaab3b3,0x373700003f3f,0xaaaabfbfaaaaaaaa,w126,0xff00ff3f00000000,0xff00ff0cff00ff0c,0x777700004444,0x777700007700,0xaaaaa0a2aaaaa0a2,0xaabba0b3aabba0b3,0x3300330033003f],[0x33003300330f3f,0xc0c4c0c4c0c4c0c4,0xcccccccc00440044,0xffffffff00770000,0xf0f7f0f0f0f7f0f0,0xccffccccccffcccc,0x88f888f888f888f8,0x88ff888888ff8888,0x88ff88ff88888888,0x770077007f007f,0xffff8888ffff88ff,0x33000000ff,0x3300ff00ff,0x2a2a00002a2a,0x333f0000333f,0x330033003f003f],[0xf0f3f0f3f0fff0ff,0x77000000770000,0xf8f8f0f0f8f8f0f0,0xaaaa0000bbbb3333,0xffeeffecffeeffec,0xc0c0c0c0c0f0c0f0,0xcccc0000ffff3333,0xcccccccc00ff00ff,0xff88ff88ff80ff80,0xffccffccffccffc0,0xeeeee0e0ccccc0c0,0xffff0303ffff3333,0xffffc8c8ffffc0c0,0xffccffccffccf0c0,0x3300000033,0xaaaabbbbaaaabbbb],[0xffff0033ffff0033,0x303030333333333,0x303333303033333,0x8888888880808080,0xf0f0f0f080808080,0xf8f8f8f800000000,0xf8f8f8f888888888,0xffff888800000000,0xaaaaa8a8aaaaa8a8,0xaaaaaaa0aaaaaaa0,0xc8c8c8c8c0c0c0c0,0xcccc8888cccc0000,0xeaeac0c0eaeac0c0,0xeeeeccccaaaa0000,0xfcfcccccf0f00000,0xffccffccffc0ffc0],[0xfffcfffc00000000,0xffffccc0ffffccc0,0xffffffccff00ff00,0xffffffccffff0000,0xffffffccffffff00,0xaaaaaaaaaaaa0000,0xeeeecccceeeecccc,0xfafafafaf0f0f0f0,0xfcfcfcfccccccccc,0xfffcfffcfffcfffc,0xffffaaaaffff0000,0xffffffccffffffcc,0xffffffffaaaa0000]]
def ZxN : List Zi := Zl Ze 512 5 (unB 46 0x2304004087f48c0204029fd03230081a5e40d68b302845010200964247b40802030ed 6)
def ZxO : List Nat := [911,3518,2243,321,268,3428,9724358,2985,958,292,2187,3219,3994372]
set_option maxHeartbeats 0 in
lemma Zbb : Zd Zg ZxN := capStepP ZxO (by decide +kernel) (Zed Zg) (Zk 43 0 0 (Zb Zh 1 (unW 3 1))) (by decide +kernel)
def ZhF : List Zi := Zl Ze 512 6 (unB 54 0x18041205031350608008100e4d41804120503935060800811004d4000c100e048310608070240a0c59020020403831a808008100e0c518200204038313608008100e0c4182086040c0314c0300810300c5182002040c031460102014300c44028020403965 15)
def ZqN : List Nat := [3518,357,256,2991,12514052,13572130,268,3004,3123,2763,10373154,2291,907,920,2733,263]
set_option maxHeartbeats 0 in
lemma ZqO : Zd Zg ZhF := capStepP ZqN (by decide +kernel) Zbb (Zk 43 6 0 (Zb Zh 12 (unW 0x551df77115434df7441dfa2d1301ef 2))) (by decide +kernel)
def ZhG : List Zi := Zl Ze 512 6 (unB 54 0x99bc080203091de04010182224408100a5a08891020402bc02224418040802270ed060102009de3b590040802030ed3601020080c3b4180408020e8ed0601020140e3b408100406120ed02040101876ee4180412050317d0608008100e5f4180412050397d 15)
def ZqP : List Nat := [1438,911,258,2763,268,321,3006,292,3511,14641476,384,2793,3518,1025,2991,3458]
set_option maxHeartbeats 0 in
lemma ZqQ : Zd Zg ZhG := capStepP ZqP (by decide +kernel) Zbb (Zk 43 6 0 (Zb Zh 11 (unW 0x3b1df3b1df1d8df1d8df0e0db3df831df154df45f429df 3))) (by decide +kernel)
def ZhH : List Zi := Zl Ze 512 6 (unB 52 0x18200209010cd182012020a0cd1838120501045c804e0020304509c102020304519bc08020e84518040802590451804081c2d045180408f12d045180566052d0451ad008052d04508104405038450810380227091081102022709109c00a0227091 15)
def ZqR : List Nat := [1438,9457680,1367,2763,12514052,256,3006,2799,356,2209,3251,2991,269,2811,2954,2280]
set_option maxHeartbeats 0 in
lemma ZqS : Zd Zg ZhH := capStepP ZqR (by decide +kernel) Zbb (Zk 43 6 0 (Zb Zh 13 (unW 0x75db3df331df8c1b1df1b1df45fa831dfa195df 3))) (by decide +kernel)
def ZhI : List Zi := Zl Ze 512 6 (unB 52 0x1804129d01051184c120501051d80412050105118041205100511820120208051182012020685118201202090511821040203051182008025b051182008025a85118210402038511804120501271182012020a199000c1009010cd18201c09010cd 15)
def ZqT : List Nat := [1438,10371280,12382980,292,2209,3193,14641412,2279,2243,908,2299,1431,268,258,343,2272]
set_option maxHeartbeats 0 in
lemma ZqU : Zd Zg ZhI := capStepP ZqT (by decide +kernel) Zbb (Zk 43 6 0 (Zb Zh 19 (unW 0x310335d1df8dcdf3344210df3210df34305 3))) (by decide +kernel)
def ZhJ : List Zi := Zl Ze 512 6 (unB 49 0x60807008240b71f8040a0605b95402050302dc7e010281c16e55008140e0b5028800c0b3428144007059a10060807008bce0101034305e704180040d41a00c100a04851c100a048142880f0402404144018213c020a200c106701051 15)
def ZqV : List Nat := [292,3006,1438,2728,2791,2763,256,14641412,909,269,2299,911,3364,10371280,3515,2468]
set_option maxHeartbeats 0 in
lemma ZqW : Zd Zg ZhJ := capStepP ZqV (by decide +kernel) Zbb (Zk 43 6 0 (Zb Zh 32 (unW 0x3591df591df8bbdf8bbdf591df8b1df03b3df3b3df33b3df4438bbdffb331df375153013010e37 5))) (by decide +kernel)
def ZhK : List Zi := Zl Ze 512 6 (unB 52 0xc100e012dd18208c02069a519180a02069a5000c100a0702d1820140e0282d003c100e0102d000c800e0102d000c1c840102d000c1c300102d184c1c050102dd83802050102d183802051002d18201c020802d18201c020682d18380a020682d 15)
def ZqX : List Nat := [292,2983,14641476,257,2729,2299,2755,3365,268,909,1113,2733,1088,2469,911,420]
set_option maxHeartbeats 0 in
lemma ZqY : Zd Zg ZhK := capStepP ZqX (by decide +kernel) Zbb (Zk 43 6 0 (Zb Zh 25 (unW 0x3133fb3374154c3df313114b4df929df610e341 3))) (by decide +kernel)
def ZhL : List Zi := Zl Ze 512 6 (unB 52 0x98040805012e900040805012e91ae40204013cd18200204069fd18040805069fd002002040121500040805012154004080206a1508100a0206a15180408025c3c9000c100e011c5 11)
def ZqZ : List Nat := [911,3388,2728,257,3006,5058722,1367,269,292,3365,1178,3166224,909,3251,2251,1163]
set_option maxHeartbeats 0 in
lemma Zra : Zd Zg ZhL := capStepP ZqZ (by decide +kernel) Zbb (Zk 43 6 0 (Zb Zh 21 (unW 0x330300a831df2d831df6e3331df331df0e3773b3df34 3))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxP : List Zi := ((ZhF ++ (ZhG ++ ZhH)) ++ ((ZhI ++ ZhJ) ++ (ZhK ++ ZhL)))
set_option maxRecDepth 16384 in
lemma ZC : Zd Zg ZxP := (Za (Za ZqO (Za ZqQ ZqS)) (Za (Za ZqU ZqW) (Za ZqY Zra)))
def ZhM : List Zi := Zl Ze 512 7 (unB 61 0x40805010340e3640080081004181b20008100a020c0d940040802068606c84080501034303650010b01004065028008a808020328108a8080501019408c1c0104814049f500a0081004062ca8098040802031659804081c01018b2cc0204028083a59400102014041d2cb3008100a0203965 15)
def Zrb : List Nat := [1438,7926532,2991,256,13572130,926,5058722,268,3219,2988,3364,2763,2212,2279,3415,2810]
set_option maxHeartbeats 0 in
lemma Zrc : Zd Zg ZhM := capStepP Zrb (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 58 (unW 0x2e33901ef1e31901efa1e388f3901ef1e34af31901efa33a3cd0001ffc12df30302331bdf332f4b1df824df3c10001ff3303a3088f309e4df332901ef01901ef3e0001ff30383 9))) (by decide +kernel)
def ZhN : List Zi := Zl Ze 512 7 (unB 60 0x1020080c111213d300af40a020316d3008100a025e16d3008100a020f16d3008100a020396d10201404062dbd13008100a0708aed3008100a020ea858050040802030d98098040802030d98008580802030d98009040802030d91208100a02030d90040040802038d9800810040d038d9 15)
def Zrd : List Nat := [1431,2763,1438,256,2208,3006,292,333,2988,2991,3364,2799,5058722,9457680,3994372,2212]
set_option maxHeartbeats 0 in
lemma Zre : Zd Zg ZhN := capStepP Zrd (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 35 (unW 0x12df003cf191df88fc12df2bf4901ef112bf00012df2cf5839df02bf4901ef844df33901ef3ecdf3c32df1e33901ef1e31901ef33 7))) (by decide +kernel)
def ZhO : List Zi := Zl Ze 512 7 (unB 61 0xc1001020400e0c4608008101a070623008100a0d03831182002040901c18bc0204028480e0c400304004081806230402802040c0311820020402860188c100102008300c4608008101a180623008100a0d0c03118200204010549e8c2601020083a4f4601020083a1127b30081004061213d 15)
def Zrf : List Nat := [1438,292,2991,12514052,257,268,3006,13572130,2763,1171,906,3995152,2273,3258,2799,3108]
set_option maxHeartbeats 0 in
lemma Zrg : Zd Zg ZhO := capStepP Zrf (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 39 (unW 0x2cfa78153b8369df8c3e73b2cf77901ef6901eff10df72cff10df120001ff0e0001ff120001ff73bf2bf5901ef06901ef5901ef4af012df42f19f1b039df0d90001ff 9))) (by decide +kernel)
def ZhP : List Zi := Zl Ze 512 7 (unB 60 0x30710c08050383102a00408050383100d80408050383131b804080503831343004080503831328004080503831309804080503831f008105a0503831f00810d40503831f008100a4703831304004081a03831f008100a1a03831304004082f03831f008100a2f03831304038080203831 15)
def Zrh : List Nat := [1438,3166242,2991,256,2291,13572130,269,3005,1171,2763,13517254,2989,292,2272,263,1050]
set_option maxHeartbeats 0 in
lemma Zri : Zd Zg ZhP := capStepP Zrh (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 44 (unW 0x1394df418294df3bf5bdf59901ef2901ef8901ef58294df3df5bdf59901ef2901ef8901ef511511712df81582bdf312df4b5df012df824df8cddfcaddfad824df844bcdf1 9))) (by decide +kernel)
def ZhQ : List Zi := Zl Ze 512 7 (unB 64 0x8701820020403831031b8200204038310343020020403831030411002040383103040ac020403831030404c0204038310304004082d038310304004086a0383100078041205038310f01804120503831190180412050383103040041205038310304038080503831000790c080503831030410c080503831 15)
def Zrj : List Nat := [1438,292,2991,12514052,13517254,2763,3005,13572130,269,256,1107,3130,2291,920,2793,263]
set_option maxHeartbeats 0 in
lemma Zrk : Zd Zg ZhQ := capStepP Zrj (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 57 (unW 0x219df1312df176901ef8c7219df1312df795df1012df4bddf11714df174b901ef1369df714df714df294df88f5957545f75394df02f795dfa901ef41a14df712df4414b5df7901ef17901ef52901ef12901ef4bddf7a1df 11))) (by decide +kernel)
def ZhR : List Zi := Zl Ze 512 7 (unB 63 0xc1043020082a0c5300c020401054188304004080d0a8310601020141a150620c100e020083e0c4182002040687c1883008100a0d0f831060800810041d062000608008240e0c4000c100e0201c1883040281c040383100030410c0807062980608008100e0c4c80c10010201c18d101820020403831 15)
def Zrl : List Nat := [3518,357,256,3447,12514052,3006,13517254,333,14641412,2763,2991,924,1171,2793,906,2729]
set_option maxHeartbeats 0 in
lemma Zrm : Zd Zg ZhR := capStepP Zrl (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 57 (unW 0x1a3e1dfe4f758e4df1757171714df745f174a901ef171175d171a901efa901ef14141e1a144c901ef13a1df17901ef17fb41824df88f94319df 8))) (by decide +kernel)
def ZhS : List Zi := Zl Ze 512 7 (unB 63 0xc100102009ec0c4c80c02090281818b204004080203031a8080081004060628c1001020080c0c4d820020401018188304004083c030310608218101a06062980601020340c0c4c80c02040681818a304004080d030314601020141a060620c100102008e40c418200204013d41883040e008020a831 15)
def Zrn : List Nat := [1438,911,357,256,3447,3994372,14641412,3995152,333,1171,2698,2974,2279,386,3258,2793]
set_option maxHeartbeats 0 in
lemma Zro : Zd Zg ZhS := capStepP Zrn (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 26 (unW 0x72cf88f0b1df5389df951ea741ba4af3e1dfa494aa77c91df7 4))) (by decide +kernel)
def ZhT : List Zi := Zl Ze 512 7 (unB 58 0x3008100412030edc020401018223b7008100a02033dd00601048140ea270400408020317d00601020140e5f7008100a060397d00601020140ebf704004080203135408050d0080c4d704004083c0313500601020140e4d7008100a060393500601020140ebe401838020902831 15)
def Zrp : List Nat := [292,3518,256,2991,12514052,3006,333,2799,14641412,1171,3166224,2763,2291,3447,2729,327]
set_option maxHeartbeats 0 in
lemma Zrq : Zd Zg ZhT := capStepP Zrp (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 69 (unW 0xfb19f19f83f012df02f519f191dff901ef188f714df15879dfa901ef1c24df45fe901ef81901efa88f83d1901efa901ef4f1df2de901ef48ccdf4a901ef824df3b1901ef824df3d881901efa88f83d1901efa901ef7901ef4f1df2d4488f4a901ef714df1d901ef1d901ef5a102f14 14))) (by decide +kernel)
def ZhU : List Zi := Zl Ze 512 7 (unB 61 0x408050101910244204028089c1112210201404f808891c80408020304448a002040101822244227020080c1112210207004060889108110202030444884e0050101822244204028080c11122102014041d0889108100a020384448800601020080c3b46130081004061da3008100a02030ed 15)
def Zrr : List Nat := [1438,911,7692742,256,2763,333,12514052,3251,3006,9457680,2732,357,386,2209,321,2746]
set_option maxHeartbeats 0 in
lemma Zrs : Zd Zg ZhU := capStepP Zrr (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 41 (unW 0x325df0b4dfa00a7f1e0c6f0e10df0e098fa054f042fa5f0c6f2e0e10df048ccdf4b1df1d4df483f0a01ef5a3ba0a01ef88fb6f4901ef 7))) (by decide +kernel)
def ZhV : List Zi := Zl Ze 512 7 (unB 62 0x3040040802038450c0204168080e1143008240a02038450c1c04028080e1172008100a02038453c0204028080e115b008100a02038450c0204028080e1143008100a10038450c100102008301143008100a020c0450c2601020080cc04300810040608b014c0204028089c2440008100a0227091 15)
def Zrt : List Nat := [1438,12514052,292,321,2208,3006,3511,333,14641412,2763,906,2733,2991,1367,9457680,3258]
set_option maxHeartbeats 0 in
lemma Zru : Zd Zg ZhV := capStepP Zrt (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 28 (unW 0x1779df45f142f389df759df94f1759df94f12cf110e0e10df325dfe10df083bdf3b325df0e08cf90001ff 6))) (by decide +kernel)
def Zes : List Zi := Zl Ze 512 7 (unB 64 0x3230100a020e84532008100a020e8450f008100a020e8451b008100a020e845c1008100a020e84503008100a020e84503008100a020f04503008100a021a045000180408052d045030980408052d04503008100a022d0450304028020403845030500408050384503008103805038451901804080203845 15)
def ZlS : List Nat := [1438,12514052,2991,257,292,2209,3006,9457680,3251,3128,14641412,258,386,268,2698,2735]
set_option maxHeartbeats 0 in
lemma ZlT : Zd Zg Zes := capStepP ZlS (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 26 (unW 0x8e4df716df001001b0712df8c8c02fa5f01a01ef101b02d0e164fb6f2cf 4))) (by decide +kernel)
def Zet : List Zi := Zl Ze 512 7 (unB 61 0xc02fb028080c11460e02014040608a17d0100a0203045081044050101822840805013e40c1146010201404c208a30400408020a8451804080501054228c1001020083e11460102014041f08b90180408020e8451820020401074228c0227020083a11460102070041d08a300810c2020e845 15)
def ZlU : List Nat := [1438,1107,12514052,9457680,2763,911,256,3006,3511,2729,14641412,292,386,2212,333,2799]
set_option maxHeartbeats 0 in
lemma ZlV : Zd Zg Zet := capStepP ZlU (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 6 (unW 0x3e5df0a4f0cacdfb7f 2))) (by decide +kernel)
def Zeu : List Zi := Zl Ze 512 7 (unB 62 0x30405808020f30d0c0204028080e88430081038022704500066f020080c1143099bc080203045c81001020080c1163040040802030456c1001020080c1172008103802030456c02040e0080c114300810b802030450c0204168080c1143008110202030450c0209028080c1143009c00a0203045 15)
def ZlW : List Nat := [1438,911,256,357,3447,3994372,3995152,14641412,2698,3511,333,2728,906,3006,2212,2799]
set_option maxHeartbeats 0 in
lemma ZlX : Zd Zg Zeu := capStepP ZlW (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 26 (unW 0xc12df4325dfa51fad03f8ccdf03e4df1d1df408f0042f5da5af27f27f2a01ef9a0001ff3e4df4af0 5))) (by decide +kernel)
def Zev : List Zi := Zl Ze 512 7 (unB 58 0x3008100a0203271c0204028080e9c7008100a0203bf1c020902808286670401004060a199c10040101c28664018041205010cdc1c010481404337040380802030cd00608020080e337040380802038cdc1001020080e337008240a020a0cdc100401018283370401004070a0cd 15)
def ZlY : List Nat := [1438,10371280,2763,292,2208,12382980,2279,1171,333,908,14641412,2811,1024,1111,3239,3518]
set_option maxHeartbeats 0 in
lemma ZlZ : Zd Zg Zev := capStepP ZlY (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 55 (unW 0x33a318f426f210df34ad351f13d210df33d51f003b8c0050e08c50505a05005a055a45f73bdf879df301e4f0b10df2b0001ff 7))) (by decide +kernel)
def Zew : List Zi := Zl Ze 512 7 (unB 61 0x1e08020080e1446080501004070a2304058080203851000c102e0101c288c02044e8080e1446014101404070a23098100a0203851d80408050101c28840822028080e14460102014ac070a23008100a2003851182008020801c288c1004010340e1446080200824070a23008100a0203bf5 15)
def Zma : List Nat := [3518,12382980,10371280,292,2763,2279,14641412,2209,3251,268,2811,257,909,1431,1438,420]
set_option maxHeartbeats 0 in
lemma Zmb : Zd Zg Zew := capStepP Zma (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 46 (unW 0x133a130114c12df4133b13011342f54f4e24df210df119fa03a34343aa3a334bf34 5))) (by decide +kernel)
def Zex : List Zi := Zl Ze 512 7 (unB 61 0xc020902808201446010481404120a23008113a02030511805040501018288c2604028080c1476010201404060a21020880a02030511820080208018288c1004010340c1446080200824060a230402808020f85118040805012d8288c0204028096a1440030402808070a2304028080503851 15)
def Zmc : List Nat := [1438,10371280,12382980,292,2763,3193,1171,2799,14641412,2208,2291,908,321,3511,268,1024]
set_option maxHeartbeats 0 in
lemma Zmd : Zd Zg Zex := capStepP Zmc (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 35 (unW 0x3b18f91f19f8c5d03a7d1df119f03318fa4ddf0e31a4079df6af2cf17a17511fb0001ff5 5))) (by decide +kernel)
def Zey : List Zi := Zl Ze 512 7 (unB 63 0x60a008240a14400000608048082880018201c090105100030400412020a20006080481004144000c100902808288304038120501051000f008240a020a38806010481404144780c0209028082899018041205010510637008240a020a20c1001048140414418201204028082883008240a1a01051 15)
def Zme : List Nat := [1431,12382980,2209,292,10371280,2763,14641412,909,2799,256,269,3251,2810,289,2469,3388]
set_option maxHeartbeats 0 in
lemma Zmf : Zd Zg Zey := capStepP Zme (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 115 (unW 0x1a1fb1550e37351f73a3ad443a3fb4cf2e1373774713f747d6f13d311741b6f14154f3173131141014111e373ad2901ef03fb0c9f1637b5fd6f15d1313a01ef3013369df388f3b1fa7f219df13037113f0ca0001ff310330 11))) (by decide +kernel)
def Zez : List Zi := Zl Ze 512 7 (unB 62 0x30400408200305d0c100102008e417430400408027f05d0c10013a0082a174304004e6020a85d980601020082a17430422408020f05d0c100102008d617430403808020385d0c1001020083017430400408020aa910c1001020082aa34304010040d0320d0c2604028083a834304010040d0c20d 15)
def Zmg : List Nat := [292,3518,3994372,3364,386,3251,2728,14641412,2216,256,920,2983,1113,2797,9457680,1431]
set_option maxHeartbeats 0 in
lemma Zmh : Zd Zg Zez := capStepP Zmg (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 15 (unW 0x779df5fcdfa25df1fd1df4403033e4df031c0001ff 3))) (by decide +kernel)
def ZeA : List Zi := Zl Ze 512 7 (unB 63 0xc1001020082a484180408050105490830400408020c12106010201404182420c1001020080cc441820020401054a483008100a020a949060800810040680a0c1001020f00d00418200204013fc2eec0400408020305dea080081004060ba8c1001020080c174d8200204010182e8304004083c0305d 15)
def Zmi : List Nat := [292,3251,2988,3006,256,14641412,3518,3994372,911,2476,3364,906,2279,3133,5058722]
set_option maxHeartbeats 0 in
lemma Zmj : Zd Zg ZeA := capStepP Zmi (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 0 (unW 0 0))) (by decide +kernel)
def ZeB : List Zi := Zl Ze 512 7 (unB 63 0x1b01001020080c2c418058c050101858ec008100a02030b106080081004151620c0204028082a2c418200204010785883008100a020f0b1060800810046b1620c020402808d62c4182002040101c5883008100a02038b11001020080c2c62a0408050101858c55182002040101890a3008100a0203121 15)
def Zmk : List Nat := [292,3518,2208,2991,3994372,3429,256,2212,926,14641412,906,1431,2799,2763,1178,3453]
set_option maxHeartbeats 0 in
lemma Zml : Zd Zg ZeB := capStepP Zmk (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 4 (unW 0x1bc12dfe10dfe10df 2))) (by decide +kernel)
def ZeC : List Zi := Zl Ze 512 7 (unB 62 0x300814040d0382d0c0205082280e0b430081405020382d0c1001010480e0b59008140406059a16402050101c16684001820020203179000601028080c5e4001820020203979000601028080e5e430400408020331d0c0204028080cc743040058c02030b1980601020080c2c59018040802030b1 15)
def Zmm : List Nat := [926,14637316,292,2208,2991,3429,906,2763,6125454,256,2799,908,12514052,2811,3258,2468]
set_option maxHeartbeats 0 in
lemma Zmn : Zd Zg ZeC := capStepP Zmm (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 67 (unW 0x19f31a6c34df12bf219df2bf6214df19f351f34a31bdf94f1dfa31bdf90344714df34179df343344714df43179df334344714df33c0001ff4343344714df4334520df1bc12dfd91df 10))) (by decide +kernel)
def ZeD : List Zi := Zl Ze 512 7 (unB 61 0xc2601028080e0b760104814040705bb008100a020382d000444050101c16bc0205010a40e0b460102808520705a0018040a560382d000c02051001c168c0209028800e0b460102014400705a30081404200382d18040a028181c168c1001010400e0b5e0102808200705a304004040d0382d 15)
def Zmo : List Nat := [3006,14641476,2279,292,256,2991,2989,3994372,3365,2291,2251,2208,903,940,3192,909]
set_option maxHeartbeats 0 in
lemma Zmp : Zd Zg ZeD := capStepP Zmo (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 53 (unW 0x31119f602f61f3e24df354a01ef4543adf413e24df34f14df401303e24df533e4f342f01354f03377bdf556219dfa19f3cc0001ff34 7))) (by decide +kernel)
def ZeE : List Zi := Zl Ze 512 7 (unB 58 0x18051c050382d0060102c180e0b40782002020382d00640008080e0b40180508020382d00601180080e0b40180592020382d00601828080e0b4640040a020382d11a01028080e0b4460040a020382d11601028080e0b40d8040a020382d20801028080e0b7128040a020382d 15)
def Zmq : List Nat := [2279,14579972,3006,2251,2729,292,257,2991,1088,1897220,2469,2299,909,911,3258,3365]
set_option maxHeartbeats 0 in
lemma Zmr : Zd Zg ZeE := capStepP Zmq (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 86 (unW 0x1e1001e24df1e15294df113a1331e13a1388f1e1a10e31e13b13388f13344388f41e24df0e1332e1001e1000e3557001e1000e355fc0001ff001e24df0e100118f1 9))) (by decide +kernel)
def ZeF : List Zi := Zl Ze 512 7 (unB 61 0xc0205010800c0b460800808200605af0081404100302d1820020206818168c0205010340c0b460800808240605a0018040a028482d000c020501420168006010280a0e0b400304028020705a00782802050382d780c14010281c16e4060a008140e0b4608050040a0705a001a3c02050382d 15)
def Zms : List Nat := [2991,14579972,2791,2698,2728,3006,256,292,1113,3429,909,2811,911,2469,3994372,1088]
set_option maxHeartbeats 0 in
lemma Zmt : Zd Zg ZeF := capStepP Zms (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 85 (unW 0x3618f18f19f33419f01619f334000e4359df001061e24df0e1359df60114325df64a14df4554314df0a14df1461824df359df7f5f174411359df1741369dfa7f294df0b1df59824df55d0001ff740e1359df151 11))) (by decide +kernel)
def ZeG : List Zi := Zl Ze 512 7 (unB 61 0xc1c0102808200b400307014042105a3070040a020902dc80c14010281816800601648080c0b408c00814040605a00d8040a020302d1894020501018168c2601028080c0b760104814040605a0008880a020302d78040a0214818168c0205010a40c0b400300814400605a3008240a200302d 15)
def Zmu : List Nat := [911,14637316,2299,357,256,2988,2791,3364,2698,3994372,2208,908,1113,2991,926,2793]
set_option maxHeartbeats 0 in
lemma Zmv : Zd Zg ZeG := capStepP Zmu (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 84 (unW 0x91f18f1359df4af889df11ad314c2f19f8c0b1f8c294df0b1df59334433404af3050e05004af3050e0500a4cdf18f10e2cdf1119f6053354a01ef455a01ef543adf418f18f0e0302d4b1df0035c0001ff003 11))) (by decide +kernel)
def ZeH : List Zi := Zl Ze 512 7 (unB 63 0x60e54014040b4003c1c010280816e20183802050102d1e03070040a0205a64060e00814040b418dc1c010280816830403802050102d0003538040a0205a00060e22814040b418201c090280816800183920050102d0608070100a0205a00060153014040b4183802050d0081680018040aa50102d 15)
def Zmw : List Nat := [2991,14579972,2989,292,906,2803,2763,2208,1113,1088,257,2791,909,903,922,3994372]
set_option maxHeartbeats 0 in
lemma Zmx : Zd Zg ZeH := capStepP Zmw (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 90 (unW 0x4634105d131e10431bdf3369df3710b1df03e4f219df314df3463713b41601e24df0e10a130e14674bddf374112d0001ff130e14315df631389df715df1617a01ef00e100b1df330076a01ef06605007 10))) (by decide +kernel)
def ZeI : List Zi := Zl Ze 512 7 (unB 58 0x18040a02031c500608008080e714018040a02039c500608008080eb7704004040d031a5c0205010340c69704004040d0c1a5c02050103430697008140420034290060a070040a0b40000c100e0102d0060807004040b4018201c090102d0060807010040b4018201c050102d 15)
def Zmy : List Nat := [292,14579972,2991,2728,256,2763,3429,2799,1113,926,908,2469,2299,3994372,911,2277]
set_option maxHeartbeats 0 in
lemma Zmz : Zd Zg ZeI := capStepP Zmy (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 140 (unW 0xe34af72bf71d1df3179df3747332bf733a7373470e34af72bf315df70e3747113a13313343363c6f4cf33a3ecdf03325df115a1b1f140e373bc73a3a5f13f47343d6f41e173d31e162f141414173737471e473131411414336360e3324df76a01efa5f62f3ac0001ff0e34 14))) (by decide +kernel)
def ZeJ : List Zi := Zl Ze 512 7 (unB 62 0x36600408050101d0e1601020140407430500408054901d04080501041240740018207e0102202004c03050040818801182014010206200460a008100a18800180412050132d3c1401020140e57431580408050395d940204028080c7665008100a02032450006010481404ca40018200202031c5 15)
def ZmA : List Nat := [3518,292,256,2991,2468,2291,7926532,2243,2279,333,3006,1171,908,14641412,1088,14883076]
set_option maxHeartbeats 0 in
lemma ZmB : Zd Zg ZeJ := capStepP ZmA (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 70 (unW 0x2bf318f4a14df3545a14df427fa14df54b1f9901efa9901ef3901efa9901ef3901efaaa01ef00314df52bf039df2e09a01ef18f18f19f712df18f759df7d1df712df7d1df1588f1039df08a01ef33a24df2bf039df74bcdf714df1d1df35bcdf75fcdf179df37344bcdf7 14))) (by decide +kernel)
def ZeK : List Zi := Zl Ze 512 7 (unB 58 0x1182014010201e036080500408078018207e010201e006082a80408078018fc02090281e00655008240a0780980408220281e07e0102014340780182002043681d0060104814da0770700408053681d006081e8100407401820ba040101dc1c3d02014040770717408050101d 15)
def ZmC : List Nat := [1438,257,10385668,911,2469,2763,2799,3006,3511,5058722,7926532,292,3389,2291,2729,269]
set_option maxHeartbeats 0 in
lemma ZmD : Zd Zg ZeK := capStepP ZmC (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 68 (unW 0x3901efaf4f03f2d540001ff8b0001ff71cdf940001ff5a0001ff71cdf1a0001ff1901ef33a24df34bcdf44bcdf0e44bcdf1e3e24df4af44af53aa4df550bcdf573cdf40035394df41e3418fba01ef442e31132f32f440e318f544af32f294df4 12))) (by decide +kernel)
def ZeL : List Zi := Zl Ze 512 7 (unB 58 0x1ae4020401019006081eb3404064128f4080501019c1c3d0201404064129740805010190103d020082006404174080208019006010200970064018200204011b90060104814046e7660040805011b9c1c0102014046e4018041205012490640805004080782a02014010201e 15)
def ZmE : List Nat := [3518,2279,5058722,14641476,6119878,2991,256,3006,2208,1171,333,2763,1024,940,906,3193]
set_option maxHeartbeats 0 in
lemma ZmF : Zd Zg ZeL := capStepP ZmE (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 110 (unW 0xa24df88f1e04ea01ef83bdfad043e0440a20df0442369df3e4df712df4842369df3e4df712df4224224242240e242a24dfa25df0bcdf40bcdf40bcdf83bdf200bcdf1fcdf4bd0001ff33a24df34bcdf44bcdf83bdf0e353ba01ef5583bdf43adf405369df03315df369df33712df3332f4432f32f403f4fa9901efda01ef4b1df4b1dfad9901efca01ef4b1df 18))) (by decide +kernel)
def ZeM : List Zi := Zl Ze 512 7 (unB 52 0xc1c840480a000c100e4f00a000c100e3380a000c1c091800a184c1c090280ad83802090280a183802090288218201c090104218201c090103618208c600103618381205010361918c0050103618201c090104a18fc02090281a195402090281a 15)
def ZmG : List Nat := [1438,256,911,2208,357,15948036,3365,2299,3388,3994372,908,2251,333,2733,10371280,3002]
set_option maxHeartbeats 0 in
lemma ZmH : Zd Zg ZeM := capStepP ZmG (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 63 (unW 0xb7f44af315df1460001ff7d90001ff7331260001ff702f73315df332bf77a0001ff44af88f889df29fd9f37f61fa01efd9f37f3d9f37f71cdf3d9f37f18f73ddfd9f62f35bf64f326f12901ef5cf334cfcb0001ff3540001ff8b0001ff940001ff8c0001ff 13))) (by decide +kernel)
def ZeN : List Zi := Zl Ze 512 7 (unB 49 0x60805038136080503812058078201c0901400c800e0480a 4)
def ZmI : List Nat := [1113,2251,292,2299,2208,256,3002,3994372,909,268,3515,1088,15149316,10371282,1061,911]
set_option maxHeartbeats 0 in
lemma ZmJ : Zd Zg ZeN := capStepP ZmI (by decide +kernel) ZC (Zk 43 101 0 (Zb Zh 24 (unW 0xa40001ff4d9f7dc0001ff4771a40001ffd9f37f5394dfd9f7a43316cf41 4))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxQ : List Zi := (((((ZhM ++ ZhN) ++ (ZhO ++ ZhP)) ++ ((ZhQ ++ ZhR) ++ (ZhS ++ ZhT))) ++ (((ZhU ++ ZhV) ++ (Zes ++ Zet)) ++ ((Zeu ++ Zev) ++ (Zew ++ Zex)))) ++ ((((Zey ++ Zez) ++ (ZeA ++ ZeB)) ++ ((ZeC ++ ZeD) ++ (ZeE ++ ZeF))) ++ (((ZeG ++ ZeH) ++ (ZeI ++ ZeJ)) ++ ((ZeK ++ ZeL) ++ (ZeM ++ ZeN)))))
set_option maxRecDepth 16384 in
lemma Zp : Zd Zg ZxQ := (Za (Za (Za (Za (Za Zrc Zre) (Za Zrg Zri)) (Za (Za Zrk Zrm) (Za Zro Zrq))) (Za (Za (Za Zrs Zru) (Za ZlT ZlV)) (Za (Za ZlX ZlZ) (Za Zmb Zmd)))) (Za (Za (Za (Za Zmf Zmh) (Za Zmj Zml)) (Za (Za Zmn Zmp) (Za Zmr Zmt))) (Za (Za (Za Zmv Zmx) (Za Zmz ZmB)) (Za (Za ZmD ZmF) (Za ZmH ZmJ)))))
def ZhW : List Zi := Zl Ze 512 8 (unB 67 0x18380204028080e394128040805010187c82b008100a02030f9010010200820061f200c0204028083e3e40182802040281c7c803040040802038f9006010481404071f38380204028080e3e4008100a020801c7c803008240a0203339006010481404076738380204028080c9f70700408050101d3e813008100a0203165 15)
def Zrv : List Nat := [2279,3518,12382980,2763,3006,1171,908,256,2991,5058722,13572130,1024,3193,2291,1107,268]
set_option maxHeartbeats 0 in
lemma Zrw : Zd Zg ZhW := capStepP Zrv (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 257 (unW 0x300f555f465f3dd6fe4f8424a3f0a221ef72f483b446221ef4486f428f424a3f37edf04ec428f5586fa3f2c0edf438f238f24a0f256edf428af426221ef4520df86f128f131a3f4093f128f5534136f9221ef1181a3f493f0b5476f176f9221ef5c2f31a0f8221efa3f138f138f4138f0e393f391f138221efa40e328f133447cf4093f428f526f5313f3303155f43d91fb1f44a3f40043446221ef50b54854f0a8adf4221ef2221ef4034430f30f05f03069f365f93f0400010df505221ef5221ef03a8adf4221ef2221ef4334430f30f05f4065f93f343526f530e1df332221ef3355f1221ef2221ef3855f3b1221ef0e0245f00a7af0827af27f757df757df3b08c3b00e9f45f0e01021ef0 34))) (by decide +kernel)
def ZhX : List Zi := Zl Ze 512 8 (unB 67 0xc0209028080ea940180408050101d52803008100a0203285c260102014040650a00c0204028080d0d40180408050101a18800040040802030d901001020081a061b20040805010340c3640180412050101872825008100a02030e5c1c010201404061ca0200204010400c3940182002040101c72803008240a02038e5 15)
def Zrx : List Nat := [3388,2991,256,12514052,3006,2728,2799,2178,1171,2763,3429,1178,7692742,14641477,333,2291]
set_option maxHeartbeats 0 in
lemma Zry : Zd Zg ZhX := capStepP Zrx (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 310 (unW 0x4c4f806df19af65f49d9d65f49af82f9d30f479af1582f93f82f93f93f11c4f165f19d9d65f19af82f9d49af4082f93f82f72f93f10c4f806df09af65f4abcdf65f9afbfcdf7bf49af4092f93f82f1e0a2f4a082fe221efc4f65f28f65f465f415f92f92f65f6d7d6bf92f92f65f97edf92f465f7d28f092f93f92f4c4f65f465f492f92f65f6dd221ef92f92f65f7bf92f465fd221ef4092f93f92f72f22094f0223b94ffb0022030e091f32023f23f220e02020022bdc221ef23021ef82f3b94ffb0e9f21eadf3b03b83f3223f23f21021ef0e27d23021ef82fbdc221ef2094ffb00e20e9f1eadf3b03b530df37d23f7d21021ef220c4f0300fb121ef5582fb4f30f05069f507d47d0e0240b221efca5df35edf72f00f400f4a1e43555f210df3b22ca5df246bf200f400f2b7f40e233a0f300fb121ef4b4f482f2e3f9f433a0e3c4f5300fb121ef5582fb4f30f4057d47d553e1df55 43))) (by decide +kernel)
def ZhY : List Zi := Zl Ze 512 8 (unB 70 0x608008100a020383118380204028080e0c4003008100a1003831000c0204028480e0c7203008100a0603831000c1001020080c4f40030980408020313d000c020401018224f46130081004060893d1804080501018230e4003008100a020316d198c0204028080c5b46010b0100a020316d180408050101822bb4003008240a02032a5 15)
def Zrz : List Nat := [292,3258,2991,3995152,12514052,2208,333,256,2279,2763,1171,14641412,1367,3006,906,2793]
set_option maxHeartbeats 0 in
lemma ZrA : Zd Zg ZhY := capStepP Zrz (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 192 (unW 0x15a491f5041c3fa11d1faaf55f418476f52d8141859d1f9155cd09703df948f8c76f829f42d855e40001ff1c97df4e97df1d1f5515cd55a021ef5fda2f15463dfd1f96d37edf6c0001ff6d50e04a0403321ef1e04fb042e0cd2121ef4840df7d2321efcd400ae0df400bd41321efe9fe9f00a940df001b9e0dfbd103df2121efe9f0fdc07df09af01b803df0c17dffd40321ef7bfe9fa91f9afa0093f0e0c07df1b803dfa09af9af4a97df25f9dfb9d240df45ed0df401fd806df19af1c17df9d1fd9d30fd1f1d1f7bf4749af1093f1 26))) (by decide +kernel)
def ZhZ : List Zi := Zl Ze 512 8 (unB 67 0x18201401020140e0c4018ac02040281c1880307004080503831c140e008100a0706200c8601020140e0c4018044e040281c188030082408050383100601678100a0706200c0204168140e0c401804086a0281c18803008100a1a0383100601020145e0706200c1001020080e0c40180412050101c1880f008100a0203831 15)
def ZrB : List Nat := [292,3518,13517254,10371280,12514052,2991,2763,3006,1171,268,256,2209,1113,906,3365,2178]
set_option maxHeartbeats 0 in
lemma ZrC : Zd Zg ZhZ := capStepP ZrB (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 321 (unW 0x55d145bfc5f5547f4188144158575f9159597d47fcd93f9703df948f87d1fd1f0e1bfcdf860001ff5b5f18bf33edf1421efea0001ff17717dfa021efa021ef157f57fc9fa021efa021ef1c3fb5f447f47f1845d81cd2e1cd5bf5b5f1acd11adcd457f4157f9321ef57f48f148f14911fecdf1803df0421eff321ef454fecdf57fcd454703dfa021ef48f1471141e145417cf130fe321ef1757fcd11418ecdfa021ef114911411450e14cd1cd0acdfd321ef127f8ecdfc321ef48f91f8526f14106ffecdf72f717df572f383dfb321efa321ef57fcd155703dfa021ef48f91f8526f141813f451559321efcdb4f083df8321ef1121ef703df548f8c7321efc2fb1f1410e51021ef57fcd55703dfa021ef48f8c808f451f85502f14155157d57fcd550eadfa021ef51a0f114a4ad1c5f17af1154f51f44a8f493f1e1445951545530f4547fcd93f51e1c3f1c3f48189cdf14321ef1148a0001ff72fc3f4e221ef4e221ef01e1 45))) (by decide +kernel)
def Zia : List Zi := Zl Ze 512 8 (unB 67 0x18380204028083e0c40000c0204028781880001820020403831006080500408070620000601048140e0c40182802090281c188000780408050383101e03008100a070620d40601020140e0c40c80c02040281c188510180408050383110e03008100a070620000601020140e0c40182002040281c1880f05004080503831 15)
def ZrD : List Nat := [3518,13517254,292,12514052,2991,3004,1107,268,2763,10373154,256,2291,1090,1112,2799,3365]
set_option maxHeartbeats 0 in
lemma ZrE : Zd Zg Zia := capStepP ZrD (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 335 (unW 0xb1f170f55f147f47f4021ef4e1852e1b0f511b0f11559557fcd0e15548f115d91f11c5f6e13b75cf750001ff78c11ad113b483f457fb1f0e148f14a4f90001ff1c5f1e1750001ff64f44a8fa8f493f0e1aa14741d6f5b5f650001ff145b0f30f57b0001ff715b0f59557fcd41155115945455430f4547f47f593f54e1829f2e1872f71175f1154f784e021ef42f0e1fb448f1c3f6421ef2e1858d6f1872f72f58708f858457f848f0e1a8adf5421ef4421ef1458115f4505f440b45457fcd448f8184187321efa4f85808f980b85557fcd848f8184185f858a38adf3421ef2221ef33edfb0f7abdf33edf15957fcd9818414851021ef3d15991021ef57fcd48f4e1852e1b0f511b0f11559557fcd0e15548f189136f2e1b90001ffe4fc5f12421ef1113fb0f760001ff58cc2f64f7c2f557fe4fb7f448f48114ea0001ff172f4e221efe221ef4e221ef40e1 42))) (by decide +kernel)
def Zib : List Zi := Zl Ze 512 8 (unB 69 0x18201401020340c0c400601020141a06062608008100a0d030313050040805068181898200204010340c0c4c0204028081a0606260800810041203031f008100a020901818800c1001020082a0c4c100a008100415062003008100a020a83130400408050105418800c1001020083e0c401e0102014041f062608008100a020f831 15)
def ZrF : List Nat := [1438,911,2763,12514052,6119878,256,357,3006,14641412,333,3251,906,3187,3193,922,1091]
set_option maxHeartbeats 0 in
lemma ZrG : Zd Zg Zib := capStepP ZrF (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 127 (unW 0x4ea0001ff740001ff41b3b1b4bb0001ff41b65fe9fb0fc40001ff5cd82f82f43321ef1b1b0af250001ff82f82f4d6f5447af3bf7afad83f448cd1740001ff547afbafa089cdf5b8c3f050001ff0a0e103f7af13b0001fffbfb7840001ffa7f3321efc6fca0001ff050001ff1c4f8cf918cfcd151b0f55cd03321ef510af2d0d40001ff7eadf0e13b7af17eadf03f3b0e14411c3f7eadf1c3f4321ef1c3f7eadf0e1440e16cf5154 21))) (by decide +kernel)
def Zic : List Zi := Zl Ze 512 8 (unB 69 0x3c8604028080c0c4c1043020140406062054008100a020303100d804080501018189a180204028080c0c4ca001020140406062613008100a0203031f00810d4050101818f8040805238080c0c4c1001020680406063e0102014340203031304004082f0101818f8040805178080c0c4c100102008200606200304004080d03031 15)
def ZrH : List Nat := [911,1438,256,6119878,12514052,2763,292,3006,14641412,333,3251,2799,2291,3187,3258,922]
set_option maxHeartbeats 0 in
lemma ZrI : Zd Zg Zic := capStepP ZrH (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 116 (unW 0x414321ef1a41419cf0a6df8421ef3321ef15cd1cdcd750001ff7d4753df88cfba0001ff6dcd5b3f750001ff55cd05588cfaa0001ff6dcb5df7421efcd575fdfb3f3b55cd05511b5a41a2f1a21f811b53b0a4a2f797dfa21fa2f83fdf37fdf7abdfa21fa2f9bf75fdf7abdfb40001ff21f6b0001ffa083b035edfc40001ff3b1b41b1bad7af4e9f0b0001ff1b2d240001ff782f82f41e0001ff3321ef1b 20))) (by decide +kernel)
def Zid : List Zi := Zl Ze 512 8 (unB 73 0xc0204028080c4d40006010201404065f20000018041205030310001828020902818188000c1043020080c0c498060800810040606232030400408020303187018200204010181881a181001020080c0c40c1044008100406062060815804080203031030404c02040101818818200204350080c0c400060104814040606200031c0100a0203031 15)
def ZrJ : List Nat := [1438,911,12514052,3995152,256,357,3447,14641412,2698,2799,333,3251,2291,3258,1107,3006]
set_option maxHeartbeats 0 in
lemma ZrK : Zd Zg Zid := capStepP ZrJ (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 173 (unW 0x888cfb83321ef865fa8a8cd03321ef84492f4fb4cbd221ef092f72f0e147176f15d50e145caf3e1b0f11b0f195cd0e1582f50e1590e176f551caf1b0f5111e5141e1b1f3321ef162f1c9f41441353dfa421ef3321ef1a2f17eadf3b2d2d62ff9f41a2ffd7eadf13fb3f93b421fd6f11b13fa4a2fa21f060001ffb6f1b64f3b013c0001ff518cf1591e155caf1551b0f51cd01195f91a3f7121fb3f51787df787df9421efb0f51cd21f021f3321ef1 22))) (by decide +kernel)
def Zie : List Zi := Zl Ze 512 8 (unB 70 0x613008100a020e84518040805010483a1146010201404060e845000c0204028080e114613008100a020384518040805010480e114601020140406038451804080501018222466010201404060889100040805010182224420402808240608891000c0204028080d0f400001804080503a89000c0204028080c5f4003008100a02032fd 15)
def ZrL : List Nat := [3388,12514052,292,321,3006,3251,3166224,2728,911,6119878,2763,333,2799,3258,3187,256]
set_option maxHeartbeats 0 in
lemma ZrM : Zd Zg Zie := capStepP ZrL (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 173 (unW 0xc2f3d0df47fb40df4021efbd06fe97df04021ef2121ef007bf1b21f4021ef4021ef83fab1f408fa82fbd51f48c8cb8f4e0001ff47f93f04600001ff111b91f03f64fbd91f47f41bbdd50001ffe97df01bbd2121ef1aadf03f3d79f4021ef1f40001ff21f003d79f05ded0001ff0610001ff5d00aa51f2121efed0001ff0021f0610001ff3b0ad0e08cc2f8bfbde97df0e0bb0001ff040bfcdf82f482f47f93f082f4021ef4021ef0f021ef3e1852e195d1f11a11559557f0e182f155a021ef48f18823fa23f886f40fa8a23f47f93f06db3f4021efb3fe221ef4440f0f0001ff4cb47f93f072f4021ef72f 30))) (by decide +kernel)
def Zif : List Zi := Zl Ze 512 8 (unB 71 0x18280204028080c117209804080501018229e13008100a02030456c260102014040608a184c0204028080c1143680040805010182286010b0100a02030450c02bd02014040608a1804081c028080c1143008100a020801822860800810040d030450c0204028081a0608a18200204010480c114300810380209018228003008100a020e845 15)
def ZrN : List Nat := [911,1438,12514052,3995152,256,357,2208,14641412,268,3251,2698,3447,3006,906,3193,258]
set_option maxHeartbeats 0 in
lemma ZrO : Zd Zg Zif := capStepP ZrN (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 68 (unW 0x4b5fb50001ff8afa001b760001ff008af3b001ba01bcdcd4896dfcacdf5af27facd08aadfabcdfb421ef013f5df90001ffacf35edf6bfba0001ff150001ff0b0001ffa401b050001ff43b02c0001ff8bfe4fcd0ea6d27f5d91f8c8afdafdd0001ffcd0f90001ff0 13))) (by decide +kernel)
def ZeO : List Zi := Zl Ze 512 8 (unB 70 0x1901804080203045000c1001020080c11460805004080203045c80c2601020080c11460809804080203045000c0227020080c1146130089c080203045000c02040e0080c1146130081038020304500c80204028080c11400f008100a0203045006c0204028080c114003008100a02030451a4c0204028080c114608008100a0203045 15)
def ZmK : List Nat := [911,1438,12514052,6119878,256,357,3006,2728,14641412,333,2698,3251,3193,321,2732,2799]
set_option maxHeartbeats 0 in
lemma ZmL : Zd Zg ZeO := capStepP ZmK (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 159 (unW 0xcd0c4f0fd0cd06d0cdb3fa2f2121ef64f21f05d650001ffcd001ba0f41b047afc8f013f750001ff0e01b4b5f29f00f90001ffd40001ffb7f7a0001ff00a0f090f4f421ef83fdff421eff421ef46d0521ef4a50001fff421ef21f1e047a0001ff04a0fd421ef044d421ef4d421efe421ef445dd421ef2d4630001ff5db6f4da0001ffc30001ff00fb7af007af9a0001ff00b6f5af3e01bc421ef0c421ef4013f240001ff2e0cdcd03bcd06d6dcd6d75fdfaa0001ffb3f2121ef6db5fd6fcd006d00c4fcd01bcd0cd42121ef06ff40001ffcd1e0482f3b0a0f7d0df00 28))) (by decide +kernel)
def ZeP : List Zi := Zl Ze 512 8 (unB 67 0x180408050d0080e147008100a020801c28e0102014041203851c0204028080c1433380408050101c286670700408050101866803008100a02038cdc1c0102014040719b80408050101828337008100a020385066e010b0100a020f30d00601020140406443aa80204028080c8840180408050113822e13008100a0227045 15)
def ZmM : List Nat := [1438,2763,1431,9457680,12382980,2208,2279,256,292,333,2811,14641412,3006,3447,3251,908]
set_option maxHeartbeats 0 in
lemma ZmN : Zd Zg ZeP := capStepP ZmM (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 120 (unW 0xa2f33c3fdfb4fb90001ff7bfdf081edf660001ff00f6bf3cf83fbd8cc9f1a0001ff0abf38c1a0001ff13d98f210df38cf4fb90001ff0a555f015f03bc2f0fecdffd502521ef2d051e003f555f5da70313d260001ff70b10df31a0001ffa25f41521ef15f01b0fd6d27f0121ef40f72f7cfe9fbb0001ff640001ff02321efb3f01bb3f0015f01b0fd6d27feaf072f7cf03b13f03b0660001ff0e0101b2d13f3b0df0 21))) (by decide +kernel)
def ZeQ : List Zi := Zl Ze 512 8 (unB 72 0x3040040802038510003040100a02038510608070100a0203851000f008100a0203851c403008100a02038511e03008100a02038516a03008100a02038513203008100a02038516203008100a02038510637008100a02038510608008100a0203851060a008100a02038510601138100a020385106010b0100a02038510601020700a0203851 15)
def ZmO : List Nat := [3518,12382980,2279,10371280,2243,2209,1171,14641412,292,268,909,2811,257,3511,1113,3495]
set_option maxHeartbeats 0 in
lemma ZmP : Zd Zg ZeQ := capStepP ZmO (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 114 (unW 0x3d31105fa3f0e1fb1460001ff1775521ef14bf1798f31105f1e313a50001ff3b1f9a0001ff0e3cd0351f0260001ff116375bf0af760001ff05fc3f5bf13a3f13521ef74521ef3521efa1730113ac3f36e90001ffa8adf351f491fa2f3260001ffeafa300f4c50001ff90f13b5f0311d6f6ca0001ff0760001ffa43803df40fecdf5d25f4301df3bd40 18))) (by decide +kernel)
def ZeR : List Zi := Zl Ze 512 8 (unB 72 0x3040380802030510003040100a02030510608070100a0203051c403008100a02030513203008100a02030516203008100a02030510637008100a02030510601020700a0203051060102014340203051060102014041003051060102014041203051060a008100a020f851000305004080503851000001820080203851000304038080203851 15)
def ZmQ : List Nat := [1438,10371280,12382980,292,2763,1107,2468,1431,3193,2683652,2279,2811,268,3251,2728,3429]
set_option maxHeartbeats 0 in
lemma ZmR : Zd Zg ZeR := capStepP ZmQ (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 156 (unW 0x37372e171bc7117360001ff93f6521ef11331135cf30e13cd0300c2f16373f4f39d6fda2f3b3f860001ffbcf300f6210df1eadf90f1360a3bd6092fa2f33c3fdf7bfdf03b00f6bf9d91fbd8c5d047fbcffb147fc4f9d1bcfa1360001ff8521ef1a0001ff1747f47f136f7521ef593f510e313b1f139da3a5fabf10e3bc3fbea0001ffbc7132d351fabf73e13730e719dfb7360001ff774bf772f0df93f6521ef6521ef11 21))) (by decide +kernel)
def ZeS : List Zi := Zl Ze 512 8 (unB 67 0x1a240204028083c1740182002040101c2e803008240a020385d01e010201404070bb8200204028080e1770700408050101c2e80304004080203291c100102014040652200c1001020080ca34008100a020801956803008100a0203aad00003008240a020a200c1c010481404144018041204028082880001820080203051 15)
def ZmS : List Nat := [2799,292,2763,14637316,2728,1171,3006,256,3518,3994372,2291,2991,908,3429,2208,333]
set_option maxHeartbeats 0 in
lemma ZmT : Zd Zg ZeS := capStepP ZmS (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 267 (unW 0x1fb9ecdf25f55f41a0fa96df0e125fd521ef18c45f0e4114c4fa96df14a96df525fe521ef530f45152e1a96df125fd521ef172f440e01a0fa96df25f55413b125f55f421f4a0fa96df21fb10df21f1e421fa21f41eadf44c521ef4b10dfa0fa96df5021f0a0ffd21f021f046dfd21f62f21f7bf6d40c521ef002a521ef6d92f92f9bf6d490f90f9bf0d5fdf92f490f0b521ef092f092f90f090f86f0c4f90f28f90f003a521ef44c3fdf90f390f028f0e03bacd1474cd12d98f3b3badfb1474a7ff5f4cd10e40a0001ff7fbcd61175df40001ff0e1fb77aaf47aaf54f72d783f79f7477aaf6050001ff11cd3bedf55f9521efcd413fcdf181f102f102f797df411cd141cd14101332e13a38af117aedf0e1bc1e1746df1bc1302f30fe0df0e1746df1e1 37))) (by decide +kernel)
def ZeT : List Zi := Zl Ze 512 8 (unB 67 0x182002040d0080c177040040849010182e803008100a200305dc10010200820060bb8200204010340c177008100a02068182ee080081004120305d006080081004150bb8200216020082a174018040805010542ee08008100a020a85d0060800810041e0ba00c0209028083c174078040805010782ee08008100a020f05d 15)
def ZmU : List Nat := [292,2991,3429,3258,256,3994372,2988,14641412,926,2763,2799,1171,9724358,1438,2728,906]
set_option maxHeartbeats 0 in
lemma ZmV : Zd Zg ZeT := capStepP ZmU (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 129 (unW 0xa2fabfdf2d25f51e003f7d08896df86f0586d0ca5dfabddf9dcacdf8aadfa4f108f48aadfcacdf00154cacdf896dfad53d2e186f5da83fa5f64f25f2d11917d1186f5155051a0f591f0e19d125fd521ef18c231df49ecdf144114147d9d525fe521ef530fd1f4d1f569f5150e1a9cdf119cf9dc3f1c3f25fd521ef172fc3f49ecdf1c3f40e01a0f25f554 18))) (by decide +kernel)
def ZeU : List Zi := Zl Ze 512 8 (unB 69 0x1b441001020080c174c10440081004060ba6080092808020305d3040045404010182e98200204560080c17401e013981404060ba608009cc0a020305d03a8040805010182e806c0204028080c174da2010201404060ba650008100a020305d3318040805010182e984c0204028080c174c022a0201404060bbe01022b00a020305d 15)
def ZmW : List Nat := [911,357,256,3518,3429,2988,3994372,14641412,3006,5058722,3251,2793,2799,2216,1178,1113]
set_option maxHeartbeats 0 in
lemma ZmX : Zd Zg ZeU := capStepP ZmW (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 95 (unW 0x1e4f4a2fa0f9d21f9da4f108f41a0f58c3f1c3f19cf21f9d1c521ef004f43df0621efc521ef1520df1a0f55f43df07d05f03b7d05d521ef0b3f0551e07d05f0a31df7d05f521ef0b3f0551e05400a2f19d21f0e0151e011cacdf527f0e0154c3f0 13))) (by decide +kernel)
def ZeV : List Zi := Zl Ze 512 8 (unB 73 0x18200204010340c4840c0204028081a062420003008100a02033110001820020401018a4818200204028080c5240c0204888140406292060800810041003149000180408050101ca48000c0204028080d104001e0102014040669a0003008100a020334d00018200273010182e9300c1001020080c1746406080081004060bba4030400408020305d 15)
def ZmY : List Nat := [911,357,3429,3518,3994372,256,9724358,2728,2799,926,14641412,3251,2698,2746,1178,3453]
set_option maxHeartbeats 0 in
lemma ZmZ : Zd Zg ZeV := capStepP ZmY (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 129 (unW 0xbd82f2d1b03f482fbd2d1b4a40e023fa23f6dfd65f7bf823f0b3f3621ef8221efcb46d4a0e48221ef72f0a0f6bf64f406bf000fabddf8221ef9de221ef28f446bf9d48aadf2621ef49dbccdfd1f428f0072f0e97df046bf6d00440b3f00440044072f00440044072f190f21f520df21f2e1c2f144b421ef1a2f17eadf3b2dc2f41a2fa0f7eadf831dfb3f9421f1621ef 18))) (by decide +kernel)
def ZeW : List Zi := Zl Ze 512 8 (unB 67 0xc0209028080e7740180408050101cee803008140406059dd00601028080e0b3ba00c0204028080ed440182002040101858e08008580802030b1c100115010040616200c0204028080c2c70400408050101858e010b0100a02030b1c022a02014040616200c1001020080c4840180408050101890e08008100a0203121 15)
def Zna : List Nat := [292,3006,2988,2991,14637316,2763,3258,3429,906,2208,3994372,256,1171,1438,2799,1024]
set_option maxHeartbeats 0 in
lemma Znb : Zd Zg ZeW := capStepP Zna (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 186 (unW 0x4fd44559d5fd530fd1f4d1f05b4f50fd0407eadf9d5fd0d1f50b4f0049d5030f0069f5fd4285df4621ef4fd7bf0e040b4f5b4f01006449d5530fd1f4d1f0fd4285df4621ef4fda521ef03541b4f5b4f12b0001ff550ebfdf0a8fa521ef9d40d1f4a521ef051f1ba0f41b1b9d41b1be9f5d1b1eadf3b6af44b1f1b425fc2fad1bf4f41b1b62f1b49d1b1b41be9f1eadf3b08ffb041b1ba0f3b50425f91f5d1b1bad44a0f1b49d44a41eadf4e49d0e41eadf44041ba0f641df50 24))) (by decide +kernel)
def ZeX : List Zi := Zl Ze 512 8 (unB 67 0x180408050d0080e0b4018040a4b0101c1680300814f0020382d0060102808200705b8041205010400e0b7008100a020801c168030081404210382d0060102809140705a00c0205010480e0b7008240a020901c16e010201404120382d00601028080c0b34200c02050101c16684018040a020382e24803008240a02031dd 15)
def Znc : List Nat := [2746,14637316,292,321,2991,2208,3429,2799,2763,908,3994372,1178,2811,911,926,906]
set_option maxHeartbeats 0 in
lemma Znd : Zd Zg ZeX := capStepP Znc (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 267 (unW 0x90fa2f31b4f30f17da0f17121ef54f30e17df50001ff15110ba0001ff1567d4107d3f7b5f35571521f5575056065308c598f00f7621ef59d3f450001ff1359db0001ff92b64971cc400fc9f2b7400fcc4130f17d17d36f1583f311e50001ff311cb0001ff1772b12b61411443b4b4f37413547fd0e1d3fd3f4cfd3f5bd4121ef5fb3558bf1ca0001fff0f0f0f606527f710427fbda2b565427fbd06f4130f604440001ff0e405f4969f4c23df6621ef4d43dfd43df441db0001ff340e010464360001ff0e405f49c23df6621ef472f28f441a7f34551c6f942e1793fc13df5621ef4493f72f93f183f31183f31154f511b81df71015f44005fd007bf5069f50b4f0 33))) (by decide +kernel)
def ZeY : List Zi := Zl Ze 512 8 (unB 70 0x3008580a020382d003c0209028080e0b5e03008240a020382dc80c0209028080e0b4608008240a020382d000c0279028080e0b400300a400a020382d003c0204028080e0b5e03008100a020382dc80c0204028080e0b4608008100a020382d000c021c028080e0b400300b540a020382d000c02050d0080e0b46010481434020382d 15)
def Zne : List Nat := [3006,14641412,2279,2729,2698,2991,292,257,3105,2469,3994372,2291,903,909,906,1154]
set_option maxHeartbeats 0 in
lemma Znf : Zd Zg ZeY := capStepP Zne (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 215 (unW 0x4595140e585f451a96df1137414370e485f47419cf3737373a2fd3f540001ff667f43742fdfa0f376ca0001ff74477190f73590f750e72b6743fd7191f31138f142fdf950001ff13112b15185fbb0001ff172b12b67144131e13114185f7cf14a621ef103009cf31317cf7cf313a2f7ecdf640001ff6043142fdfa0f31679f7443575f355135bd4121ef585f451fdfd421ffd41e313371acf21f85f7163633285df4621ef473a2f9621ef53311e585f3a1df8621ef05690ffd35090fa2f35 24))) (by decide +kernel)
def ZeZ : List Zi := Zl Ze 512 8 (unB 64 0x78040a020382d0f018040a020382d94018040a020382d35018040a020382d19018040a020382d31018040a020382dd6018040a020382d033d8040a020382d03140040a020382d03040040a020382d03050040a020382d03540040a020382d03009140a020382d03009e80a020382d030089c0a020382d 15)
def Zng : List Nat := [2799,14579972,3006,2729,2763,911,257,292,1088,1113,2469,2811,2991,909,3994372,926]
set_option maxHeartbeats 0 in
lemma Znh : Zd Zg ZeZ := capStepP Zng (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 349 (unW 0x3306f313860001ff950001ff49cf13d3f330c0001ff71374f3349cf41341e19cfb621ef1350e35b1f3060001ffa50001ff02edf3633fb0001ff0343402edf0313353352b32b4405f404315f031335335a30e4330f3605f4064315f0313a2f9621ef535fb3460001ff5a50001ffd3f36363cc0001ff67f033454f305130e5300f7621ef5590f401490f03133a3fa3f590f312d90f716370c23df6621ef415f15f037435452b0e4714131131150e1430fc621ef61761412e3a0f17121ef5060001ff3a0001ff42fdf3130001ff3636adec0001ff33bc0e3c20001ff3442fdf3415945545936f10e545118cf0e13402edf02edf43538f442fdf1176f48cf0e160b0001ff477419cfb621ef1191f1311c50001ff1518c179a1df17674113390f390f31a3f34582f82f2b44385df3a3f553543390f390f31a3f34582f82f0e43606a3f0a3f605300 41))) (by decide +kernel)
def Zfa : List Zi := Zl Ze 512 8 (unB 67 0xc02d5028080c0b4018040a1a0101816e010481434020302d00601029e0040605a00c0205010400c0b7008240a0208018168030081404120302dc020902808240605a00c0216028083c0b40000c14010281c168030500412050382d0060a008100a0705a0000608008080e0b40182002090101c168030400408020382d 15)
def Zni : List Nat := [926,14637316,292,321,2991,908,2763,3429,2799,2208,3994372,2291,903,256,2793,3258]
set_option maxHeartbeats 0 in
lemma Znj : Zd Zg Zfa := capStepP Zni (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 276 (unW 0x303313370021f7063633285df4621ef470a2f9621ef03305521fb4fb4f5090f0e06590fa3f30090fa2fa3f30b4f5a3f007a4f0e070521f11e060650308c554f00f7621ef59064f13086fcc95121ef90645121ef00cc400fcc179006af05bd4121ef53b0e0a0e0f0f060607004bdf5f10f0f604595140e54550e159aa103f0e52df40001ff1b0f54bf715b0f5741176f41751144754476f176f4454776f5114151e1417cf14c621ef1776f55133b8f3133b3d50001ff450001ff410e3bc3a7d0001ffbc71343a20001ff442e143737410e47a474113131e1417cf72b1df174c621ef1431 29))) (by decide +kernel)
def Zfb : List Zi := Zl Ze 512 8 (unB 70 0x94018040a020302d00640601028080c0b4031018040a020302d03580601028080c0b40033d8040a020302d000c1001028080c0b4003050040a020302d000d5001028080c0b4003009e80a020302d003c0209028080c0b5e03008240a020302dc80c0209028080c0b4608008240a020302d000c0279028080c0b4003008700a020302d 15)
def Znk : List Nat := [2991,14579972,2791,2728,3006,292,2251,1089,256,2468,1113,911,3429,908,3994372,2793]
set_option maxHeartbeats 0 in
lemma Znl : Zd Zg Zfb := capStepP Znk (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 325 (unW 0x11e03010144060605f0034015f0010a2f9621ef0303b026f0db0001ff0060686f067f00304350001ff30011e0300f7621ef55060690f0050490f00c4fc4f100a3fa3f090f30cc90f70686f003c23df6621ef415f15f0071c4f301d1f1e10646d1f1d1f74141031c4f33a0f17121ef5a13fa0001ff063611bc3133b40001ff34341091c4f5018cf5936f11550656d1f1d1f51b0f51018cf0e10413010176f18cf110617d74113090f390f31a3f34582f82f1440636385df3a3f300304070e19cf301e1074f4174019cf07073070a2f091f6367f437a0f376374477190f73090f71786f70677407302cf355121f35bd4121ef54065621f521f5121ef50021f4 32))) (by decide +kernel)
def Zfc : List Zi := Zl Ze 512 8 (unB 67 0x40805010400c767008100a0210818ec803008100a02039d90020402808200648a00c0204028080e9140180408050101d948000183802050102d0060e008240a0205a00c1c0102014040b40000c140102818168030500412050302d0000304004040605a00c1001048080c0b40003c0205010181680f018040a020302d 15)
def Znm : List Nat := [2991,14579972,2291,2698,908,256,1048,2799,2208,3364,357,3518,1171,926,13517254,3994372]
set_option maxHeartbeats 0 in
lemma Znn : Zd Zg Zfc := capStepP Znm (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 368 (unW 0x95f21721ef6d00fca5df00f00f6da90f0d43df6d00f500f85f006d00f2721ef000f76f027d0090f95f031721ef00fb121ef5527fb4f85f50e0b4f0020721ef6d92f6da90f07bf92f585f00f621ef92f092f0e090f0030721ef5585f50e0f621ef0017dabcdf95fa0fe621ef517d7bfdf7bfdf85f797df797df7d9521ef7d13f15797df797dfd621ef85f7d047f47f0d621ef85f8c30f73b51f91f102ff4f02f5af7afbad02f144cf45f42b7c6f4a14d6f740e142f41741185f30f0e4742b72b498f147a4f408f4742b1e414485f7cf1141430f1c621ef3fcdf181f1064f1ad42e141046590e164f0e51e130f169f1b0f2e1b0f1741176f11751e1470e176f176f14530f69f411b0f41776f51330e133b30b0001ff1e130f11bc152edf156edf1169f1bc1343940001ff45e137372e130f752edf156edf1bc4169f441001100a0e130030f0101074f069f074f1041130e01019cfb621ef11e01051f0091df1030f30f6030f30f0e069f304040 46))) (by decide +kernel)
def Zfd : List Zi := Zl Ze 512 8 (unB 69 0xc1001020401a1880060102014200d0c40030400408023e06200182002040104831000c0209028080cad40060104814040756a003008100a0203ab50018040805010792a800c0204028080e9540060102014040765be0a008100a020315d315804080501018ae800c0204028083e5740060a008100a072ba003008100a020395d 15)
def Zno : List Nat := [292,3258,13516996,14641412,3006,2208,2991,2291,3994372,1171,2763,268,908,1024,1438,906]
set_option maxHeartbeats 0 in
lemma Znp : Zd Zg Zfd := capStepP Zno (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 164 (unW 0xd721efe621efbcfbcf4aadf00f3c721ef1221efbcf4aadf00fbcf3b721efe621efbcfa0fb721efa8f1221efbcfbd3a0f0fd7a721ef7721ef05fd30f07bf5069f50e09721ef07fd7a721ef7721ef55fd30f700e59721ef00fd08721ef7721ef803df6721ef05fd50e0f621ef003721efa8f1721ef5fd59ecdf0e02321ef003721efa8f1721ef5fd5002321ef0abcdf5721efa0fe621ef053bedf5a05797df007eadf0e0797df767dfd3fa3721ef37edf37edf6d45fd3f3721efa8f1721ef6d6d27f757df7bf6d0552321ef757df8c5c1df36f27f3721ef5a8f1721ef1e54721ef103721efa8f1721ef0527f05002321ef00 31))) (by decide +kernel)
def Zfe : List Zi := Zl Ze 512 8 (unB 64 0x2304004080206862d7040040802068620304004080206862030089c08020686203040045c020686203008103802068620300810600206862030081226020686203009800a020686203230100a02068620f008100a020686223008100a0206862d7008100a020686203008100a020686203008b80a0206862 15)
def Znq : List Nat := [1438,3365,2762,15948036,257,268,3511,3006,292,10385668,2991,2277,7926532,3518,906]
set_option maxHeartbeats 0 in
lemma Znr : Zd Zg Zfe := capStepP Znq (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 17 (unW 0x630df5e3840001ff3345fcd330f1df9021ef3342f4e3 3))) (by decide +kernel)
def Zff : List Zi := Zl Ze 512 8 (unB 62 0x180408300106200460102014041883098040805010620c024102014041880018045c05010620c100102008201883040280204068620c1401020141a188304004c002068620c1046020081a18a601804080206862640601020081a1883320040802068620cfa01020081a188f04004080206862 15)
def Zns : List Nat := [3518,292,3365,257,15948036,2991,2273,3006,10385668,268,1171,3994372,2277,2698,909,1088]
set_option maxHeartbeats 0 in
lemma Znt : Zd Zg Zff := capStepP Zns (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 49 (unW 0xe3a3ffd721f0e3730df2e3fd37c1dfca5df00f1e36b0df335441dfa3f2e3fd721f1e300f3e40df8c1dfc5fd40df75f36f7740001ff32f1dfa21df378edf2f1df3e3 9))) (by decide +kernel)
def Zfg : List Zi := Zl Ze 512 8 (unB 67 0x18f40204028080c074018040805011b80e803008100a024901d0000304004083c40400c100102008788080000c100a008103100304028020402862000260180408020c40001e0800810041880008c1001020083100304028020401062006080980408020c400c10010b01004188018200241020083100001820022e01062 15)
def Znu : List Nat := [3518,2243,3006,10385668,2208,321,292,3251,333,7926532,911,909,2799,3365,14899460,906]
set_option maxHeartbeats 0 in
lemma Znv : Zd Zg Zfg := capStepP Znu (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 148 (unW 0x300f590fe721ef106df7d1aadf90f210dfb90001ff7d43c4f05f537dfd00fb121ef5527fb4f90f7d5af7d05090f590fd1f3dd1f5c8f450503c4f05f28f010df337d15f8c8c15f05f7d5af7d28f0010df53072f72f05fb3fb3fd1f72fc6f4372f72fb3f33a0f0e3ac1df3e3a150df9c1df7c5f05f2e7050df7c5ffd3a0f1e39c1df0e39021ef9021ef305f370e3830df1e305f0e300f00f38c1dfca5df33810001ffc5f800001ff3bd7d9f25f541df05f33a0f321f70e3 23))) (by decide +kernel)
def Zfh : List Zi := Zl Ze 512 8 (unB 61 0xc56010201424078001020880a1203c30400412020901e18201c04010480f0c6e010200824079e0800810041203db0400408020901e18200204010480f0c80010200824078608008b8041203c30081060020901e18200204080480f0c1001020092c07863f008100a0603c32a80408050301e 15)
def Znw : List Nat := [1438,292,321,3006,15948036,2991,2208,333,3994372,3251,3258,2212,14641412,3365,3447,2989]
set_option maxHeartbeats 0 in
lemma Znx : Zd Zg Zfh := capStepP Znw (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 45 (unW 0xf89d3c4f88cdf37dcacdf5f0001ffb4f09dd1f585f72f55261df3fe1df3ef0df3fe1df787df7cadf323f1e300f3abfdf690df463dfd1fbcfee1dfc90df463df106dfbcfde1df 9))) (by decide +kernel)
def Zfi : List Zi := Zl Ze 512 8 (unB 61 0xc022e028081a07860800810200d03c3008100a100681e18040805013640f0c8001020092e07860102014049703c30400408023e01e184c0805010840f6c0204028084207860102014402103c3008100a206c01e18041205082280f0c100a0081024079e0a008100a1203c31280408050901e 15)
def Zny : List Nat := [1113,911,257,292,15948036,3365,3518,3251,3994372,3006,2209,2212,14641412,3005,940,269]
set_option maxHeartbeats 0 in
lemma Znz : Zd Zg Zfi := capStepP Zny (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 37 (unW 0x1339d9d09d013b3f01b3fcd23f0303003461df81edf8aadfa3f1cafd1fcaf450dfcd1df8a0001ff88 6))) (by decide +kernel)
def Zfj : List Zi := Zl Ze 512 8 (unB 62 0x30403808020681e980601020081a07990180408020681e0c6e01020081a078f0400408020681e8c1001020081a07830400408020681e0c1001170081a07830081060020681e0c0204168081a0783008240a020681e0c1c04028081a078f008100a020681e8c0204028081a0783008100a020681e 15)
def ZnA : List Nat := [1438,3365,292,257,15948036,3511,3389,3006,10385668,2212,2991,2698,3994372,2279,387,1155]
set_option maxHeartbeats 0 in
lemma ZnB : Zd Zg Zfj := capStepP ZnA (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 26 (unW 0xff0df33f1df2e3a30df4e3561df3145f6aafc3f11f1df01375f33016 4))) (by decide +kernel)
def Zfk : List Zi := Zl Ze 512 8 (unB 63 0xc100a0081020078184c0204028400f030400412020801e060807010041003c3c1001020082007a88200204010400f082200408020801e0608008b8041003c0c0204180082007878041205010400f50008100a020801e100102068041003c0c100a008101a07818280204028340f030400412020681e 15)
def ZnC : List Nat := [1113,256,2991,292,15948036,3365,3518,3006,3994372,1431,2279,14641412,420,269,258,2209]
set_option maxHeartbeats 0 in
lemma ZnD : Zd Zg Zfk := capStepP ZnC (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 39 (unW 0xf10001ffc5f8b0df9d84aadf9d861df4f1df30f001df7aedf4f1df7aedfe621ef7aedf38adf7cadf3761dfd1f30f37cadf7cadf3650dfdd1dfc5f7550df836f15661df33f1df3 9))) (by decide +kernel)
def Zfl : List Zi := Zl Ze 512 8 (unB 60 0xf008240a021481e3008240a021481e1020148e021481e10201434021481e00182002042b01e00180412052b01e30700408052b01e00182002041001e00180412051001e31400408051001e30700408051001e30082408051001e0008100a1a1001e30400408021001e3008240a021001e 15)
def ZnE : List Nat := [292,256,3389,3365,2991,2989,15948036,2811,3994372,2799,3258,1171,10385668,2209,926,268]
set_option maxHeartbeats 0 in
lemma ZnF : Zd Zg Zfl := capStepP ZnE (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 105 (unW 0xa00f30fa00f130fbd00f7cadf372fbd00f7cadf372f05f305f305f9d4bccdf0e31ce0001ff43bcadfbcadf3bcadf9d4bcadf7cf4013201dfbccdf31bccdf306df43bedf2e39dee0001ff1e31a310001ff335339d460001ff330f5f1df0130806df72f101df03131edf306df5f1df797df510001ff0330f3fccdf30ce0001ff7cadf357cadf585f33a61df556 18))) (by decide +kernel)
def Zfm : List Zi := Zl Ze 512 8 (unB 62 0x1b0700408050101e0c7a01020140407432e80408050101d0c022a0201404079b0082408050101e0002046d0140407800082444050101e380204110140407a5008100a1a0101e0c1001020bc0407830400408490101e000608008107807830400408021e01e3c1001020085207830400408021481e 15)
def ZnG : List Nat := [1438,257,911,292,15948036,2989,3006,3251,268,2799,2763,3994372,1088,2208,14641412,3192]
set_option maxHeartbeats 0 in
lemma ZnH : Zd Zg Zfm := capStepP ZnG (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 137 (unW 0x23f401dfc3f35d1f55feaf40d0490f440d02d4300fb121ef440b4590f3d8c4f721ef0d01f721ef0e10d02d139d9d40b4576f18cf05f3dfc1df4a50001ff001623fad1f30f334b4f9d0c3f3ee0001ff436bf35b4f9d5d1f4d1fcaf5301dfc3f35d1f55f47cadf39bf9d9dbd00f7abdfa8f3a0fbd1a8f38f3a0f33a0f3338f39dbd1df38f1e313338f338f300f9d426df00f9d138f 19))) (by decide +kernel)
def Zfn : List Zi := Zl Ze 512 8 (unB 62 0x4580412050101e003601048140407831280412050101e0c26010481404078001804ce050101e0c260e0201404079b1400408050101e01b801020140407833180408050101ec826010201404078f0980408050101e6c2601020140407830980408050101e0db601020140407835500408050101e 15)
def ZnI : List Nat := [257,292,3518,3006,2991,2209,15948036,269,3994372,909,2763,2799,1171,1088,10385668,2291]
set_option maxHeartbeats 0 in
lemma ZnJ : Zd Zg Zfn := capStepP ZnI (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 111 (unW 0xa411fd130f1023f32d371df33fd35ca5df00f56f1df0571df100f130feb0df471df311bd6bafdb1df72e3fd721f30f55f7310e3830001ff501df61bd55f7f1df787df23f806dfca5df72f3fdb4f4427dfb4f372f3b8f00c07df16b20dfa38bd3a011bd323fa035bd5d40001ff011bd601172fce0df011bd 15))) (by decide +kernel)
def Zfo : List Zi := Zl Ze 512 8 (unB 61 0xc1025008100407860815804080203d90184c02040101e18202601020080f0c100e0b0100407860800928080203c30400454040101e000c100e170080f001001020880407800300824600203c00183808300101e184c0204168080f019001048140407808d008240a0203c04600412050101e 15)
def ZnK : List Nat := [292,3258,257,3006,2279,15948036,2208,2991,268,3994372,2763,909,1088,1431,14641412,3364]
set_option maxHeartbeats 0 in
lemma ZnL : Zd Zg Zfo := capStepP ZnK (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 104 (unW 0x100f172fa0f00f1a3730001ff3bd13950001ff360001ff25f400f27f5c0001ff313801df7a0f3117aedf3cf0001ff13a3f33a0f34b4fb4f0e3600001ff411fd130f45f133aafaafa3ffd17aedf8f1df133fb0dfbd383dfa40e130fc3f1c3f0a40e130fd1f1d1f023f3971df73fd739bf35fd5d1f7d1f0 15))) (by decide +kernel)
def Zfp : List Zi := Zl Ze 512 8 (unB 60 0x30402802041781ef0500408051781e31580408051781e00180408053681d00782002090101e00190002090101e00180508090101e001820029e0101e00182002670101e0078201c040101e0019001c040101e3040281c040101e01182002040101e00d82002040101e05702002040101e 15)
def ZnM : List Nat := [1438,2763,257,292,3006,2469,15948036,2991,2799,268,3994372,1171,3365,2729,14641412,909]
set_option maxHeartbeats 0 in
lemma ZnN : Zd Zg Zfp := capStepP ZnM (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 172 (unW 0xa50dfa8fbded1dfc5f950dfabd8c3fd6f15f4aadf00f80d0c4f415f008adf04010df00d003b37d00a16df000b90b54515f050b0008adf5d1f8c56cf4050400001ff43130f3df0001ff13400001ff41c4f17d15ffd130f3df0001ff13400001ff41a0f17d83fdf3130ffb0001ff133240001ff71a0f15f3130f3cb0001ff13540001ff733a0f15f15f321f730f339f1df7313b01df7331133a130821ef0821efc4f7d15ffd17aedf787dfcf1df13850dfa01dfc5f4b30df2e3a1e323f2e3cd1df1e3a0f15f3340e3 25))) (by decide +kernel)
def Zfq : List Zi := Zl Ze 512 8 (unB 60 0x2a02802040281e00d82802040281e31b82802040281e32802802040281e001b7802040281e0018fc02040281e001b7402040281e00195402040281e30504c02040281e309804081c0281e001804128e0281ef05004082d0281ef0500408052381e30402802040d01ef0500408050d01e 15)
def ZnO : List Nat := [3518,911,256,2469,292,3994372,2291,3005,3251,268,2763,2799,2729,7926532,14641412,3192]
set_option maxHeartbeats 0 in
lemma ZnP : Zd Zg Zfq := capStepP ZnO (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 117 (unW 0x21ef8560df58876fed1df316df50021ef8460df58876fcd1df316df53b90f1c40001ff19da2f13d49d436f41703df4790df889d836f8c2f3b8189d1df3d49d436f47d41703df4d90df889d836f87d853b81316df8d1dfd10001ffa8bd152c0df4d0001ffbdbd381df4b721ef5136f7d9d17d1caf103b90f89cdf383dfa9da2f717dfaa2f9dc5f7abdf0b0001ff9da2f7abdf 19))) (by decide +kernel)
def Zfr : List Zi := Zl Ze 512 8 (unB 63 0x6080503808079300c100a008100f190182014010201ea20304028020403c0c6e0805004080781820880a008100f030402856010201e06080504c020403c0c100a008105a078003c1401048140f0f0182802090281e320305004120503c0c100a008240a078000d1e01048140f03040281c040281e 15)
def ZnQ : List Nat := [1438,2763,7926532,2279,2208,292,3005,257,2991,10385668,268,909,3130,1107,2803,920]
set_option maxHeartbeats 0 in
lemma ZnR : Zd Zg Zfr := capStepP ZnQ (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 97 (unW 0xaa70dfd01df77a3f1172edf7ff1df17870dfa2fb5f179c1df770df1a2fad1dffd93b38adf72edf3b90f1383dfaa2fb4fa00fc20001ff4c0dfbdfd1df73b90f1383df707df1821ef1821efd60df4881df41130f171821efc60df781dfc3f30f30fb60dfe20001ff8d1df76ffda2f59a60df700001ff75ef1df7f90df5481df41c4f17d7d130f15960dfc01df5306dfef1df707df 19))) (by decide +kernel)
def Zfs : List Zi := Zl Ze 512 8 (unB 64 0x180408051007a030400408020807a030400408020687a03008100a020687a030400408020907a0304004080206b8203008100a0206b8203040042c04011ae03040045404011ae03008a80805011ae03098040805010d298008104405010d2030081060650137e00018040805011b9000182014010481e 15)
def ZnS : List Nat := [1438,2991,2698,257,3429,15948036,357,2208,3006,3994372,1171,2799,268,908,14641477,1367]
set_option maxHeartbeats 0 in
lemma ZnT : Zd Zg Zfs := capStepP ZnS (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 111 (unW 0xc4f15f15f0037dfd080d1f39ecdf81edf00f6bfbd33bd016bd3bd33bd336260001ff21f25fa33e41df0e38c0df02655fd43df65f7d21fccf0d0c4f415f090f0400d003b37d00fd000b95427f505085f057d2e1df540521f055c70df4a00001ff41c5f15f7185f30f7ff1df17 14))) (by decide +kernel)
def Zft : List Zi := Zl Ze 512 8 (unB 58 0x309804080501076c1001020081a1db008100a0206876c260402808421db04004080209076c0204028080d147042242c040107ac100125010041eb0400454040107a0ea0102014041e80d80408050107acc60102014041eb0980408050107ac022a02014041eb0400408490107a 15)
def ZnU : List Nat := [1438,911,256,2208,292,3006,15948036,3251,3994372,3364,2763,2988,14641477,2799,1048,1089]
set_option maxHeartbeats 0 in
lemma ZnV : Zd Zg Zft := capStepP ZnU (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 96 (unW 0xd50001ff095f95f36dbdbd33bd036cd36fbdbd3015f90f95f036d6d56d7abdf90f2821efd43df72f06d50e06d0b30001ffabf25f481edf6bf9d151df31323f0e0305b3fd1f59ecdf023f0095f305b3fd1f59ecdf0540df00c07df169c0df095f95f11bd6051df0016a8f3 14))) (by decide +kernel)
def Zfu : List Zi := Zl Ze 512 8 (unB 64 0x30400408020907e0304028020401076190184c020401076030404c02040107603098044e04010760309804081c01076030980408610107603099180805010760019004080501076000d804080501076034980408050107632098040805010760f098040805010761b09804080501076c109804080501076 15)
def ZnW : List Nat := [1438,1107,257,292,2991,2729,15948036,3006,268,10385668,3251,2698,2733,7926532,3193,3105]
set_option maxHeartbeats 0 in
lemma ZnX : Zd Zg Zfu := capStepP ZnW (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 70 (unW 0x3a0f920001ff21fc5f7a00a3a0a3fa321f21fa33787df420001ffb21df03787df4cf0030000f303323f007d03000f50b3f055b6f806dfa3f82fd20dfa3f721efa0323fa03bc0df03 9))) (by decide +kernel)
def Zfv : List Zi := Zl Ze 512 8 (unB 58 0x304004084206856c0204029081a15b318040805012f2c100a07010041fb040ac02040107ec101300810041f82a00408050107e0360102014041fb0980408050107ec1001020bc041fb0400408020807ec100a008101a1fb0500408050687ec1001020081a1fb008100a020687e 15)
def ZnY : List Nat := [1438,911,257,357,3447,15948036,3006,2208,3251,10385668,333,2763,3994372,2799,1025,3193]
set_option maxHeartbeats 0 in
lemma ZnZ : Zd Zg Zfv := capStepP ZnY (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 66 (unW 0x65fbd92fccf65fbdccf640001ff00c07df3080dfbafc5f1a0f0e9da3323f0e36dca5dfb3fd1f023f0e36dca5dfb3fd1f06d0001ff316a8f3a0f00f9da0f6bf9dabdc5f76cfbd36f5bd338f3bd316 10))) (by decide +kernel)
def Zfw : List Zi := Zl Ze 512 8 (unB 62 0x3040053204010569806013a010041583098040805010560c025302014041583009040805010560c022a0201404158304004082f010560c1001021240415a6018040842010563c100102108041583040045c42010560c022e029080415830400408e1010560c100a008101a158305004080506856 15)
def Zoa : List Nat := [292,3518,2991,257,3429,14641477,3187,3994372,2209,3006,15948036,908,268,1171,2698,906]
set_option maxHeartbeats 0 in
lemma Zob : Zd Zg Zfw := capStepP Zoa (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 51 (unW 0xa8f86f02edf95edfc43df610001ff02bd6c2f92f92f26f6251df0026a8f2a0f5ba8f2fd86f02edfccf426dfccf21f38fccf7d21f92fccf86f2a0fabdc5f76d0001ffbd36f5b5 9))) (by decide +kernel)
def Zfx : List Zi := Zl Ze 512 8 (unB 62 0x3040280204011ca0c10010b0100472830980408050130a0c10010b010841583040042c74010560c100a1c0100415830438802040105698060a008100415830404c02040105698063800810041583040062a04010569806010b01004158304004a604010560c10012081004158304004540401056 15)
def Zoc : List Nat := [292,3518,2991,257,3429,14641477,3447,3994372,2988,3006,15948036,268,2209,906,2699,3495]
set_option maxHeartbeats 0 in
lemma Zod : Zd Zg Zfx := capStepP Zoc (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 53 (unW 0x780dfc5f37ed0001ff25f3420001ff036c521ef125f5abdf531df38f325fc43df3b3c5f52edfd43df7ccf380df0c5f09c1df520001ff2386f86fd43df38fa7f025f3c2f92f92f72f26f3351df223 10))) (by decide +kernel)
def Zfy : List Zi := Zl Ze 512 8 (unB 62 0x304004c0020681a0c100e020081a06830411808020681a0c0209028081a0683009800a020681a0c1c04028081a0683230100a020681a64060102009c60683008100a028b819640613020084206b2098100a021081a6c2604028084206800180408028b0190c1001048082406830403808020901a 15)
def Zoe : List Nat := [1438,3364,256,2698,3511,15948036,3193,357,926,2728,3994372,911,1367,2799,2212,14641477]
set_option maxHeartbeats 0 in
lemma Zof : Zd Zg Zfy := capStepP Zoe (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 91 (unW 0xbb1df352edf3660001ff33e10001ff03450001ff01106df6e40001ff33106df6aafc3f155fcd03636f0a2f347d90f4821ef95f320df47d43821ef47d07d085f40fb3f4cde9ddf7af7af36f23fcdcb5df1e090f2e00b0542e0fd0001ff3e085f0040f2e00b00b3f0cf0001ff352edf3111df3b3f 15))) (by decide +kernel)
def Zfz : List Zi := Zl Ze 512 8 (unB 63 0xc1001048082006818201c04010400d0f008240a020801a7a01020140410033740204028082006408100a028c0400ca60182802040681a320305004080d0348c100a008101a06918280204028340d030400408420681a060102014840d0340c1001021941a06818040805328340d030400412020681a 15)
def Zog : List Nat := [3518,2991,256,292,3429,1367,15948036,2208,5058722,2799,3006,1171,3193,3994372,940,1024]
set_option maxHeartbeats 0 in
lemma Zoh : Zd Zg Zfz := capStepP Zog (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 109 (unW 0xef0001ff9d30f300001ff7821ef463df9d7aedf920001ff9d30f4495f003f4256d6821ef42721ef2d4805f286f40f485f0e403d4258cf6d88e1df4805f286f40f4bccdf9b520df6d8a3f0a3f5842886f7cf85fb80df8221ef95f9c1dfa28f95f93021ef980df8221efbd95f8b5df8c1df3021ef880df5821ef95fbdcb5df35fdf8b0001ff8221efbd35edfccf28fbd35edfccf8221efbd35fdfccf28fbd75fdfccff81dfbd33 21))) (by decide +kernel)
def ZfA : List Zi := Zl Ze 512 8 (unB 62 0x3f008100a1a0101a0c10010238404068304004091b0101a0c10010239004068304004086d010190c100a00810780683040fc02041e01a0c10010b0107806830400634041e01a3c020902808520683008240a021481a0c10010b0104006800180412051001a0c02090280840068300c640a021001a 15)
def Zoi : List Nat := [2991,1438,256,3429,292,15948036,3453,2799,3006,3994372,2728,2178,14641477,3447,1171,908]
set_option maxHeartbeats 0 in
lemma Zoj : Zd Zg ZfA := capStepP Zoi (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 109 (unW 0x990df95f7cadf2036fa7f86fa0f2038f95f286fa0f22a0f05f244f5f244092f92f492f26d92f492f85f2492f5d1df4308f095f95fc5f37890df095f95fc5f3ac1df83f0a9edf25f3920001ff0a9edf25f3a00f30fdd0001ff00f030f420001ff35edfe9edf25f3a520001ff0c4f095f037dfd0cd0001ff82f86f30f03069f3b50001ff00367b1df35edf03 18))) (by decide +kernel)
def ZfB : List Zi := Zl Ze 512 8 (unB 64 0x3140f4080501019038e80408050101a1b0700408050101a038e004080501019230090408050101a6c008a808050101a0300b9408050101a031e8059a0501019000082444050101a130081044050101a980081044050101a380081044050101a0e0081044050101a25008100a9a0101a25008100a7e0101a 15)
def Zok : List Nat := [3518,256,1431,2178,15948036,1367,2988,2991,2799,333,3006,1089,3994372,357,14641477,2763]
set_option maxHeartbeats 0 in
lemma Zol : Zd Zg ZfB := capStepP Zok (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 134 (unW 0xe0806df0e0abcdf806df4582f806df6d72f72f7d946dfb3f4b00001ff082f36f682f23f511dfc3f36d70f555f202edf02edf244200e2fd456d7db3f4c30df841df82fca3df3230df83f0282f25f3a51df0025e04d0001ff400fd0e406d7d0b3f42cf433fd5b4f9d04530f505bd0df0e236f57d1df95f567df56fdf255f95f567df256fdf2787df411dfc3f3555f8cc3f7cadf292f9d00f9d3c1df2200f00fbd00f65f00f 21))) (by decide +kernel)
def ZfC : List Zi := Zl Ze 512 8 (unB 63 0x640601150100406b6020022a020080d0304005ca040101a64130081038020346c26010207004068184c02042e0080d031c004085c0101a0613008105a020340118010481404068006c0209028080d031280412050101a0613008240a02034000601338140406818947004028080d030983808050101a 15)
def Zom : List Nat := [3518,292,256,2991,3006,2208,15948036,2279,3429,3994372,333,2212,3511,908,14641477,2251]
set_option maxHeartbeats 0 in
lemma Zon : Zd Zg ZfC := capStepP Zom (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 106 (unW 0x751df3330dfc2f03b51df0072fe20dfa30121efa5a36d2787df2e0df383df23f0a707dfd737dfd05fd007bf5069f523f0fb3d07d37dfd05ca5df00f005069f5a91df000f130fd1f0e0dfa50001ff01160fb1df73c4f0e37d3fd721f30f73e9f31eadf3695f00f6d787df740001ff611dfc3f6170f55f 15))) (by decide +kernel)
def ZfD : List Zi := Zl Ze 512 8 (unB 63 0x6c100a008100406818207e01020080d030415402040101a64080980408020348c10130081004068d8202601020080d03040f4020401019d808008580802035d410010b0100406918200216020080d1b040042c040101a060800c7808020340c1001730100406918200241020080d260180454040101a 15)
def Zoo : List Nat := [3255,292,256,3518,2728,14899460,3002,333,2799,10385668,1363,3108,2698,911,2476,3994372]
set_option maxHeartbeats 0 in
lemma Zop : Zd Zg ZfD := capStepP Zoo (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 77 (unW 0x23fe80df8b5df3cd1dfa90df035edf0c5f3bd1dfe90df0a0f75edf36fb3fad1dff20df8e0df3f30dfa0bd35edf323f6e0df031e202290f24400e485f28821ef034430dfa323fc31df3e30dfa323f83f303f0e03341df0fdb3fd30dfa7f82f3851df7eadf3 13))) (by decide +kernel)
def ZfE : List Zi := Zl Ze 512 8 (unB 63 0x60e04a400a02818201c090201405000180412a60280a060e008240a1a014000601048154a0281838020902808210001838120501086060e008240a0209464060a008240a068000c1001338080d00018207a04010190003041740802032c8100a008100406aa0201401020080d230402802040101a 15)
def Zoq : List Nat := [911,268,2763,256,908,3994372,3518,292,2803,2799,2208,15948036,3429,3251,3002,1107]
set_option maxHeartbeats 0 in
lemma Zor : Zd Zg ZfE := capStepP Zoq (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 219 (unW 0xaafaafb20001ff47afdf55f117d55fbf1df13155f11c11dfa93f655f787df31360001ff41c1df517d7dcaf67d115fd017d11b11dfaa2f3caf3b4fc50001ff76c1df007d7d070385dfcafcaf0660057d21f00a11dfd20001ffcaf4d0001ff00fcaf1aafaaf820001ff47d8fadf0e18f1df31911df030001ffe4fbd8c07f1df290df130001ffda0001ff76fa2f5463df98bf733a0f321f7cafe9f37d43df31eadf3202201e2090f022042d00b7f0e24427f40090f002203d43df0e0c9f3202f721ef01e20813df813dff721ef02201100b7f0e2441813df0005f002201953df0e01d1df1f10001ff190df8221efc5f3fd1df23f090df28f36f3ed1df130001fff80df8221ef8b5df3dd1df 34))) (by decide +kernel)
def ZfF : List Zi := Zl Ze 512 8 (unB 63 0x18281c01048160000018201c090140006080700412028000c100e048100500018201c090280a000f07004120501588060e008240a028780c1c010481405190183802090280a06370700412050140c100e008240a028000d4e01048140500018388a090280a 13)
def Zos : List Nat := [3251,2208,292,2991,906,3994372,268,2291,2763,909,15948036,256,2791,911,3364,1088]
set_option maxHeartbeats 0 in
lemma Zot : Zd Zg ZfF := capStepP Zos (by decide +kernel) Zp (Zk 43 469 0 (Zb Zh 164 (unW 0x490df4921df7730001ff41e15a1ef1dfa721df3ba30001ff0e373bc737351f7473a326fff1df4744621df7730001ff473d3117140e1ff1df141521df72b1df493f93f7786df71313140e141a321df42f630001ff363655f370e3395df703798fdaf3fe1df221df7230001ff4110df1df131e1130df121dfea1df38cdf3021dfda1dfc3f3f11df730001ff71fda2f035f1dfe11dfba1df90f1385df3d11dfc20001ff637715d0001ff1221ef1221efa41610a0f1c4f0e1aafaafc20001ff41cf1df130e1 25))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxR : List Zi := (((((ZhW ++ (ZhX ++ ZhY)) ++ (ZhZ ++ (Zia ++ Zib))) ++ ((Zic ++ (Zid ++ Zie)) ++ ((Zif ++ ZeO) ++ (ZeP ++ ZeQ)))) ++ (((ZeR ++ (ZeS ++ ZeT)) ++ ((ZeU ++ ZeV) ++ (ZeW ++ ZeX))) ++ ((ZeY ++ (ZeZ ++ Zfa)) ++ ((Zfb ++ Zfc) ++ (Zfd ++ Zfe))))) ++ ((((Zff ++ (Zfg ++ Zfh)) ++ (Zfi ++ (Zfj ++ Zfk))) ++ ((Zfl ++ (Zfm ++ Zfn)) ++ ((Zfo ++ Zfp) ++ (Zfq ++ Zfr)))) ++ (((Zfs ++ (Zft ++ Zfu)) ++ ((Zfv ++ Zfw) ++ (Zfx ++ Zfy))) ++ ((Zfz ++ (ZfA ++ ZfB)) ++ ((ZfC ++ ZfD) ++ (ZfE ++ ZfF))))))
set_option maxRecDepth 16384 in
lemma Zt : Zd Zg ZxR := (Za (Za (Za (Za (Za Zrw (Za Zry ZrA)) (Za ZrC (Za ZrE ZrG))) (Za (Za ZrI (Za ZrK ZrM)) (Za (Za ZrO ZmL) (Za ZmN ZmP)))) (Za (Za (Za ZmR (Za ZmT ZmV)) (Za (Za ZmX ZmZ) (Za Znb Znd))) (Za (Za Znf (Za Znh Znj)) (Za (Za Znl Znn) (Za Znp Znr))))) (Za (Za (Za (Za Znt (Za Znv Znx)) (Za Znz (Za ZnB ZnD))) (Za (Za ZnF (Za ZnH ZnJ)) (Za (Za ZnL ZnN) (Za ZnP ZnR)))) (Za (Za (Za ZnT (Za ZnV ZnX)) (Za (Za ZnZ Zob) (Za Zod Zof))) (Za (Za Zoh (Za Zoj Zol)) (Za (Za Zon Zop) (Za Zor Zot))))))
def Zig : List Zi := Zl Ze 512 9 (unB 67 0x18280204028180e0c7008100a020301c18803008100a020313d006010201404068fa00c1001020080c3971400408050101872801020140410030e5c02040280842061cb804080501018983940180408050101c72e01020140406038e5006080081004061f38280204028080c3e4008100a02080187c803008100a02038f9 15)
def ZrP : List Nat := [2279,3388,5058722,12514052,3006,3251,2728,256,911,1024,7692742,2763,1113,2291,3258,1107]
set_option maxHeartbeats 0 in
lemma ZrQ : Zd Zg Zig := capStepP ZrP (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 705 (unW 0x510f910f131f14b4b14b10f5514c150e1b0f53e15e6f42f1510f8831ef8831ef54b50f57531ef7531ef151e16b4b10f14c510f910f131f143f1155152e150e195113c0001ff1515510f8831ef43f4b50f017531ef7531ef150e13e04b010f05c0c6f004c0e010f0549e05c000b010f0033f8831ef004b050f016f07531ef7531ef0e0116b3e110f850e14c11510f912831ef0e1556e10b110f50f10f958831ef2831ef10b1505dc50ffa31ef17531ef7531ef0e120220ab2004c22044b4bf6f00a0e24f6f441e0228bfdf030e0b30df32022062fc8f220050f02bd31efbd31ef22e06bc7ffd31efed31ef04c4c004d8f4c4547d31ef03c3c089f40050f50f0813df4050f0bbfbbf044b03d204c0054ff6df50258f0e30df8440220052e0ed0bed505b6f40010f008b058b952f52f8b0037fdf37fdf47d31ef4b320dff6f433f4c46d31ef000e402240497df4054437fdf50f48c0001ff44bbfbbf404b034c581f457df5d31ef5631ef3c053e02050550450f0bbfbbf0b92df5000d040044b00d003b304c0e0ede631ef0b90b5457b012f50058c5a30df40500b0230001ff40050f000b00b5482dfcd1df0b504b034cede631ef557b12f0e051e04fbdf0dd31ef003d5f30df051e0dd1df50f00bbfbbf00010df5020220ab20b731ef04c2201f6f1f6f00fb0e21f6f111e0228bfdf01ccfdf0e0330df150f02204bf1220b731ef0503df203cbd31ef3c0e03bec416ba731ef1010182014ce6f431fcd31efd631ef146f0a41ccfdf3d4150f0b540dcf1dcfa731ef55e6f3cbbf3c4cc03d204c004dc41c40dc20b1f844022004cafdf2e01c030df1ccc0cca409731ef008b00b41c05f2df8b52f52f3c000d010a731ef012b00d00fb304c0e01c1c91f8fb412b7b01c30038c1230df2b03050f0450001ff40a731ef000d0162df0b0d403cbd1df3c30 85))) (by decide +kernel)
def Zih : List Zi := Zl Ze 512 9 (unB 67 0x18044e04028080c0c700b3c08050101818e01021a80a0203031c02040286804060638040805178080c0c7008100a020801818e0102014041203031c0204028080c5806200c0204028083e0c7008100a020307c18e010201404061d03100003008100a0706200c1401020140e0c40180408050101c18803008100a0603831 15)
def ZrR : List Nat := [268,3995152,292,14641412,256,2763,7692742,911,2291,3258,2799,3251,3187,3453,2728,906]
set_option maxHeartbeats 0 in
lemma ZrS : Zd Zg Zih := capStepP ZrR (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 552 (unW 0x146c96c0e1e1f3931ef2931ef54fe8df1d7f4113b41bb43f4005bb40bb16f1146c96c1141145c5c5116f16f110b15110a4df350001ff415c31efbb43f143fe931efe931ef1bb4bb16f0e1bb03f85e4f14183bf45155154d450001ff55bb43fbb0b55dcbb16f58c6cc0f4e31ef591f11fdf2b0001ff11fdf14155ac01efac01ef556c4d81f81f158bf0e5bb43fbb05bbbb5bb16f58c854f42d8552b0001ff14155154d158bf55bb43fbb0055bb558450af58f3e31ef59eb81418552f850001ff9915bbbb543fbb0dcbb16f5c31ef5c31ef998c8f9f4eb1b56a8df2e31ef5fb8553bf1d7f4d7f14dd50001ff5515bb43fbb005bb5bbbb55156f6c16c1ecf1e31ef5731ef7c3c7cb0f52e11e56cbb6c43fbb0bb16f1558c8140e1853ba14159510b515595a4f1410e58bf0bb0f59bb543f4bb4150b5bb5e152e151b0f51951e1551e1bb43fbb5bb115119117c1177f0e31efc931efb0f5152f952f55a0001ff150e155bb43fbb0bb16f155aa1a0e1f5f5bf62fad1a5f1adb0f98f106f3b126fb0fb1f1c0b43ffb3b1f4f0ba54dfd531efa531ef10b53d9a4f81410b51e1850b55bf5a4ffb1419598f1c8f41559bb50b4bb4150b51e13d8140e185fb3b1410b5a90b5110b5110b53d59503f15d41559bb543f4bb4150b5bbae1330001ff54e1b0f8e1b0f1b0f5115f0001ff1b0f115591c543f0e15511b0f1dcd531ef16f1 64))) (by decide +kernel)
def Zii : List Zi := Zl Ze 512 9 (unB 76 0x3008100a020328900003008100a02900310000300858080503031000030400408020303100608050040802030310000f008100a020303101e03008100a020303106a03008100a020303103203008100a020303110e03008100a020303100608008100a020303101e0a008100a0203031c100a008100a02030310062b008100a020303100643008100a0203031 15)
def ZrT : List Nat := [911,3258,7692742,13517254,14641412,333,2763,3251,3006,292,256,3187,2291,906,1154,2793]
set_option maxHeartbeats 0 in
lemma ZrU : Zd Zg Zii := capStepP ZrT (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 494 (unW 0x4a31ef3e1852e15915b1e1556e1cb0001ff0b119bb55b11bb11505bb8e1852e159143f1e15516c5e108f0b1190b543f1e15051a531ef1e159143f11be7df1e1850e155fe8df4e1750001ff0b4e191c543f116f110b11550e12d13f11ab6e14a451f2d13731ef4e102f4e1b8ff30001ff11abb48c0001ff430001ff45d1bb11bb16f1e14a413f1ab1e102f3731ef1fb15d411760001ff41bb440ebb3e1875f2e14817831ef1e1475f6e137f540001ff118bb4ad1bb11fb04bb16f1e196f9931ef2e1858b90001ff158487e31ef2e1a818bbbb58bbbb48bb0bb16f1e1faf8931ef6e31ef14581cbf54443f11af13c3c156fccfdf150001ff4140b454bb43fbbbb40bb16f181849c9c1850b0001ff24edf5ebeb8543f8817c7c552f9b8f8830001ff80b85bbbb543fbb80bb16f881849c9c148550af19543f91552fe40001ff995c31ef5c31ef543f5c31ef05c31ef16f98916b2e1b5fadab13731ef115afba3731ef142d1a06f1e106f840001ff1bb03f00591fbb4c0001ffb40001ff04bb16f148114f5f17831ef11f5f41a50001ff41bb4bb4bbbb11551f14adab62f5f5fe40001ff54bb8814415853b0001ff51943f952f15250001ff99bbbb5943fbb9dcbb16f9842d8143f2e143fa7f5a4f10b0001ff43f1543f0e15631ef43f7b0001ff414145e31ef5e31ef16f1 62))) (by decide +kernel)
def Zij : List Zi := Zl Ze 512 9 (unB 76 0x6010201492020305d006010201404100305d006010201404120305d00003008100a020f05d00003008100a020385d00003008100a020328d00003008100a02032ad00003008100a02030510060e008100a020305100003008100a02038510060e008100a020385100003008100a020304500613008100a02030450060102014041203045c260102014041203045 15)
def ZrV : List Nat := [3518,292,256,3511,12382980,2728,3006,14641477,9457680,2799,2763,333,1107,1171,2291,2991]
set_option maxHeartbeats 0 in
lemma ZrW : Zd Zg Zij := capStepP ZrV (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 568 (unW 0x41f0054f041f2d0e0ad0041f041f1c553f0b31ef01c1c51c1c1004d00d5f550e05008441fcc5fb41fff6df9e31ef591c1c53ffa31ef91c081441f041f8052f9fa31ef1c91c05590fa31ef09041f0098f041f05be7df5b31ef0ffddf8e31ef52d0e0f5f0041f041f04dd5f50051e0503d812b41f112b185fba12b41f151c90b51553f0b31ef2b11c559503f15d2b155d5f52b595410b2b50b51e13d812b41f112b185fba12b41f151c90b51553f0b31ef2b11c559503f15d2b15595410b2b50b51e11e09c2e05c0a0e05c5c9c0e05409c01c4e007f0e05c000b0e033f1e0fa31ef3e06b006ca731ef6c4e020e0da31ef00a045b40cbf0dc0e06c0e00d01ef2e002f06c2e0a731ef6e02e189f112d54f3b12d0e19c12d3d1e11cfb37f0e6ca31ef614e6751f61170d50001ff0e166fb710631ef1189f83f73b11a0001ff9c110631ef1c1e6e3fca31ef0631ef166d6f13ba1a189f11b1fd6f3ba02f3b191f9c1b1f1c5af75f3b1a7b11cfbc50001ff0e6ca31ef63beaf2e673b6717fbc9f1e1651f770631ef7189fa5f7fb7c2f9c1c75f7360001ff770631ef7b1ce3fca31ef0631ef8a0001ff766b5f11a5f01b001b0a0064f54f013f09c0054f5d1b6af046f46ff5f42f0e05631ef01b004d0e0fbfb03da7f09e0001ff01b05d01ba40df1d0df0800001ffad02d03f91f6ba5f003dfb42fa5f03b3731ef02f9c62ff9f3731ef46f46fb7f0a3b3b04d2d8d0001ff03b0f40df3cf00a09cac2e31efd6fb1f0e0f5f0e05631ef4d51f0098f0e01b0054fac64f3731ef0b0df0 71))) (by decide +kernel)
def Zik : List Zi := Zl Ze 512 9 (unB 76 0x30500408050305d000030400408020305d006080085808020305d00003009cc0a020305d0000f008100a020305d01e03008100a020305d03203008100a020305d1a403008100a020305d00608008100a020305d00721008100a020305d01e010b0100a020305dc10010b0100a020305d00601250100a020305d00601022b00a020305d006010201434020305d 15)
def ZrX : List Nat := [911,1438,13517254,3429,14637316,2728,357,9724358,3006,2698,3251,256,3258,1154,3453,906]
set_option maxHeartbeats 0 in
lemma ZrY : Zd Zg Zik := capStepP ZrX (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 473 (unW 0x598e180e55e10b1dd4e19eb51bb10b1bb1ce31ef0b15eb50e12d06f11ab6e14a4fb6e102f4e1060001ff1abb4eaf850001ff41bb1bb5d3e1ab4a4b6f1e11c1c153f0b31ef1fb14cf411d5f4bb40ebb41154f8146c94118542fb90001ff145590b50e155151e151510b594b544b159c5e931ef12b14b5010110e01163f1e082e1041e0112e0460001ff10bb41bb1bb02f129f0e010163fbe31ef1016e01dd080813e080bbbb50bbbb4bbbb80e010041f41f1e013f24edf0f9f08080e07c7c010f00800b05bbbb5bbbb880e015e08c09090e010f094b31ef4b31ef550fe931ef90e0916b0e10106f51fab1ae31ef115a114fb0a02f1e1760001ffbb3cf0babf5bbbb3d5cf360001ff0410415b0e101113f015b010b151015b1445e31ef5e31ef1fc31ef441082e163f401c153f0b31ef11c0a7f411d5f41ebb40015fb1ab464f1c53f1c5560001ff5bb48814cc405a4f805919910f0599bbbb5bb04bbb909c2f620df05c2f140862f4550055054d50ebb50b05506c00c2ff11df01111ef01111ef0550ffedfffedf50f3f081f81f00500ebb505bbbb00 51))) (by decide +kernel)
def Zil : List Zi := Zl Ze 512 9 (unB 67 0x18280204028080c57401804080501018ec803008100a02032450060102014040691a00c0204028080d2240000c02050101816803008240a020302d0000300814040705a00c0209028080e0b40180408050101c16e01048100a020382d006010201404066a200c0204028080c5270094c080501018a4e0102014041003149 15)
def ZrZ : List Nat := [926,14637316,2799,2763,3169,911,256,908,6125454,292,1107,3251,3994372,2468,3193,2291]
set_option maxHeartbeats 0 in
lemma Zsa : Zd Zg Zil := capStepP ZrZ (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 591 (unW 0x8c3b54b4b04b6c31ef3631ef3631ef509531ef4c31efe6f31f2f31ef1f31ef546f46f3631ef0a554d3b2e55831ef46f7531ef1e06c004b0c0f6c31ef0e02004c31ef0e0a05a01f003631ef0e06c2e04d0e0a7e05831ef0e0bbf3e06c1e0c0f0f31ef0e02003c31ef0e0a0599f005c0e06c2e04d0e0d91df7e02c31ef1e0bbf001010014b0e00d31ef10e0ac01ef046f946f116f0e146f046f5fe31ef1e011e046f0ec31ef0bec31ef1050e1050016f07531ef7531ef10120206c044b0200221e0ed16f0b2ac01ef54ffedf502fe31ef006c0051e0ac01ef00b5202513df0e2020016f0bbfbbf202a3b1dafc9f02f03f106f760001ffa4fb1f1ad7bf9fdbf662b2e639f0e64c0001ffacfb1f1eb0001ffc30001ff112b66aa5f164f454f7ad4115dc9fdaf91f142f43b74760001ffb90001ff411e2b47b79fdbf662b8e639f0e674417450001ff4112b66a62ff4fc8fabfa4fc6f660001ff3cf950001fff5f8afa5fa4f7b330001ffdbf66da0001ff2e6eafabf0a0001ff29fb7f060001ff0e2b6aa7f4b5f498f775f403f462fabfb7f83f413f43b74950001ffb6f44c6f43b447b330001ffdbf666cf2e670e475bf40e2b6ac9f151f2b2b1f5f12b15dabf8af08f1b7f2b2b14950001ff13f41b8f2b2b147b330001ff20fdf666cf1e620ffb31ef2e67441667fb40e164474142b42b44742b42b2b42b7b20fdf420ffb31ef0e6410e01111ef4e09531ef0e0da31ef07b0044ce075f2e0da31ef5e01831ef04f1f004cc0e0afb00f1f001f0cc0e4cc041e04cc2e03dcc01e4a1e03c041831ef0cc44f1f7731eff1f0e401111eff1f01f44f1f403c3ccc4f1f4403c1831eff1ff1f4ccec231dff1fedee31efde31efcc84f1f4f1f08052fcc80cc4003c 80))) (by decide +kernel)
def Zim : List Zi := Zl Ze 512 9 (unB 69 0x78040805010400c078c1001020081a0603c60102014040d0301e3040040802090180f18040805010800d248000030400408020c40030400408050106200182002040103431000c0204028081a188c100102014040d0c460800810040d030623008100a020681831000c0204028080c954c02160201404064aa003008100a020315d 15)
def Zsb : List Nat := [292,3518,3364,15948036,256,2208,2991,926,1171,1113,3994372,2763,908,14641412,3169,2793]
set_option maxHeartbeats 0 in
lemma Zsc : Zd Zg Zim := capStepP Zsb (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 284 (unW 0xeddd96f8decf77f2af030dd75f8d00ac377f87fdf4fbdf1323d5d23ac0177f4fbdf063d62f206ac377f87fdf4fbdf1328c360001ff2058fac08decf77f300ddbf2df8da335d37374c35d774b73a4f5c3560001ff51f3b7ad7bc33bc73bc72e3c8f374b33ab75375b50001ffaa0001ff35bf2e32d3dad62f4bd6fac3e4f26fb7f306fc50001ff3b7b5f7e4f8c06f6af4b5da64f860001ff64fac35afb8f3860001ff9a703f7b7f35df0f03f8c8cad2dab1e3da1dfac377f87fdf1b23d5dac3377f1b23d7e2df25e06c31ef009531ef004c31ef1e0eb51b003631ef5e04d0e08c5e05c05831ef5e051b41f06c31ef9531ef3631ef3631ef004c31ef41f553f0b31ef3f31ef3631ef0ad5004d50041f5c05831ef3e04b06c31ef009531ef004c31ef0e0eb0eb51b0046f46f3631ef5e04d0e02a1df5e05c05831ef0046f0e0 40))) (by decide +kernel)
def Zin : List Zi := Zl Ze 512 9 (unB 70 0x601048100a020901e000c020402840240786010201404100901e180408050108424078003008100a024b01ec80c1401020140c07801b008100a020301e18940204028080c078613008100a020301e00040822028080c079e010201404290301e18040805010a40c078003008100a200301e18040805010800c0786080081004100301e 15)
def Zsd : List Nat := [1438,256,3364,292,15948036,2811,3193,2799,10385668,2208,2991,2763,3006,3994372,908,1171]
set_option maxHeartbeats 0 in
lemma Zse : Zd Zg Zin := capStepP Zsd (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 249 (unW 0xc41df4401f01fac2d0001ff104120f606b04b0026f08bf01f01ff1f7fbdf08ed006b0001ff00d800d3fd3f0cc0acf1f0e80e5fac0d6f8cf4f3cf006b4b0720001ff4c55c932df01111ef01111ef05516350dfed1dfe5f9c4bc0f15ecf2af946febe6f7a0001ffeb0bf005b4b4b305ff6dfed0e051e08f4df1e0f4f5a051e04b4bed1ecf062af816d13dfba0df04b4b11ac06077f4fbdf1603f91fb6f4b36bf1f3512f12f0610df54530e52af5091f5f5f4502520edecf2af030a00ed0ecf2af060ff2df0606b04b030fd1dfecf052f0031e02af00358f00ebeb3a03eb0eb0e0eb00ecf0060fb06edf1fecf87fdf2af1328caf2df23 31))) (by decide +kernel)
def Zio : List Zi := Zl Ze 512 9 (unB 67 0xc02090280914078018280204028480f0030081038050901e0320300810041203c00c10010200824078018044e04010480f003008105a020901e0060104814041203c03c020402808240780d8040805010480f628008100a020901ec100102014041203d84c0204028082407b070040805010480f601228100a020901e 15)
def Zsf : List Nat := [292,3389,3006,2991,15948036,257,2728,2291,1171,3994372,2763,1438,1088,10385668,2799,268]
set_option maxHeartbeats 0 in
lemma Zsg : Zd Zg Zio := capStepP Zsf (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 275 (unW 0xf41df0e49c7b0f1df47b53f2b512f7b37413520f47450df53d8c6b7b8ac55fe1df49cad855b62df14155150100001ff0557b7b9c7fbdfac3acffddfacac9c12f12f01c37f1c1c12f55ac51c0e09c2e087b00ce0001ff8d00d3f002d6b43bf6f6afac35810001fff6f7b1f0001ff35de00001ffae0001ffab1f6f41bb0001ff440001ff8c3b13006c40457b7b04c40444cd3f06ce10001ff49cd3f57bac1e5a42df8d3c04ff0f3ca9f06ad41dfd3fd3f520001ff49cd3f57bac553b355342df12b520fe33dff0f0f0f6060e4f09c0230001ff63f7bac040d0e06d0001ff0e03cd3fd3f100bf0e0b20001ff09c057bac05c2f0e00e50c7f47bac042df40d8f3c0f6f9c53333ff0fca0df0a20001ff5acb32df0f0fcd0df8c230001ff5aca5f10142dfe3fe33df04f04f63f6bc20001ff6b5ac0d6b832df017f 39))) (by decide +kernel)
def Zip : List Zi := Zl Ze 512 9 (unB 72 0x601048100a020801e0601020b40a020801e00010201434020801e06010201496020801e00030400408020681e0003008100a020681e0608008100a020681e0003008240a021081e0003070100a021081e3203008100a021081ea203008100a021081e0601020b40a021081e06010201434021081e06010201404101081e0003008100a025781e 15)
def Zsh : List Nat := [1438,3365,292,257,15948036,2991,3192,2763,1171,3994372,2799,2811,2208,909,14641412,926]
set_option maxHeartbeats 0 in
lemma Zsi : Zd Zg Zip := capStepP Zsh (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 236 (unW 0x151df44edcccc174120f2e6df55b5edccd3ff1f355a9f3c4b8c4c060001fff601ef4cbf505c0ed556a0001fff1f6ce8f590b590e56c4bab8ed95bf1f8004ffbfb402f4b5afac34530001ff01f6cf3f5f320001ffbc0001ff141ac0001ff330001ff8cec0001ff1bcf30001ff3a5f4b2d62f5b45afdaf01fac340d0340001ff98b0001ff14011fb08c8cfc0001ff16730001ff6c6fab0e313b0001ff2e0001ff3051df415b44b15b31f1583f3112b1c42df31120ff33df1772b12b60631ef0631ef5b14b5b31f1e1ddb42df3117ff33df1704fe3f165b9cc0fabf31f01034731ef5b31f01036dbdf17f17f6c5b31f331304fa9f04fc0f5bcbf31f12f0330ed31f8f1f8112df8104b4041e042e0416 34))) (by decide +kernel)
def ZfG : List Zi := Zl Ze 512 9 (unB 67 0xc020402808520780000c0204029580f003008100a022b01e00003008100a2003c00c02040280840078018280204028400f0030400408020801e0060104814041003c03c020402808200781a8040805010400f051008100a020801ec500102014041003d8200204028082007b070040805010400f601138100a020801e 15)
def Zou : List Nat := [3518,257,3006,292,2991,15948036,2799,269,1171,1088,10385668,909,3994372,2763,2291,3192]
set_option maxHeartbeats 0 in
lemma Zov : Zd Zg ZfG := capStepP Zou (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 331 (unW 0x8491f3bed0480010898140308fb13c3c60d040040e0530001ff30e07b0ccdc0001ff0e47b037b0038c32d4030143440cc0e4030094140304160d00d0d00fb00c2f0330001ff30e07b7b0d08df0001ff8350001ff87b037b00d033d3fb3b0301838859a0001ff0d0588850001ff80300d0898140308a12df16550df9ed05831f40505d831f131f418599153dfbab4c8ff6fed34abfeaff6fcb3020001ff1c0001ffab1ab41bc0001ff330001ff8c712df13a251dfe4f457a0001ffed359c20001ffd3f442df12b735920f043df92b20f20f64551fed05863f00863f163f403083c012df13030df0e454544004034456f4731ef4731ef8455ded059008f3f317f981f17f6dbdf964c7fedcb416b3c9ccb7fabedc8fa396b30e1df9dd0df8612dfed917117fe3f043df17f94ce1fed00304c 39))) (by decide +kernel)
def ZfH : List Zi := Zl Ze 512 9 (unB 67 0xc020416868040780180412050d0080f00f008100a1a0101e0320102014340203d8a00204028680407b0700408050d0080f601048100a1a0101e00601020145e0203c00c020402a9404078018041205258080f003040100a4b0101e0060102014920203c00c0209029e0040780180408053c0080f00f008100a021481e 15)
def Zow : List Nat := [2811,1113,2698,909,2991,3994372,257,3365,3518,15948036,2209,1171,292,1088,10385668,2243]
set_option maxHeartbeats 0 in
lemma Zox : Zd Zg ZfH := capStepP Zow (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 355 (unW 0x34b034c38d24edf8d555c12f12f8d5a9f6e8df5a9f8da9fa9f6a751df36c4bc0f3534c3130e55c12f12f5520f243df50520f20f64b4bc0f0034c30e0acf9c0001ff5c12f12f303c0e3004b3c0f22edfc0f30c12df055e8fc0f12f12f55e8fc0f5c7fc0f4cab3011fdf12f3ced0df4b4bc0f0e303512fe3f243df6e8dfa011ef430001ff6cc0f4c4c303112f20f2e6df2a1df004b06b26f6b00d0e06ba32df6b1e0501fac05101055167a1df004b0ab704c0d0e0661e055c101017f5e9f0504f04f504f04f16551df414b8dab154cf50001ff3114115c962df15120f18d0343df1560d0fdfababf6f06b6babf6f31f06b0e5ab04f04f58a1df1e0d6f00d0e06be32df6b0e055105516920001ff7ba1df571af7d3f7e1f45ebf3556b76b1541f5c5520f7505606400001ff001af007e1f000d0e06b76b06600541f5c10551644b4b8d91f3b4ced04805c081408d38d083c822df8d13c3c3 43))) (by decide +kernel)
def ZfI : List Zi := Zl Ze 512 9 (unB 67 0xc02041101404078000040822028080f0030081060050101e01e01020b40a0203d8a00204168140407b00914082d028080f003008124e050101e00601024980a0203c00c02045301404078078040805238080f003008100a470101e0060102015340203c00c0204029f804078018040805928080f00304004081a0101e 15)
def Zoy : List Nat := [3518,2178,3105,2469,3511,3994372,257,3006,1113,15948036,911,909,2799,2763,10385668,2728]
set_option maxHeartbeats 0 in
lemma Zoz : Zd Zg ZfI := capStepP Zoy (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 377 (unW 0x36b6b4394b31303533059959035dd3367c44b46af34392e0001ff353510f350b5454510f95b30001ff5dd8c54bf453557c516b4b10f010f30e1010f310f31e110f158af32e1df0e363637c7c34b4b03313010f338d10f862df31d3f96f3a9f03c7f31d8f8d3ca9f63f4b6b5b316b331f5a9f4731ef4731ef36b4b65313053600e515dd81f20fdf20fdf5036b56f4b313053602e5dd5567cc91df515bd8f4b05dd6dd11010fab156010fe5f1dcf1e104fdd1343df1504b4bc0f0034c30e0f30001ff762df5c3096f337c3005b4bc0f0034c10e030e0555c50dd557c563d006b0c0f003010e030e0555c50dd557c53c3c6110001ff006b4bc0f00300d0e030e0ed01e50dd557c57c7c64731ef4731ef06b4bc0f0034c660030e0555c507cdd81f20fdf20fdf557c57c7c6c0f033ab4c34b4b33f3ab1ab31820001ff5c662df33f30e1df3e3 41))) (by decide +kernel)
def ZfJ : List Zi := Zl Ze 512 9 (unB 70 0x6080085808050101e1838021602014040780030094c08050101e000c024a020140407800300a6408050101e003c02090201404079e030082408050101ec80c020902014040786080082408050101e000c02790201404078003040045c050101e000c02090e0140407800f0081038050101e183802040e0140407800300810b8050101e 15)
def ZoA : List Nat := [292,3365,2799,2989,3994372,2811,2991,3518,257,15948036,2763,1171,1113,2209,14641412,926]
set_option maxHeartbeats 0 in
lemma ZoB : Zd Zg ZfJ := capStepP ZoA (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 301 (unW 0x701df5ad1ab3d22df41f01f53f01f5a50001ff601df1e1dd152df153fe3f4131df44094194430f1f1c41cc44bfbdf0401f16488144b405052df3051c911c1c9001f9169560001ff1e040d7f040e01c4100164a4071131e130311c0e1412e6df120f010a63f070731311c1c2e6df2e6df20fc51df5b070313c0f08dd12df620f0b51df3731ab37316443df20f0e71faf344b67606c7304b6c1c71741f716703114b33ab10111c3c8f13b8f30f0001ff3e3a51df434b58c3555b15b52b5c35c1c512fac5520f45c55c4b4b0232df0e363f163f305c35c1c412fac043c35cfd0df4b4b032df5115c35ace3f4334b00b0e35b15b30e8f3538d51c812f50d387fbdf080e363 33))) (by decide +kernel)
def ZfK : List Zi := Zl Ze 512 9 (unB 71 0x1a80c1c0102014040799018380204028080f62030700408050101e0c6e0e008100a0203c18201c0102014040783050380204028080f00035380408050101e000728008100a0203c000c1c450201404078001804f404028080f000f0089c08050101e0c1c01138100a0203c000c02b00201404078001805ce04028080f000f0085808050101e 15)
def ZoC : List Nat := [3518,2178,2291,2799,2208,7926532,3251,257,909,10385668,911,926,269,2763,15948036,292]
set_option maxHeartbeats 0 in
lemma ZoD : Zd Zg ZfK := capStepP ZoC (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 261 (unW 0x130df7e0df0756f1faf03222df17c7ce3f46e0df07019cc0f039ce12df87ce3fa43df930dfa0113ed5e3f44e0df1739c172dfe3f943df3e0df36313719c1472df6fbf843df6e8df650df2e0df952df11e3f467161103019c2e15b7192f17a011ef76156f403079c171775b71670631ef0631ef05b89f5ba52df139c15b110ee3f6643df17fbf30335b15b4c38d8d545b51481f04f33ca9f04cbbbb00778df1778df0deddf4c778df1778dfe1f00163f30063f3034c060001ff3089f4c3e1f1e3f04f4e4f1e031e030e0445b50cbf3630d8f3d8f2e03009c995b12f12f50f3f81f81f363bbbb801df408163f163f1deddf1777df1778df3041f01f163f53f0101f63f4 33))) (by decide +kernel)
def ZfL : List Zi := Zl Ze 512 9 (unB 72 0x32031400408050101ea2031400408050101e00031b80408050101e000f0400408050101e00032800408050101e00032000408050101e00032200408050101e000f0500408050101e06080500408050101e00031280408050101e00031580408050101e00030980408050101e000f0700408050101ec4030700408050101e1e030700408050101e 15)
def ZoE : List Nat := [1438,257,2991,292,3994372,2209,3006,2763,1171,909,269,15948036,2799,3192,10385668,2291]
set_option maxHeartbeats 0 in
lemma ZoF : Zd Zg ZfL := capStepP ZoE (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 325 (unW 0x1019cc7fc0f8de20001ff3c4731ef01f3f6bc7f6dbdf81fd4edf06c36c36b3130338d51172df33fd9f33030e10778df33777df1011337f1778df3850001ff3c374f3e3101e36c3033fc0f331310304c37f12f12f5800001ffaf0001ff33f5c6c33c3c60e30316b15b5b119c9c05b3315b15b115b5f15b34e1df362e36b36b6b16c305bc0f33131035b4c912f12f5995b5c6c360e3850df4081030148beddf1e14ee1df3c4750df5a4f135cfab5d90001ff31f4acf5108989440a50001ff308e0001ffed841810e8cb920001ff813c3c629f86b86b6b14405308e0001ffed95191995bcbce1df9169ada0df0d0a95bf6b400a145f10baf04d20001ff1fe0001ff1110001ff7f0001ffa00001ff01faca62df416b00001ff63de4fa42dfae0df70710e2edf30b52df133e17af8df11d43df1704fc20df9e0df738e3fc43df8e0df060796f3166efdfd4edfb43df 42))) (by decide +kernel)
def ZfM : List Zi := Zl Ze 512 9 (unB 58 0x31400412050101ec1001048140407b0500412050101ec0245048140407b009e812050101ec0227048140407b0085812050101ec02093c8140407b0082520050101ec100e02014040784680408050101e1160102014040780d80408050101ecc801020140407b3d80408050101e 15)
def ZoG : List Nat := [292,3006,906,2728,3994372,2763,1372,2991,15948036,1088,3258,2469,256,2811,2799,1171]
set_option maxHeartbeats 0 in
lemma ZoH : Zd Zg ZfM := capStepP ZoG (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 466 (unW 0x50f50fa43116b4616c7f113111c50e12e6df420f161742f161df0e36b32c0001ff374b4b33f33ab15371c5a00001ff672df33f3ae1df20f36365d843df33bc33950df53b45946b54b4b2b4b4bdcf5545931f15545520f45861df463f316b4b41ab16bd9f1311c31f16b572df15120f8c1792f1767a4336c36c31cbf4b3e1f451c457b7b2bd7f420f43dd0001ff4336c36c31cbf4b36063e1f401c457b7b4d7f420f436060420001ff551f44595141f1455d7f1c553f2b51c20f45a77faf344b716c79c356c1c741f57720f72b20f20f67f51df437fdf37fdf144bc7f144cf311f6f133f4b7e52df1311ce5f1dcf14b2b15120f543df172b12b67abe0df50f50f36b636dd3dd4b4b33f0e3ab70311cb00001ff472df33f39e1df17fe3f3642f443df3fbffbf331831ef1831ef10104b014b0e0111e01c81e105005113b10504f31ef4f31ef1010014b0e0111e01c81e103003c3115d10300bf0dde31efde31ef0d00d005bf4b0e0560001ff31e00d8ff0001ff5c30001ff5050056af5b5f332df05050f50f06c36c16b4b4b33f111c57b7b4133f4363633cf450f50f0716bc7f1dd3011c1e14 53))) (by decide +kernel)
def ZfN : List Zi := Zl Ze 512 9 (unB 64 0x30403802040101e03040044e040101e03040042c040101e030400412040101e0001820022e0101e0304004081c0101e000180408300101e0304004082d0101e000780412050101e0f0180412050101e940180412050101e350180412050101e190180412050101e310180412050101e033d80412050101e 15)
def ZoI : List Nat := [2799,3006,2698,2728,3994372,3129,2991,257,292,15948036,269,909,3365,1431,3518,2811]
set_option maxHeartbeats 0 in
lemma ZoJ : Zd Zg ZfN := capStepP ZoI (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 462 (unW 0xde0df750f50ff3f3f3f737950001ff38e19a0001ff1952df17b17f17ff3f7ad7df11053df1750f50f4c1ab36c36c0e101f6f10e1f104137b7b47bf3f4c34c337c7c33a01df450f50f1ab3a3ef0001ff1141f0e153f11f3f000001ff152df4571df450f50f1ab3737113132e17b7b147b7b1f3f2e6df7f43df1720f1150f50f8d3311ab3e13daf5c379f2e1f3f338d3100001ff3a7f11f5f1150f50f5c3ab5c35c3cb0001ff0e31133f6f133112fac34412ff3f5c35c3350f50f11ab2e133115b0e13daf1e17b13730001fff3f338c11ef0001ff113d40001ff350f50f336b8d38d0e36163ab1531700001ffa72df7b31f3fa9f3633f5f461df3741338b0001ff31373f20001ff972df4147b43d3ff3f320f3d43df71374f3f5f361df63f313737350e3537f3810001ff872df7b320f20f6320f20f3b43df0e20df3271df435b5b136bfaf344353352b32b447bf3f20f40230df3171df435b5b136b3636faf34135335322df30e47b320f36e1cdf2e6df4075f261df35b5b136b39c9c73c0f353d3f55d3320001ff5772df7bd3f3636320fa43df67f03a30df5f61df455b5b136b52b6c0e53ed3557b12ff3f20f40840df4d61df43746b9cc7f1435457b7b2b447bf3f20f47 57))) (by decide +kernel)
def ZfO : List Zi := Zl Ze 512 9 (unB 63 0x6080082404078000c100e020080f000782002040101e4c0304004080203c3c06080081004079a80c1001020080f190182002040101e620304004080203d440608008100407819901001020080f033e82002040101e063704004080203c000640008100407818208801020080f030402802040101e 15)
def ZoK : List Nat := [3518,2469,2991,292,7926532,3006,257,2799,268,1171,2763,10385668,909,14899460,3365,2208]
set_option maxHeartbeats 0 in
lemma ZoL : Zd Zg ZfO := capStepP ZoK (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 361 (unW 0xa671df332d3ab13735c0001ff7413a4f3800001ff382df4144320f33bc3a053dfbc71aee0df0e3ab73bc73138b0001ff1713a4f3800001ff9a0001ffb1f7152df1affdf0e3bc33bf43dfbc71bbbb334e13eaf30af2e133c335d1df3c2f1179f11c0f0e3ab313138d38d3a35cf3800001ff182df3bc0e3d20001ff1e3bbbb1e3777df4e13b6f3512df133c3c3e3330df1e32e1abfaf1e13fb34411af3356f1e3131c0f0e3ab3136b39c9c138d38d35d313f3800001ff082df0e367f1e3b30df2e31313ab316c3ed34401f6c4e3abab13ab31f3f331510001ff9a0001ff6dbdf0e317f17f3381f36c36c4c1abe1f1134413bc334c34c0e3fc0001ff335c3ab31315c35cac3445c35c0e36c36c33ab31318d38d31900001ffe72dfa9f3e3116b0e15b1e19c0e1393d10001ff2e11e3c2f11cc0001ff11c0f0e3ab3abab16c4c331e90001ff5c35f1dfd72df6c3e3a50df433b33bf1ab1e14a4f4baffcf1e13d1df952df4 45))) (by decide +kernel)
def ZfP : List Zi := Zl Ze 512 9 (unB 63 0x3c060a008100a079a80c1401020140f190182802040281ea20305004080503c00060a008100a07818201401020140f0001a3c02040281e060a15804080503c0c140e008100a07818280227020140f030500412040281e0003008111c0503c0c1401020b40a07818280204028680f030500408051781e 15)
def ZoM : List Nat := [3518,2291,2991,292,256,7926532,2469,926,1171,2799,2763,10385668,268,2728,909,1113]
set_option maxHeartbeats 0 in
lemma ZoN : Zd Zg ZfP := capStepP ZoM (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 367 (unW 0xbbbbe60df8584896f3e1b0edf8585afb0fdf1f0fdf83c3c587b0edf872df740001ff4d60df45d62df0e41e5fe5f11faf1e145811af4556f4c60df85c9f8858e5fe5f18418c0f95802f8d858772df9b60df951981841f3f858f72df6dbdfb0f568fdfb0f81f68fdfa0b596e180e52e1b0f511b0f11553b660df8954cff0fdff0fdf3e18af3b498ffcf1e1172dfb0f7d1df53d91fa72df75a0df0b592e15b4e180e52e19511572df1155560df9ed958814cb415660001ff85c72df9159a360df0f0df7871e189fd6f575f1472df68fdf657df11253df17a68dfa4146c96c57b47b114c41e1f114544c060df4871df41470e1e5f1e5f4151e145412e6df120f117ec31ef0b101001009115b110e0110e0500511962df1050e50df554f86c56c5154fe5f1e5f4155a72df8d3ca68df53ca9f55c50df558c6cc0f955ca5f4c55f0fdf072dff0fdf1416c1e5b50df53a1df58c8c7b8ac55a7f4b1f855b62df1415515 44))) (by decide +kernel)
def ZfQ : List Zi := Zl Ze 512 9 (unB 67 0xc02040292c043480180408050104069003008100a02108d2006010201404121a40040822028080c3480000c020418009bf00300810b802030eac4a010201404061d40040822028080c3ab040040802080187560800810040d030eac0204028081a061d4000060805004080780000c1401048140f0000782802040281e 15)
def ZoO : List Nat := [1438,292,256,3006,3251,333,15948036,908,2763,3994372,911,3429,2799,3447,3258,14641412]
set_option maxHeartbeats 0 in
lemma ZoP : Zd Zg ZfQ := capStepP ZoO (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 336 (unW 0xdddd05bd8f5bab2022e0dcf5b7b50dd5b04f04f56026b0e25bed0246fdc080c402052fdc9960c5b0c0c5b7b31f0c5dc7b200e0c0220c05bdc17606b025b07b057b01f7bac0220e0782df0e0f0f07b07bf0f626b25b0610df5451e255e03df5400e205522ab0e2112e25b24c29c0e21e15c27b252f221e1582dfec1df306b00225b4c9c05ceb52f7c3007c352f0ad8d002677f52f8664f26b25b4c25ceb507c77f005ad0e052f252f050ed27c52fdcc8f0ac07b352fa7b10ac0277f7b652fde2df7b16a270df2da7b4a47b91f11fcf4e17b1e1a7e72df8d1df78c11382df11a070dfa971df7b59aa31f14757b44e5f126f557b564f672dfe5f145dbfb0f5dd253dfdd715b0f5b1f760df7b480e17b1196f182d47bd9f1196f0e18796f1106f11862df7 37))) (by decide +kernel)
def ZfR : List Zi := Zl Ze 512 9 (unB 67 0x3c021602014041eb040042c04028083d6890085808050107a00601250100a020f400c020402868041e8018040805248083d003008100a020807a006010201404120f4000060800810043480003c02040280869003140040805010d200601228100a021a5a6002040e014043480000408220280869003008116205010d2 15)
def ZoQ : List Nat := [1431,908,256,1438,2763,3006,3994372,292,2991,15948036,3105,3128,2799,3447,10385668,2728]
set_option maxHeartbeats 0 in
lemma ZoR : Zd Zg ZfR := capStepP ZoQ (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 375 (unW 0xa4082e13041f153f013c96f47cd5f1c01df5a33f133fab3292df41f53f57c940001ffb01df96f11dd11ddad5fdd53fe3f486b81f1ff1f44bf1ff1f405992df309c59194b04b9dd1697cd5f906b6c4bc0f0034c30cbf0cbf0557b5c12f12f506cdd557c56d5f09a1df006b00c2f03b0e051f0e057b510dd557c17c7c6d5f086b44b5fbed0590081f1f4f1f0309dd97c991606b4b054f0057bac053b0e075f0e0ddf0ff0f7cd5f0f0f7c7c61e2ab3e20c4b4bf6f0c1e24f6f0c40c2e20cf70c0a4df40c41304b00c4b0e0221e0240c402003c28b8df70c0a4df4027c041300c0c6bc7f0c0200cd8f5dcdc0c0c43c3c689f0b8df7c163f026b4b4b5b0c0ab26b5b0e206b5b50c76b17f17f760a4df7c15f31ef8b8df4b4b45f27dd75c0cface3f0a4df5c44b40e2f1f6e254542e2dd682df50a4df450e27c250b525b0c4b20220c0f6f2e20550c70a4df767c1 42))) (by decide +kernel)
def ZfS : List Zi := Zl Ze 512 9 (unB 67 0xc260102014041d8018040805010483b613008100a0209076c26010201404060ec06c0204028080c4c8008104405010189960102014042003132000030500408050f4000060800810041e8018200216020083d0030085812050107a0000f008100a020f403c060102014041e80c80c0204028083d0030400408050107a 15)
def ZoS : List Nat := [1438,911,256,357,2728,3006,15948036,3251,268,2763,2799,3994372,908,3364,1107,3258]
set_option maxHeartbeats 0 in
lemma ZoT : Zd Zg ZfS := capStepP ZoS (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 381 (unW 0xa1b0df50f50ffb0a93d6bf4f00abc45f30a064f5a98f46f46f02fe4f8c07f9a2dfcc1df50f50f06b0a5f5b0ac055d0e00a2df2e007f0ef0f60b0dfa731ef083fac2a2df0bb0001ffa731ef03ac10f00f94df77f0007f1b0bf0de31efde31ef05b35bed10f010f457df000a4df3c051e007f007f020505550f50f36b35b12f457df400a4df3c81f10f5507f407f02255225055a731ef58f0457df36007f2386470df0b50f50f591131f1e17b11e5f180e511e5f0e1b0f5d5f0e1dd11b0f115550f50f3311ab5e13a3f82df1e17b10e3bc3bc11bc11d5f0e1f01df450f50f1ab3a375f2e153f1129fa92df4d5f1310001ff5b71df446b5951145b0e553f2b5dbfdd4dd539f51831ef1831ef0010e01163f1e081e17b0300396f1174f1030d5f0e150f50f63f015e01dd080817b0603dd3d5f050f50f05b5b106b09c9c00c0f0035b8d0fb08087b007c7c60dd30d5f050f50f0316b0e1033ab10115a17b3d82df36361e3d5f1 45))) (by decide +kernel)
def ZfT : List Zi := Zl Ze 512 9 (unB 67 0xc100a00810041f80003c0204028083f00f0180408050107e06a03008100a020fc064060102014041f8018200204028083f00f0500408050107ec100a008100a020fc00c560102014041fb050380204028083f0030089c08050107e006010201434020fc00c0204028bc041f8018040805010403f003008100a020907e 15)
def ZoU : List Nat := [3251,3453,3006,292,256,3994372,2728,1367,911,269,15948036,1025,2799,2763,3258,14641412]
set_option maxHeartbeats 0 in
lemma ZoV : Zd Zg ZfT := capStepP ZoU (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 325 (unW 0x870df43a35d1ab1e1e6f51ffcf0e198fbb2df3e163f1331163f0e131c8163f0e13d3f3396f1e1330e163f3e1dd35331dd51c1c83837fdf3633dd0530df30e1faf0e1353154433c3c656fdd031339c9c13c0f3538d5ebeb85837c7c63dd303316b1e133f33ab1e15a33f3fa2df36360e31a4381196f3d3f196f8ab8df0e1eb96f0e1670df5a13fbabf4f31feb51881441535ab2dfe6fe6f5e6fe6f191c1ceb916dd1c91c400001ff1f0df96fbb2df1697dfe3f1136c36c114c1e1f115ebeb4d7f4dd364c036cc0f3534c313155c12f12f556cdd581f81f5604a1df5d3f803f43b3553b14151f0fdd516084551fed351c1ceb8141359dd1c91c16d3f8f4f40eebac55a3556b2df1d7f4d7f1ddf0feb0f0f6 35))) (by decide +kernel)
def ZfU : List Zi := Zl Ze 512 9 (unB 67 0x6011701404158018200204210082b608008100a4201056006080081004100ac00c02040280820158018200204010342b003008100a0206856006080081004120ac00c020402808241581300c0204010182b60800810041003056c1001020081a060ad8040805010340c15b040040802090182b0000182002040107e 15)
def ZoW : List Nat := [1438,3364,292,3193,15948036,256,3511,1107,2728,10385668,926,911,2763,3994372,3429,357]
set_option maxHeartbeats 0 in
lemma ZoX : Zd Zg ZfU := capStepP ZoW (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 312 (unW 0x20220014b0200225b020e02111c10dcdc5c20020e10227c02c2dfac1df3aa4c5af4b29b5c25c12d1b6f4b14be6f5c560001ffdc37f2afbc351fab214b215afdc7c2af1e24c24bed225c2dc1c1e2d0fdf9bd0fdf1f1f0d2dff1f11c9c1df1c54f3224b0e25b4ced02dc1cdcdc5cd8f9bd8f1f1f42ff1f00e2027c1c91c961e24b2ac22c9f7b1e251f106f1eb2df45f1bcdb1df324b225b2226f7bac0e20223b1a4f00e2027cdb2df45f162b1df600e24b2e2ad1dc2df1da1df17c7c304b025b0ac0220e0340001ff0e0f0f7cf0ff0f7c7c604c004b5c0077f3e030e038d008d24edf8d8d3ed2d0fdff1f77f1c131cc8f3ac277f4fbdf13a13ac0277f4fbdf062bb0001ff06277f13108d332e14c1e14b13fb5c31b2df1e1338d3bc3bc4e1 36))) (by decide +kernel)
def ZfV : List Zi := Zl Ze 512 9 (unB 67 0x320300810041580003c1001020082b00001820020401056006080500408020ac00c10380081004158018200216020082b00304004e8040105600003040045c020ac0001e010201404158018280204028082b60805004080501056c1038008100a020ac00c0216020140415b040042c04028082b608009d0080501056 15)
def ZoY : List Nat := [292,3258,2991,2729,14641477,387,3429,1367,333,2698,3994372,3006,1171,15948036,256,357]
set_option maxHeartbeats 0 in
lemma ZoZ : Zd Zg ZfV := capStepP ZoY (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 338 (unW 0x205b2206b24c09c0200220df00eb220299b902020267f367f0967f32e24c0e2112dc0e21e123c21e14c2df5d1df32e2ab0e24c0e2111e21e1221e1bcbc3ab70dfa29b2b6f1ab4c1e1e6fd9ffcf0e18a0001ffbc750001ff37d2df51f3d1df703f27114c114b4b118c77d2df17fad7df0e17a211dffb1ab29b291f1141f4c111c1c153f118c0001ffbc230001ff38c9d2df1d1df83f1ab274c24c11f6f1f6fccfdf4c107f83f7b7b7b7f2e6df1f94df1172e2ab1e2111e2111c11221e13c2dffc1df300102002263f04c0e0dc20e102003c20e1022074f74f3a50916b10dcf9201dcf4ce6f31f0e1eb565651b0f55970df22d12b1fabfb2df31feb37d1df14b18bfdffbf6e8dfa516b091141f1915b204c4cd7f1c153f011c56565155011df23b1ab26c2dfde8df1c53f1c32133f1ab2107f7bf94df1 39))) (by decide +kernel)
def ZfW : List Zi := Zl Ze 512 9 (unB 70 0x60800810040d0901a18040805010342406b2030081004210901a184c0805010842406b6010201404210901a000c1001020092c068000018200204011ca0000060800810049b80031400408050126e000c020402808429b860800810040d0316218040805010340c588000018200204014aa0000060800810052980001300c020401056 15)
def Zpa : List Nat := [1438,911,2208,292,256,3429,15948036,3193,926,3251,10385668,2799,908,2763,3994372,3187]
set_option maxHeartbeats 0 in
lemma Zpb : Zd Zg ZfW := capStepP Zpa (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 238 (unW 0xac02da1dfac022f0fe5f003b243fe5fac1fedf45f05b0bfe5fac020e2df20e04c04b5cd0fdf9b11fdf0d011ef01111ef04d20e1df81f81f0e06c220256f0022074b06c00e2a75d052f0e022030e0bc3022020022044b000e20e41e022030e01300d8fd8f0c7f1e04d8f54403c3c689f145b44b45b31f45000e4022405b68f106ac0ecf3268f03ac02ecf6268f067e214b11e21e12e21e14bc37e20c4b0c1e240c40c2e270c40c4132024c020200220df4b05c00e2022d9b3d052f02ad3ad05c2df6d1df3 25))) (by decide +kernel)
def ZfX : List Zi := Zl Ze 512 9 (unB 69 0xc1001170082406801e0102070041203401b0081038020901a309804081c010480d000c02042e0082406800601020c0041203400300810c2020901a001804082d010480d000c0209028082406bc1401020140412034625008100a020901a3158040805010480d183802040280824068002041101404120346080081004100901a 15)
def Zpc : List Nat := [1438,911,357,3429,256,15948036,3193,3006,3443,3994372,3251,2698,2728,14641412,268,2279]
set_option maxHeartbeats 0 in
lemma Zpd : Zd Zg ZfX := capStepP Zpc (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 267 (unW 0x6b0eb2020e01b0e04d23e1df0e02263f0acacffddf05c44c4d2ac4ac5c3631ef3631ef05b0225b0acacffddf323df22edf7c4d2ac5ac03b0df02acacaab5ac06b00225b00eb7fbdfffddf0eb00223df24edf10f4d7c7fbdf87fbdf026b005b26a8df01e21b1414d22e1df1306b005b09ceb220e01b0e081f04f3c4df0ff0f06e8df0606b025b0694df0e0a2f24edf81f04f3c4df0ff0fa9f06ac71df06b0acf5b4057bac053b0e0c13df010dbf0f0f4d039ff0f0606d70df2beddf896fd3fa0258feb0b0edf880dda6b2e6fe6feb5b8805bce1df2f0dff3f96f2740001ffeb697df03f1042fddf0fe3f77f04f26bf1f25b02eb9b0eb0eb02f03df0e022004deb42f50e058fac2f1f2201e1df 34))) (by decide +kernel)
def ZfY : List Zi := Zl Ze 512 9 (unB 67 0xc0204028804206b008100a02100840d6010201404206c01a006080081004af03400c02040280a56068018040861013a00d003008100a027401a0066400810041203403c100102008240680d8200204010480d0030400408020901a006400081004120358201401020082406b0404c0204010480d6080085808020901a 15)
def Zpe : List Nat := [911,1438,357,3429,256,15948036,2208,3193,3006,10385668,1171,2698,1107,2799,3994372,268]
set_option maxHeartbeats 0 in
lemma Zpf : Zd Zg ZfY := capStepP Zpe (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 241 (unW 0x9b5b320df820df9b9b5b320dfdc31f9b81cdc58f09b820df6a8df29b009b81f10f5bdc3320dfe5f94f80201a58f94f8021f1df04f0ab1e02040e081f240e06b25b01f2e0713df1006081ff0f0626b225b29c2501fac0e20221b14081f6e8df3c4df0f68ff0f06f0f626b225b22501fac220022014066f0f081f04f3c4df0f68ff0f06f0f606c06b201f04c4081f4d244c1e0201f20e01b0e04d27e1df000bf3e0201f133df0e04d2a1e06b00201f20e01b0e081f4d2a1e06b05b09ce6fe6f201f20e01b0e081f4d4e1df00e70df21b633dfabfa2dffe1df4b0df0133dfabc92df411df2ffddfbe7dfc23df41fd82df01f 31))) (by decide +kernel)
def ZfZ : List Zi := Zl Ze 512 9 (unB 67 0x18200204010401a06b008100a02080340d003008100a026c81a0064000810049703400c0204028092e068018200204011f00d60800810040d3e01ac0204028081a7c03400c02040280a580680180408050138c0d003128100a021081a0061302014042103406c02040280842068008104405010840d60102014fc021081a 15)
def Zpg : List Nat := [3251,3453,292,3364,321,15948036,1178,2208,911,10385668,3006,2763,908,1089,3994372,906]
set_option maxHeartbeats 0 in
lemma Zph : Zd Zg ZfZ := capStepP Zpg (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 301 (unW 0x2ac2f1f0e2354df0af050001ff2acf1f20202a924b229b002201400e20dca061e24bebac22eb01f20221b1d7f4d7f07c7c354dfeba07c7c324b0e2ebeb01fac22002201d7f4d7f00e20354dfeba07c7c622ab24beb9b1f1f4f1f028bfdfdc7c0001ff03ac2f1f354dfea1dfac22f1f29056f89f4b8d6c76c31f7dd1e0dd6dd1008d08d052fdc706774bfb731f75007766714022707c7704f68f706768444b8d9b8db0edfb0edf4b0edfb0edf1dcb0edf89ddcbdd52fdc8dd3731ef3731ef8c44b5c0001ff1b40e31f10e31f41b6b01b0d92df354dfa98dfa00bf320df94f94f4be8f94f22edf320dff07df94f5ff6dfedede8f000e94f02294f07c354df68f6cf0544b448d31f45dc12f9b4022442240dc4050a1dfc0f94fede5fac12f0220 36))) (by decide +kernel)
def Zga : List Zi := Zl Ze 512 9 (unB 67 0x18200216020081a06b040048204010340d003040045c020681a0060102070040d03400c0204180081a068078040805010340d023008100a020681a0060102014040d0358280204028081a06b098040805010340d6010b0100a020681ac024102014040d03400c022e028081a068018200204080340d003008100a100681a 15)
def Zpi : List Nat := [911,357,3258,3429,256,15948036,333,3006,2728,10385668,3251,2698,3994372,2273,2212,908]
set_option maxHeartbeats 0 in
lemma Zpj : Zd Zg Zga := capStepP Zpi (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 268 (unW 0x611df2ffddfbfbdfd23df1f82df1d1df831df2923df1bc82dfd40001ff22ab1e21b1b20221b11b04d279f0b6fa32ab0e25b29cac4ffddf8d8d25c45c4c5c4d2694df48d5c830001ff5c2ab225b29c21b3e21b1414d279f1b7fb30001ff32263f221b22002201400e204d9c0001ff074f5b1df3040df225b225b22d50001ff22094f413df00e2024d0b0001ff0b8f830001ff326b225b221b22002201400e204dac0001ff062b1df6f70df2e5f48110b2df78f55b0df221b01b1be92dfcc1df511df2de8dfbfbdfffddf001e82df5731df2de8df413df1b4b82df050001ff26b0e25b221b1b220022011b00e204d0af0b8fa30e2ab2e29bed02ebdc0e210f4d2dca26b1e25b29b22ed02ebdc2eb00210f4ddcfa1df 35))) (by decide +kernel)
def Zgb : List Zi := Zl Ze 512 9 (unB 67 0xc100102009d2068018040805013a40d0030402802040681a0060a008100a0d0358201401020141a0681300c0204010340d0190180408020681a0066400810040d03400cfa01020081a068078200204010340d0230400408020681a0060800810040d0358201401020081a06b0404c0204010340d0030089c08020681a 15)
def Zpk : List Nat := [911,1438,357,2208,3006,15948036,256,333,3429,2698,10385668,3251,2799,3994372,2797,3258]
set_option maxHeartbeats 0 in
lemma Zpl : Zd Zg Zgb := capStepP Zpk (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 290 (unW 0x2ab0e24400e24140268f40bc4326b25b24420201402068f40646a480df3b9b241bab41b01f1be6fe6f2b0001ffebebfcf11b4eb4d64f68f3b2df1bebf5f8c1df73b180df9b1b6b01fe5f3b421be5f4e6fe6ffb0001ffebeb31f1e5f4eb46f46f1beb68f2b2df697df4debb0f7c1df5280df21b2ab58f31f6a8dfebfb2df7d1df2ab4e24f2df2208d4d2c0f3b0001ffb5f4c1df325b26b29c2e23f2df1e208d4d7cc0f5c0001ff67fa326c2ab22424c404d244ca4c0e2ab22ac4ac25c45c4d2ac4ac5cb30001ff5c3e21b01f20221b1404d268f0af0b7f0c1df3140df6e2acf01f02f94f923df024d268f0af0b7fb30001ff322ab2e21b01f20221b1404d268f7c0001ff0bcdb1df3080df241b733df11b2dfbaf3d1df6b0df21b233df1bf92dfc6f2ab26c25bb801ef24224c02004d44ccb1df4c 39))) (by decide +kernel)
def Zgc : List Zi := Zl Ze 512 9 (unB 71 0x182002530200820068001820022e010400d00030081060020801a000601021840410034000c020902808200680280040805010400d0613008100a020801a0c7001020140410034183802040280820068000ac00805010400d0001020148e020801a00020402a680410034000408053f00820068004004081a010400d50010201434020801a 15)
def Zpm : List Nat := [3518,911,256,3429,357,15948036,1367,3006,333,3251,908,10385668,2243,2799,3994372,420]
set_option maxHeartbeats 0 in
lemma Zpn : Zd Zg Zgc := capStepP Zpm (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 292 (unW 0x231df2cb3c8d22ab2025c28d28d2cb1cb010f4d2a032ab0e25b9c0e2cb1412210f2112df1326b0e25b9c022cb1402281f10f6e8df3c2981f81f06ae71df3d6b45d50001ff5b9c059cc0d13df11730dbf10fcc9909dbfdbf06220204c9c25ceb0e29b56fe8f2210f4df02df6c7b0df0258f231f826b223df9812df5f31ef10f4b287e4f123df7c2fbf77f7c3f0df0dd9f2df10dd17c9e3f7c201df025b025b002f601efeb456f56f256ff601ef010f0b01ef46c25b4c9c25b05ceb29b56fe8f022024d04f10f56ce91df0025b09c25b09c9c5ceb2b03df56f9ce8f0220207f4d10f56c1a1df025b09c25b0ebff6df2eb2eba03df56f2022024d10feb56c4c22ab25c0e2e8f229b56f0e24d281f10fe02df6cc7f4c2dc56fe8f43c 36))) (by decide +kernel)
def Zgd : List Zi := Zl Ze 512 9 (unB 67 0x3c10010200852068018200204010a40d001020148e021481a0020402868042903400c100102008ac068018042c04028800d0030400408021001ac500102014042003400408050d00840068078200204010400d0350400408020801a062080081004100340208801020082006b040280204010400d6080085808020801a 15)
def Zpo : List Nat := [911,3518,256,357,3429,15948036,3006,333,2799,3251,10385668,908,2698,1107,3994372,292]
set_option maxHeartbeats 0 in
lemma Zpp : Zd Zg Zgd := capStepP Zpo (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 294 (unW 0xe2ed022cbdc22cb1402dca032e2ed022cbdc201e2cb1402dcfb0325b4c9c25b09bdc5c0ed029b6ce8f022024d04fdcaf3f25b4c9c25b09bdc5c0ed02ec6ce8f022024d81fdcaf3f2ab202dc400e241402422df4303c3c3811df806b58f009b0be7df00de0001ff5b0be7df01f01f0853f0be7df01f310001ff800d5f7c226b2258f0229b940001ff201e2533df14025d91f307c7c30c7f58f820df820df04119c3cf12df7c25b22edf9c26b09b0ac0e8f202903df6ce8f0e8f2024d81fad50f3f7c4e2cb1402512df0383f2e2422b6fdf24faf0b6fdf3c2cafdf4e1edfc30df3e2ed258fedff6dfed246c2258fed4edf3f2ab4c225c2ed22e8f2e29b6c4d2312dff3f680df258ffcfab4b2df912df711df2ff6df53f41f092df 36))) (by decide +kernel)
def Zge : List Zi := Zl Ze 512 9 (unB 67 0xc0209029e004068018200204750080d0030400408420101ac100102014840203400c020402cb804068018200204328080d00f008100a650101ac100102014ca0203400c020402b9004068018040805968080d003008100a6d010190000304004083c03400c10010200878068078280204028a40d0030500408051481a 15)
def Zpq : List Nat := [2991,3258,292,256,3006,15948036,333,3447,2799,3364,3994372,1171,2763,908,14641477,2291]
set_option maxHeartbeats 0 in
lemma Zpr : Zd Zg Zge := capStepP Zpq (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 435 (unW 0x450001ff7ca1df006b9c707e1f40c8f0e0707b57b7b9c5c7b17b7b020f007f54d0060639f50ab1e037f010e068f68fd5fbc8bfdf02004fbdf400cab0c09b210c10c4b04bdcadc0cbc8bfdf02422af40c0cab204b20aeb622af86b45cb6699ec040205eb6052f3c17f3c17f03c3c690cab0c09b210c10c4b04bdcadc0cbc0cf02422af40c0c000c104b04b00dcdc003c02402af400ab214b20760001ff6a8df622af06b00a52f652f08104b04b0e0eb6052f06906b01b5b4e007f007f066f0f0eb7b01f5eb67b7bf0f3c04f04f03c4d006f0f67bf0f7b8b06b4041f41f6c04010df08b006a0001ff20d7f0e00b90b5451af02ef0001ff00b0e0dcdc0b9eb5dc4010df5dcdc1af0dc2eb006c005ccfdf2e00b5dc0162df0b010df500e20ab2200220820df020227b23b9b103df052f0e0228bfdf030e0ad1df322ab0e201e23b9bd40001ff0201e2533df14052f28bfdf0a2d0001ff30bc9d1df32f31ef2f31efed044dc9b0cbab8df184eb52f3cdc83c3c72f31ef2f31efed04831f4dc9b0cb8eb31f131f4eb52fdc83c3c5 50))) (by decide +kernel)
def Zgf : List Zi := Zl Ze 512 9 (unB 69 0x40822588140406bc1401020148e0203460805004081a0101a3040042c040d0080d000c0209028680406bc1401020143402034025008100a1a0101a30700408050d0080d000c1001020bc04068c100a008105e02035e0a008100a2f0101a3158040805178080d000408220292c04068006080081092020346080085808490101a 15)
def Zps : List Nat := [1438,911,2763,256,3994372,1367,908,3006,333,3251,15948036,292,2291,14641412,3187,3173]
set_option maxHeartbeats 0 in
lemma Zpt : Zd Zg Zgf := capStepP Zps (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 279 (unW 0x45b0e25bf1f404e25b4c9c8d0e2055b12f545c2497df5b054d4b80df9bc0f5c209bab8df304f762dfa80dfc0f9b5c20abb801effcf6c01ef381f662df810001ffc0f9b5c33f33f20d011ef53fffedf381fa181df06b1af6c5bc0f0034c9c30cbf3cbf07b555b7b5c7b12f12f50dbf6c054d0dbfdbf0639f5980dfecc0f5c20f601ef9bbeddfaa01ef381f6b0001ff6ce8f829b4c9c2829bf601ef4cbf09b5cac01efac01ef46c4d81f81f52ff22df4f0df6cc0f23203cbf12f7c5e3f77fa011ef0d31ef0d31ef006b1af0020e01b0e057b7b01f104d7c2df007be22df7b880df9531ef5833dfab31f1d0001ff462df780df6a1df48ab8dfd3f362df5a1df6b1af1af0e8031fc10001ffd8f25bf1fab204c9c8d0022005b12f5ceb505b4d04f04f0050d31ef0d31ef006b1af0e020e01b009c09c57b9c104d6c2df07f00d22df911df0d31ef5e23df41f53f01f292df 42))) (by decide +kernel)
def Zgg : List Zi := Zl Ze 512 9 (unB 67 0xc0241020140406b040048204028080d003008a808050101ac1001150100a020358042c2a020140406801804121c028080d6130081038050101ad3001020700a020358e002040e0140406b07004081c028080d00000811b4050101ac5001020880a020340a002041101404068000040822028080d003008125e050101a 15)
def Zpu : List Nat := [292,3258,2991,2988,3006,906,3994372,1089,1171,14641477,2763,333,321,1367,15948036,2273]
set_option maxHeartbeats 0 in
lemma Zpv : Zd Zg Zgg := capStepP Zpu (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 324 (unW 0xa44090141f424edf420d7f1c4024064644931df01b33f1b33fab20de8df9c2df3fbc31df1b00c9f90141f1b401b0723df1b21b20e1f4d7f1c1b021b4064d0001ff61b354df18fe31df033f1b33f0ab20de8df8c2df3f50001ffd31df0041de8df01f53f392df5481df430013df355159c19c8d35c1c512fac0520f4506568d5058b0df0f03df21b1b9c20ab231fac5d90001ffa62df8b8df4ba20dd0c9c8d0cfac2e3f66e8df52f8b8df4bd03df210cf19c20cfac2fbf6a9f5f0df96f95f20dd19c8d3ac5e3f66e8df401e20220e08d200e402dc220e030e03c20e0232df350f096b9cc7f216b9cc0f8ddc3c50f50fc7f402946b9c204d8ff68df8d5dcdc449ceb03c3c589f07f4401e20220e08d2054500e2eb0050e020e00b53e0ec2008d0cb8d8d00ac01efac01ef0dc1c0dcdc0eb52f061c81c 39))) (by decide +kernel)
def Zgh : List Zi := Zl Ze 512 9 (unB 67 0x33102014040683a8042c04028080d01b0085808050101aca0010b0100a0203598c0216020140406b098042c04028080d00f00bb008050101a00601760100a0203403c02eb020140406801805d604028080d00300cc008050101a01e01298100a020358200253020140406801805cc04028080d00f0092808050101a 15)
def Zpw : List Nat := [911,256,2988,357,3006,3518,3169,3994372,2799,1171,15948036,2698,327,14641412,1107,333]
set_option maxHeartbeats 0 in
lemma Zpx : Zd Zg Zgh := capStepP Zpw (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 317 (unW 0xe240202202009c0542250200581f022e00b50bf0221df505b00594f41f0e23df0041f0553f0001f0792df500d5f50bf0121df505b00594f41f0c23df0041f05ff4df0001f0692df500d5f5f11df0ec29b33f41f033fc0f15c1c1c53f6dbdf3b40dfe11df011b1b001401f53f5592dfd10001ffd11df011b1b0014101f31fbe7dfffddf5492df01fa400410040041f40e001f03c3c0043d406b004141f040041f40e001f81f03c3c604811e0cb0041f080001f10f00805b1e0ec11e0cb0041f080001f81f10f06891f406b0041d7f0400f1f0e081f06041831ef1831ef004100400defdf3e04431df28c0001ff33f033fab20f1f01fac2df631df806b1e08109c009c9c00a23df009c0e09c81f10f0607f8811e0cb009c0e010f81f81f008 36))) (by decide +kernel)
def Zgi : List Zi := Zl Ze 512 9 (unB 72 0x1b0980408050101a00030980408050101a06930980408050101a06080980408050101a060a0980408050101a00036d80408050101a00035500408050101a06136800408050101a06e21c00408050101ac4030700408050101a32030700408050101a62030700408050101a06370700408050101a00031e80408050101900032e804080501019 15)
def Zpy : List Nat := [1431,3453,2728,256,357,3447,3994372,268,3006,14641477,2698,2991,2279,1178,1089,15948036]
set_option maxHeartbeats 0 in
lemma Zpz : Zd Zg Zgi := capStepP Zpy (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 306 (unW 0xbf0addb0df7e0245f001d0001ff00eb52d30001ffdf0001ff7c02d7e0001ff004d7cb32dfadcb0df2e06b1e021b001b00eb121b4066e0001ff604d7ca32df300001ff2c0df0e0447b4bf5a2df1c0df0e0abbc2df37cd40001ff0c0df8411b31fbc0001ff52b0001ff7e029b009b04cdc129b5c03c3c604d7c932dfa2d0df7e021b001b0eb12407c7c64d7c832dfbb0df06b9b1b910f8b8df5c0c8bfdf7dc65fbf7d20dfa796ff3f31ceb6f3f3e3f8f0df070dd1ddc0f03eb7c3e3f7cd30dfa01f3fdd196f3ed6f3f5e3f6f0dff3f96f17363e3f7c8b048b08b0406c04e4f0d50001ff408b0020062f3bf2204c0e0ebeb7f2df8b440b0e4020f3f0e0405b40e07c009d0001ffdd1df2d31ef018b010102d31ef01100e108b002004c0001ff12204c0e0dcdc6f2df8b0b44dcf0e1020e1edf0e0105b10e07c00532df1 40))) (by decide +kernel)
def Zgj : List Zi := Zl Ze 512 9 (unB 67 0x6c1401020140406b280280204028080d0036f00408050101a0063f008100a0203403c4a0102014040681a8940204028080d0311280408050101a00625008100a0203400dba010201404068019540204028080d00f1580408050101a06a2b008100a0203400e640102014040681904c0204028080d00f0980408050101a 15)
def ZpA : List Nat := [911,256,3388,357,3447,3006,3994372,3251,333,2799,15948036,2698,3258,908,2291,14641412]
set_option maxHeartbeats 0 in
lemma ZpB : Zd Zg Zgj := capStepP ZpA (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 387 (unW 0xbf8090df5088dcf5020ff0001ffebf07df94f55eb7c05c0001ff55272df55e80df1ec20c0f15ceb9bf0fdf3072df1a0df40946b40204dc1dcdc0dcdc44eb03c3c6f62df4cb2a0df8008986b840450001ff20533df8eb108031f9b88eb10f0686e62df8fd1df4409b20cb4108eb10f038830df2e4faf804b03df244dc04eb3c3c10fe1edfcafdf4e30df3e46ca03df24eded0eded4ff6df58f10f410ff3fed4ed008989440ec20cb4108eb10f0683a0df40946b45b5b040204dc1dcdc0dcdc5b4eb03c3c6d62df4cb4a0df8008986b85b5b0840520433df5eb1ebeb031f9b5b8eb10f07c7c6c62df8ed1df863f63f0440520cb51063feb10f038110001ff445b46bfaf9045245dc05beb3c3c10fe1edfccfdf4bf0001ff40e06b2e04d8feb17b7b27b7b40eb064689f7b47bb20df0adfb0df1e0245f002d0001ff0e087b7b27b7bd30001ff01fdf0001ffeb00fb7e0001ff004d7bd32df7badeb0df5e021b001b0e017b7b27b7b1b01f4eb074f7e0001ff004d7bc32df7b 47))) (by decide +kernel)
def Zgk : List Zi := Zl Ze 512 9 (unB 63 0xc1001048140406818280209028080d03009e812050101a0601049e40a020340c1438020140406818201c04028080d039a80408050101a0734008100a020340e660102014040681a4c0204028080d1b1400408050101a00dc008100a02034015c010201404068198c0204028080d540500408050101a 15)
def ZpC : List Nat := [292,2991,3388,256,2988,3006,15948036,2763,1171,2799,1107,3994372,333,2291,1178,14641477]
set_option maxHeartbeats 0 in
lemma ZpD : Zd Zg Zgk := capStepP ZpC (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 454 (unW 0xad681df0316b33b0001ff3733f33ab10371c57b7b42f133f7b37b7bed2df20f06368701ef10cf31bc3139f3590df53b40916b11dcf5015931f1e15520f06561551b0f5151f436b06c36c35b15b5b4c3e1f401c45b57b7b1d7f0e7b420f4063636d6df34c39f3581df776bfaf045b76b16b6c7306c1c75b7b11c1c77b52f20f77020f20f6739f7910001ff50cf952f6b0cf65610cf4b95c5c0cf014ce6f31f751a98dfa98df5c17f0cf8701ef5651fbffbf1b0f51aaf0df36b60689f133f0e3ab70117b7b02f33f3dd2df17fe3f360cf31fbffbf1138c40946b42041dcdc0403c3c607f4008989440ec20cb41dcdc0852f03c3c683d40946b45b5b0942041af105bf1f06ccfdf4640df40e06bc7f1e04d8f17b7b24064689f07f40bf0de31efde31ef1e0c7f1e094fd8f5eded94f94f03c3c089f07fa22445e2dc24778df0e40e23c2420df343224f32df3226b0e2446e255b4541e2420df5452250b5ac40df2e06b1e0f58df0e021b001b0017b7b21b406ef0001ff6007f4de32df0bf8190df5088dcf5020833df46f31f94f5546f05c0001ff55372df55 51))) (by decide +kernel)
def Zgl : List Zi := Zl Ze 512 9 (unB 67 0xc1001298100406801820024a020080d6080085894040101a0060800904080203400c1001150100406b040042c2a020080d0030400532040101a00613008103802034000100102088040680003c0209028080d00f0180412050101a12803008240a02034064060104814040681880c0209028080d0033d80412050101a 15)
def ZpE : List Nat := [2991,3518,2988,256,292,3006,3994372,2799,3429,15948036,2763,1113,2208,1171,1363,14641412]
set_option maxHeartbeats 0 in
lemma ZpF : Zd Zg Zgl := capStepP ZpE (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 414 (unW 0x531df44ab0cb25d0001ff41cbcb401f1240d2df03449bcbab29bcb14cb4b40401f1252f9b03052df721df441f1c53f992dfb31df44ab09b21b4141f1b41c4124fc2df0bc43468f43b041df3b1bab208d0001ff9b1b141f41b1b421b01c41b121b4d5c0001ff0bcbaf31b68ff42df560001ff141df4f23df101f53f75fd30001ff9531ef9531ef0ab002040de8df00100dc2df0e04a7c0dfaf0001ff5c4ab4b4b5c4b4b003e47fbdfacac2acac4ffddf5cdd0001ff5c04d4ac4ac0e244b41e2ab3e21e42e2420df343224d42df362f981df04b714b1001163f03001cbcf2e130020f0101074f1074f039f074f162f881df63f0104b4b7074b1e01dd01c1cad01c1c8f2df1020f20f6020f20f003039f3f20df0a405b5b106bfaf0440e035b1af01011c1c441af060620f20f56f0ccfdf3039f342f781df05b5b106b0704bc0f0035b00a0f30001ff01cd33df0060652f20f0367f0039f3f30df0091df405b5b106b016c4b0e035bed055060620f20f6c05039f5940df4e81df40716bc7f11301dd1c1e120f0646dd1dd4739f4 50))) (by decide +kernel)
def Zgm : List Zi := Zl Ze 512 9 (unB 71 0x15c08008100406a6018201401020080d32030402802040101a0c1044050040802034000c102500810040680018205601020080d0608050ac02040101a003203098040802034000c101300810040683040282601020080d0019018e002040101a0006130089c0802035300c10010b010040699018200216020080d0608220042c040101a 15)
def ZpG : List Nat := [1431,1438,357,3447,256,3994372,3002,333,14641477,2799,2728,2991,3518,908,14899460,3173]
set_option maxHeartbeats 0 in
lemma ZpH : Zd Zg Zgm := capStepP ZpG (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 297 (unW 0x26c0e2ab256f2e2446c2e21e4210f1e2420df3434652df3d90dfc0f00af0018df5fc8ffcfad4d0001ff3182dfc90df1c0f01c0001ff00ab9c8deb3f0001ff31f7c93082df990dfc0f6c9b5c29bababebebfcf38a0001ff9b20cbcb29bcbcb4cb40cb49b12cb10f9b03c3c3cba9b29bcbabcbabab24cb40cb49b12cb10f9b03cb452df890df4abebfcfeb0001ffc72dffbcc0df4e06b09c08d00eb0eb24bf4d7cc0f67fad0001ff00352dffbbc0df06c20fd0001ff9b1bab56f41b4006ceb4121b10f4d8a0001ff0bcad0001ff30252dfa40001ffdc0df6c4933df1bfcf62f3b0001ff710001ff00c0f0c0f1e04c9c04b4b8d05ceb04e2df907c17fc0f267f0fbf67f0067fa9c0df04c0ab06c404056f006ceb244eb10f4cba2df4c04d7c4c21dfc0f0fb06a0001ff18d7a0001ff53f42f1d2df3b21df1c0fab0fb09a0001ff41f8def2df53f7c93821dfc0fabab6c9b5c29bffedf53f3 43))) (by decide +kernel)
def Zgn : List Zi := Zl Ze 512 9 (unB 58 0x183802090280ac1c01048100a0280182802090281a006080082404068018201c040101a0460800810040680d82002040101a 7)
def ZpI : List Nat := [2178,2279,2208,3258,2991,256,15948036,333,3006,357,3994372,3251,2811,908,3173,2763]
set_option maxHeartbeats 0 in
lemma ZpJ : Zd Zg Zgn := capStepP ZpI (by decide +kernel) Zt (Zk 43 808 0 (Zb Zh 271 (unW 0xaff0dfaa91df8c20f73b51fa14742b74c2f1b1fe4fb1f29f7a3b5db1f1474f9f45f42b713f4a10e4e33dfef0df7991df450f50f2e6df117c0e1e3f1141420f101dd1dd062f1443df04f4c4c43e141af90dfa2cf591131f1470e1e5f1d33df0e50e145120f139f1b0f2e1b0f11b0f1a591df3311ab13732c0001ff711375f3ce2df3e120f11bc2e1bc139f1bc1acf0df50f50f0e3ab73bc74e13daf3ae2dfa97df2e1ad7df11bc11bc1e1a97df1bc1240df2de31efde31ef0220220022edf22094f0022ed2258f42f94fff6dfd23df0020022030068f0852df30bf2de31efde31ef0220220022edf22094f00eb2ed22eb42f94fff6dfc23df007c00220300eb0752df3 33))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxS : List Zi := (((((Zig ++ Zih) ++ (Zii ++ (Zij ++ Zik))) ++ ((Zil ++ (Zim ++ Zin)) ++ (Zio ++ (Zip ++ ZfG)))) ++ (((ZfH ++ ZfI) ++ (ZfJ ++ (ZfK ++ ZfL))) ++ ((ZfM ++ (ZfN ++ ZfO)) ++ (ZfP ++ (ZfQ ++ ZfR))))) ++ ((((ZfS ++ ZfT) ++ (ZfU ++ (ZfV ++ ZfW))) ++ ((ZfX ++ (ZfY ++ ZfZ)) ++ (Zga ++ (Zgb ++ Zgc)))) ++ (((Zgd ++ Zge) ++ (Zgf ++ (Zgg ++ Zgh))) ++ ((Zgi ++ (Zgj ++ Zgk)) ++ (Zgl ++ (Zgm ++ Zgn))))))
set_option maxRecDepth 16384 in
lemma Zab : Zd Zg ZxS := (Za (Za (Za (Za (Za ZrQ ZrS) (Za ZrU (Za ZrW ZrY))) (Za (Za Zsa (Za Zsc Zse)) (Za Zsg (Za Zsi Zov)))) (Za (Za (Za Zox Zoz) (Za ZoB (Za ZoD ZoF))) (Za (Za ZoH (Za ZoJ ZoL)) (Za ZoN (Za ZoP ZoR))))) (Za (Za (Za (Za ZoT ZoV) (Za ZoX (Za ZoZ Zpb))) (Za (Za Zpd (Za Zpf Zph)) (Za Zpj (Za Zpl Zpn)))) (Za (Za (Za Zpp Zpr) (Za Zpt (Za Zpv Zpx))) (Za (Za Zpz (Za ZpB ZpD)) (Za ZpF (Za ZpH ZpJ))))))
def Zgo : List Zi := Zl Ze 512 10 (unB 71 0x780c0204028080c0799018040805010180f6203008100a020301e0c100102014040603c18280204028080c0783008103805010180f06010201434020301e0c020402808200603c18040805010480c0780018040805010182e86010b0100a020305d00060102014040606218280204028080c0c4001804080501018728003008100a02030f9 15)
def ZpK : List Nat := [3258,2291,906,7926532,292,926,333,2763,321,2988,911,14641477,2279,3364,3251,2208]
set_option maxHeartbeats 0 in
lemma ZpL : Zd Zg Zgo := capStepP ZpK (by decide +kernel) Zab (Zk 43 652 0 (Zb Zh 867 (unW 0xc21ef0c21eff7ff7fa1fa1f97f011e017ddf1e01070f70f2d070f70f390df110060610074f0e011e0446df2e06060e074f0311692df030e0f7ff7fa1fa1f0dbdb10011f11f0044f0036addf0a0f4f070fd90df0100606b14df032f0030e067f00446df2e06061e08bf3492df032e0f20df0f7ff7fa1fa1f0dbdb10e060f0e03e1f055100606060f060f051e085bdf0e060f060f8bf5392df050e0f7ff7fa1fa1f031e103384f101170f5a13090df13110636cdfdf1a6f3e1bc31446df1003223636c2f131192df130223bc03830df5f7ff7fa1fa1f09110501596d1e155151106562e150e19511092df15155f7ff7fa1fa1f30990df355db1db511f011f370f5f8fd2f053587f54515065655446df500591f506f45020f7ff7fa1fa1f060f44f003303af03af070f70f0e50060f060f051e0100606446df0e060f060f03f5242df0502050205606f7ff7fa1fa1f8ccc5e4fe1f05970f70f070f0b90df1cc030b14df932f9cc9cc9cc9446df901906968b09991f9512dfcc9020191696f7ff7f1ea1f0026f00573fd2f053b0e0a90df0e7f0e7f1e0f0f0e0d0f0d0f85bdf001006060091ff0f8c0f0f07c1df0f0f010f0f606aa12b22f112b1b1f98fadb1f1e7f2b10b70f29f06f0b12b1bf3131ef2b10b73f3b12b112b0e12b1cf126f2b3b0b83f142f2bada5f0b3131ef12b12b3b810b5a5f90b5112b22f112b18502f2d10b5fb5e7f2b1570f90b511bf4131ef2b1573f5151e106f0b2b52b0e151cf10b595410b2b50b5112b15aa1a0e142fa7fad51f151f149f0b2cf9f2c0b6dae21ef9b21ef113f0b2c1b9f0b2ca1fb2e1a2c13ba3bd9f51f0b9b21ef3ba1dafabf0bae21ef1a4f10b0b53d9b1f81410b51e1850b5a7f5b1f62f14149f52c96d6531ef1d21ef10b52c1b9f52c51511a0bfb52e152c1fb0b51f5950b44150b5110b158b08b060f08c08b003b21e0e1fae21efa8b49f0ba0b020060f00a1e089bdf0af20df8b0db662dfdb8b1e08b0ae21ef8b8b008b01014bdfed21ef6331ef012b08b003b203af0e01d1d8c8b2c3b12bfeedf0200d4f00103fdf1e01d0b20df2b6331ef0db8b0001ffdb8b0ed21ef008b01dd22df1d8b080f00 99))) (by decide +kernel)
def Zgp : List Zi := Zl Ze 512 10 (unB 60 0x30700408050101e30091408050101e30089c08050101e30085808050101e30082408050101e30081038050101e3008105a050101e3008100a1a0101e3008100a4b0101e3008100a020801e3008100a021081e3008100a020901e30500408050301e30400408020301ef008100a020301e 15)
def ZpM : List Nat := [1438,2698,2291,2279,7926532,908,2991,256,926,10385668,3193,357,1171,2208,3364,15948036]
set_option maxHeartbeats 0 in
lemma ZpN : Zd Zg Zgp := capStepP ZpM (by decide +kernel) Zab (Zk 43 652 0 (Zb Zh 856 (unW 0xac50df14f0d14f02fa5f73b02ff4f129f106f7fcfc112bddf1fc10af140001fff5f2b0001ff010001ff775fc8fb8fad140f54f17c0001ff2c0df2d8c0001ff0b830001ff2b78c0001ffec0001ffd30001ff1a4f1bc0001ff4a0dfa6fdfa6fdf14f66a37df0e6a5b2df0e659f6697f0d2e1fcfcdb2e10d911db16a0001ff1540001ff0e140f114911db1051df10b2e14020001ff14f973d11a6fdfa6fdff50001ff161eb0001ff11760001ff7fb010d060f260001ff60f0560001ff3103af001fc06addf040f06f0001ff340f0fb3df12b001c0dfd41df410b35d02bfc040f3c20001ff014f033d1e50001ff360421df2b06addf340f0260df0b2d810b5340001ff90b51109f2b112b185baf9a0001ff10b5850001ff540f2b22f173f590b511bf12b1573f514f95850001ff1321df2b155a300001ffafb10d4850001ff7f9f4112d2b2b179f12b1d90001ff320001ff1c0001ff6af10af4d20001ff740f40f4e0001ff2b2b140c0df9a0001ff411e2b321df2b2b142a0df14f624f65b2df66e36df3e62d34394fc40b58ca30001ff0b30b5db1db40b5143c1f5331df3540f35f8f590b545f8f4d2facf0b514f353d5ad455c1f53b38c387ffbfc87f0d3e40001ff5c6f3db1db5eaf3153d20001ff52f0001ff356addf355fb0dfa41df542f587f0b52b55f40001ff514f680f659f1e680f6a34df0e63b09060f08cfc044f0d91f0940001ff3040f0037f3103af1c0001ff3af0100eb0df9941df5c6f50c1f50f8ff8f0b5540001ff014f0591f551f83f054f5013f56010db10017ddf1fc0e084f1530001ff140f002e0001ff0d101010100db0df11db110506f0001ff10b11014f051db129f105059f59fe90001ff160a893b895dfccc808f95d5d91f40f54fcce1f0d0b937f9b5f9cccc9af00001ff37f81909fa4f09f8190d0001ff8950001ff9fb9983f9b1fa9b1f92b96911db2e1fc1fba11db140f114b6f6d10b0e14100001ffc9f0d5e17c0001ff4bf1e114f3d78c112d11a4f72b1615d091f00e4ffc0a00ad83f062f0e0a29f06f529f73f50d2f210001ff0b55f0001ff0d42f0f00001ff0ae0001ffd20001ff104d0001ff01014f0f0f83ff0fb1f54f01f0001ff502b560ac10001ff593e1fc11fc1d90df0e50e140f1e1b0f1446df101b0f8e1b0f149f49f14fb0f2c52c0e14b2df1b0f12c1b9f52c5332e140f1e1fc133b3290df4e1bc0e1bc1cdedf19bf4e1446df0e114f214f3bc323bc38c1bc0e13b2df1bc0e10c21ef0c21ef0fc015ddf1fc0e011040f0e0890df1e10301074f0100e10101074f0446df10014f014f074f31e1792df174f1002300 119))) (by decide +kernel)
def Zgq : List Zi := Zl Ze 512 10 (unB 67 0x18280204028080c3ab0081038050101875601020140410030ea0000305004080503c000060800810040780000c0209028080f0000780408050101e01e03008100a0203c0d4060102014040780c80c0204028080f0310180408050101e0a203008100a0203c00c50010201404078018200204028080f0030500408050101e 15)
def ZpO : List Nat := [3518,3006,386,292,3251,7926532,2468,333,911,2763,10385668,2799,1089,908,256,15948036]
set_option maxHeartbeats 0 in
lemma ZpP : Zd Zg Zgq := capStepP ZpO (by decide +kernel) Zab (Zk 43 652 0 (Zb Zh 782 (unW 0xe30df5091e0f1035f920135f40f11f49f2c6d0e12cb9f2c71f0656e2f118b3df112cb0f5132f932f50b55656d82df150e1b9f5b9f2c52c00d51df0221011f011f0240f11fb9fd2f0071f500626a34df001d532f032f0a6fd42dfa6f0e01d51d2e03d40f11fe1f002c1d2c8c100f51df09032f71f908b3df001d9071f71f632f032f0a6f360001ffa6f0e01d91d0f22df90606ac30df0bf4faa6d1a10b119b6df162fa0b61fd6fb1f2d9b6df183f11f151fb0fe2fa5f1a4f3b15db0f42f08f3ba84f12d142f26f11bdedf17f0001ffc00001ffd31df61fcb0df0a0001fffbbdedf154f1fbbcc31dfe80dfbc75fa7f1b5f531df1ac70dfa02ff4fa4ff4f02f08ffc0001ff610001fff90001ff6cf030001ff6cf11f720001ff3e0001ff8c0df0afee0001ff610001ff2f0001ffacf7c0001ff61faa0dfe5edf66e2f6b2dfe2f2e60c21ef0c21ef0d1197f10df10001ffea0001ffc6f97f10af11f10d0d0df4c0001ffc6f97f164f17c0001ff61fb10001ff0d74fa8bdfe50001ff13bf64f1ad74f0c21ef0c21ef97f0d110d0100d0101e2f00d0ad00d0910001ff04f0001ff3e2f0011f00b0b1f80d07c0df8ac0001ff87dedf180361f00d0630d074f3e2fd50001ff13bf6f0df030b20df0d0d0110d0114bdf2b1012b00d0020001ff00d004f0001ff300feedf00b0a0dad406c0df8ac0001ff412bfeedf0361f00d080f80f630d4f3e2fe50001ff113f2b0300d010d0d00d0d011f11f100d00fb0001ff044f0da10001ff05f0001ff30034f34f11f00b0a0dbc0df80d08451df802f80361f61f420001ff00d071f71f630d03e2fe50001ff37b0001ff5f0df0367f0030df0b0b0140d040b010060f0400b0120001ff00d007b0001ff30011f0e1f0d0b90b5473f50561f0060f5e2fe50001ff5b5f40500d0190d090d010014f03bf00d0120001ff00d00af0001ff30011f00b02b905c0df9351df9c10001ff90361f0a3bdf0e6e2f6f2f666edf66edf0e6f2f660d2e1e0f1111f1fb6df0e10c0001ffe30001ff8d0001ff2e117ddf1111f14d90001ff0b5e111f1461fe00001ff3d76af180f80f612bddf110c0001ff118bf70d303f3c2f3e0f131aa0001ff32b130001ff0e1bdfdf12e0001ff362f384f1d10001ff14f0001ff311f111f13b1f0b361f61faab0dffb0001ffc6fbdfdf1940001ff1331df361f61fade00001ff33811df36d80df63b8ff50001ff179f340001ff1131df3bc3b30df0b0b503f9cb0001ff8e0f1410b50e135f1850b5e10001ff57a0001ff8c0001ff35f1411f10b58af96d10b10b5110b5a20001ff595e2ff50001ff1721df4155 119))) (by decide +kernel)
def Zgr : List Zi := Zl Ze 512 10 (unB 71 0xc80c0204028080c4cb101804080501018990601020700a02031320c020402868040626418040805010400c4c83008100a02090189900000180408050107a0006010b0100a020f4000006010201404348001804081c02808690601020700a02030d20032030081004061d4000c1001020080c3a8007804080501018750608008100a02030ea 15)
def ZpQ : List Nat := [1438,3364,2698,15948036,1367,386,357,2728,3193,2991,3994372,926,1171,2799,14641412,333]
set_option maxHeartbeats 0 in
lemma ZpR : Zd Zg Zgr := capStepP ZpQ (by decide +kernel) Zab (Zk 43 652 0 (Zb Zh 705 (unW 0xdbdb10011f11f0044f003db34f02c2cd71df0e060680f80f66f8b6df0080f67f0030e06063e0203083130df00dbdb10e060f0d0fd0f003dbe1f0549f61ff8fd0f060614f80f8b6df0080f089bdf50e06063e0205049f549f50c0e71df355db1db500cdbf8f1d70fd2f0580f8b6df0c080f0656570f570f20550c0225656225051d51d060f44f003db40f303af03af05d0ff8ff8f5014f80f8b6df0080fb2f0080f80f653e0205020560655cb45cbdbe1f051d70f2c2cd0f17ddfcb17ddf109f409f03080f80f66f8b6dfcc080f970f970f080f80f68b099cc0360001ff29091d91d332df9969600d0f1bd0fd0fdb0d0f0e2cd2f05730001ff0e01b0e080f8b6df0080fb2fd0f0d0f2cf0f06063e0a10001ff0f0fd0f0d0f2c52cf0fe22df0f0f606aa1feedf2b11fc15d08f5daddb12b11f10b70f6afdaf0b12b61f61ffc170f0bd0fd61df14f66e2f4e61cf0e6360df0bfb810b554f90b51109f2b112b185ad2ddb10b5d0fd0f03f52b22f1570f90b511bf12b170f5d0f514f95e2fe4f175f2b1551cf52b53b28c287f3d87f22ad2dba287f2a0ba0b87f2d0fc2f66e2f6e62e24422a2e2db3ddb0e287f2e2db0e2f8f2251d470f54d2f20b0e2e2fad54522570f0b70f520161df0e2db0cdb202dbf8f1d70fd2f05228b6df87f8f6df54522022570f570f02e2f920001ffe2f54020570f570f00db1e040f011f4e02c2cd0f1e09220df00a6fdfa6fdf0e0a6fdf044f08f6df067f2e067f0044f044f09bf5a2dfa6f0e034f3e021010040f210100a2d0fb51df0e10a6fdf1e0bc1a6f00e10e0bc120bc09bf1a6f1101010abcbc0e015ddf2e01097f040f0e01d0a8bdf110e0d0f1e0817df011e08b3df1e074f2e0c18df1c18df4e0132df9e084f1e02a51df20a6fdf0626a6f10a48df00300a6f1a6f0e0032df0 83))) (by decide +kernel)
def Zgs : List Zi := Zl Ze 512 10 (unB 67 0x3c0204028080d3680000c020402809370030400408020316201e010201404062c58200204028080c58b05004080501018b1601020700a0203162000030400408020ac00006010201404158018200204028082b00304004080203056c10010201404060ac000060102014041f8018280204028083f60a008100a020307e 15)
def ZpS : List Nat := [1438,3447,292,3006,256,15948036,3193,2728,1431,3429,2698,10385668,2799,3994372,268,911]
set_option maxHeartbeats 0 in
lemma ZpT : Zd Zg Zgs := capStepP ZpS (by decide +kernel) Zab (Zk 43 652 0 (Zb Zh 628 (unW 0x3e01097f1e01d0111e0b14df4e080f2e074f0e018e074f08b0e0f8b008c0e03b2db1e070f8b0ba0b020f2ff2f14f4e671f1e6021084f1002101001d9b25b1df0e10b14df2100bc1010e0bc120bc3100e1010632df0bc33e01097f1e01d0119e071f0074f0e018e074f1e0e0f3e084f1e01d24b1df20b14df0e0626071f71f030e06260100200bc0e03140df5091e0f1035f20135f2c6d0e12cb14df110656e2f71fb0f51050656e2f1e2f0e10e52c52c0e0f0ec022db1db00c1f2dbc1f1d1d70fd2f00b14df0e062671f71fc1f70f570f052e06260c1f0c1f01d51d3b225d284f12140f262f0e121d3bc1f2d6f3b18c1f2ff2f32f2bc3b142f10a1dfe80dfbcf4f2e0f120e13b2206f2db140f2121da5ffb162f1c1f2f4ff2ff2f32f5e671f1e63e2e0f2e25d212111e284f11e21221d0e208f2fb102f12208f2f2ff2f32f22fb1fb12271f71fbc2f91dfd80df3a221284f12140f21e121dac1f2691df1e132f232f2bc18b3df2127e1bc132f232f2bc35e1532dfbcbc3022e0f21202284f10211d2a2491df32f232f0e201e10e2bc211332f032f20e100e210118f3aae0f1a11db1ad26f5d51fdb1fb10b70fa0bdb10b10b481dff2ff2f14f66e2f2e671f1e6040df0b0b53d95d8e0f1410b50e135f1850b526f5ad3b35f14152c96d10b10b5152c5f2ff2f14f95e2f7b0001ff141571f55251df0bb0f5b6f5591e0f1135f55135f2c6d0e12cb14df132f50e1e2f1e2f1e151b0f5114f914f5e2f1e2f0e1551e1 69))) (by decide +kernel)
def Zgt : List Zi := Zl Ze 512 10 (unB 67 0xc10010200824068018044e04010480d0030081038020901a01e0102014041203406c0204028082406b140040805010480d608008100a020901ac140102014041203584c0204028082406b009140805010480d6010b0100a020901ac02040e01404120358040805010402406b008100a02108480d003008100a024b01a 15)
def ZpU : List Nat := [911,1438,2763,3429,15948036,256,292,3251,3193,926,2728,10385668,1107,3994372,333,2811]
set_option maxHeartbeats 0 in
lemma ZpV : Zd Zg Zgt := capStepP ZpU (by decide +kernel) Zab (Zk 43 652 0 (Zb Zh 568 (unW 0x28c01b00b1f275f01b00a0b2f9f3b1bfc1df00b2df28af0ab1df07a2df0d1df10a92df010e0b2f05d491df01b0e0d90001ff090df10bc3e060f06d1df0db0fefdf3e0440b1e06addf6addf0040f04a2df040f040f4e0b2f2e0ca0df06addf040f0a040040e00b20b2db40b20b5bdf0d2f9a08df5d2f436ddf5d2f034f34fcc1df0c1f0992dfa5fc1f040f0c1f1e0500b2f00b5af3df0d2f0bd2f534f0c1f5e0f5f5e0f4f1b00d2f0dc1df08b2e055edf472df55edf7e097f0e0b2f0e09a0df2e06d21ef0e0db5e0b8f4e05d6f00d2f0cc1df0372df5e071f2e0b2f0e08a0df5e0fb6df0e06d1df4001b0561f61f1b1bd2f048c0e0882df41e01b1e080f80f0b2f7a0df8e0bdedf1e02eb1dfa08df0220e0072df1e0991df20e04e0001ff00240df503d26f5035f80b5201d1df449f9b6df1b55a08df5513f855f62df1410481df5f0fb2f7d0001ff5515a850df1e057edf57edf2e0fb45f00b5f0053ba7fd2f0bc1df372df6e0a181df00b2f5a0df0097f00db0e01bdb2d1df1b0e0db49f49f51bd2f048b0e01bdb0dbd62df1b3e08f6df00b2ffb0001ff00460df50e051b09f00fc1df0b50e022f05f47df0036ddf05fb0e0f52df0022f022f0c20001ff500b2f1cf51e01c1df022db1bdb1e022e059b0020e0f42df1e0261df21e0fa0df54e091f0a0fdf009b0d2f0983f1b09f009f0730001ff0808b0e0312df0e08b8b1e032fb2fa0a0df2e01bdb1b26f1bdb49b9b6df1b561fd2f9b4000e1b05bf21b05a0001ff320dfa50001ff9b5a0001ff1b840001ff1416b0001ff1beb1df010dbb2f89bdff90df0f0f177e0ab1df0040f1e059b001d1dc1f0057edfe62df57edf0e05701ef05701ef6e0b2f0e03f0001ff0f2ff2f0060 79))) (by decide +kernel)
def Zgu : List Zi := Zl Ze 512 10 (unB 71 0x1804085c02808200680008100a1a010400d06010201496020801a00060800810040d034000c0204028081a0683040040805010340d0003050100a021081a640601020140421035880c020402808420683008103805010840d06010201434021081a0c0204028082021034000c0204028095e068001804081c028480d00190180408020901a 15)
def ZpW : List Nat := [3251,3453,3364,292,15948036,1178,911,256,2208,2799,3994372,1089,2763,3006,908,14641412]
set_option maxHeartbeats 0 in
lemma ZpX : Zd Zg Zgu := capStepP ZpW (by decide +kernel) Zab (Zk 43 652 0 (Zb Zh 736 (unW 0x22fc0ec0e2cb20ec0e234fe1f022c1d22c2c8b2c2c88ec09f809f0ec0932f071f71f991d8038cfc0f4f2040f002d20050001ff002c59b51d0c1f22c0e1f20b20f4fec909fec60f0e7bdf2ec20842df2ec200500b2f00f2ff2f32f001d0eb0df5060f5e2fe2f0017ddffc084fcb08b2e0e1f002c2c35f1d2cb9fb9f90e2fcbe2f109f009f0e0ebf080e032fdb59f59f001ddb0df002d223d284f1b21b42f262f1b1bfc1b23bd9fd2f283f242ffb1b73fbf1df1b1b2df2b8f2a6e1df7a2dfdf1df11bd92df5c0001ff11b2b8fb2f25d691df9bf1e1b89bdf1baa0001ff2d11b3bfbbc980df6af21b21b1bfc1b51f22fb21bdaf21b23b460001ffb6f3b1b73fe4f1bd2f2baf2940001ff8b0f5f2ec5e1df272dfd10001ff11b5e0001ffe4f01b123bf2042f2ad0001ff1e1bb2f2a51df89bdf1baa0001ff5d01b6fb6880df0e2e0f25bf21bfc2284f1b221b1e27c0001ff73f0e2fb1df20223cf1452df00e2b6f0eaf25d2bafa6f2b51df89bdfda0001ff0fba80df31d21ef1d21ef591e1fc180e511f6ddf56d96d19b6df16d59b6df511e0f1135f0e135f1e10b2e1af6df16d0b6d1e2f119b19b41220df220dffc44f0e9b34f4a9bf90001ff320df6d9b8db1df009b19b1009bec220df0229b0171f71f732f220df1d7b0df03230df44144fcfc160f4fc48a0001ff320df4e1f9b4f6ddf4573ff8f000e4022401750001ff4760f89bdf4050c0cfc4cf0001ff9b40c10c11f111fc1f0cc1ff8f6d0c51dd2f9b4200e0c0220c01361df40cc1f1d4059b60f99ffc44f0e9b40f9b1419b6d9b5c1ff8ff8f49b009b999f0229b0229b00160fb2ff2ff2f171d4b0df05cb4cbfc9bcbe1f9b46dcb91d9bb40001ffcb8109f409f19b9b8b0cb9cb0712df2cb08b8bcb19132f1d3b0df17091e0fc00fc0e0ad1df0e011f002c02c44f47df0e7f6e0672df0e0e7f0e7f9e0fc0e02c02b0df0e064e0fc002c2c202c2273f011f0b5bdf0d2f0a08df0d2f036ddf0d2f0f8ff8f0e0b9f00e7f01d4e02c020af3df0d2f01dce0fc0e02c0e02c02c8db1df73f3e08a2df00e7f034f0b2f071f0814df3e02c0ea0df1e0 97))) (by decide +kernel)
def Zgv : List Zi := Zl Ze 512 10 (unB 67 0xc02040280852068018040805011580d003008100a021001a0060800810041003403c020402808200681a8040805010400d031008100a020801ac50010201404100358200204028082006b050040805010400d625008100a020801ac02270201404100358042c04028082006b0094c0805010400d601020700a020801a 15)
def ZpY : List Nat := [391,3518,256,3006,357,15948036,2799,333,3251,1089,908,10385668,1107,3994372,3193,2991]
set_option maxHeartbeats 0 in
lemma ZpZ : Zd Zg Zgv := capStepP ZpY (by decide +kernel) Zab (Zk 43 652 0 (Zb Zh 738 (unW 0x8b08b8b00cb003d03d20e0e1f08b08be20001ff8cb81d0200108b0cc8be90001ff81cbd52df800220e066f00cb1e01d08b0001ff790df0069b8b04d4f00400d4f0420001ff20e0e1f0d4f0cc41d4cc401d20d4f0d4f0cccc082df414cc400220e066f0042e0adc0dfcccc006cc8b08b8b00a003d05c0001ff20e0a0fdf08b08b8a930001ff420001ff802208b08b0cc8bf72df81100001ffa52df800220e066f00d71df2e0a4bfa5d0071f71f6f80df203f2a284fcb5d2cb2c2fcbcbbdedfcbe1f2fa0001ff223b150001ffabdedfcb3b0001ffcb227e1df9b62f9b84f184fcb0a2dfbf0001ff1cb266f9b2ad2cf9bf2ecb4bf490df1cbbc9b8b00cb97f0029f0120001ff297f0e08b08b897fcb80205a0001ff897f197fec952df800220e066f0817df0cb2e079f7e0001ff0074fecc20df8b8b044cc0029f0120001ff20e08b01e4020d72df8d4f4d4f40022d4f0066f0042e06c0dfcc28ddf0d4fcc330df8b8b048b0040029f0120001ff20e0a0fdf5e1f4366df5e1f0e1f2a0fdf01f0001ff860f4d4f460f02260f0066f8b66f0051e0a0fdf0e1f0be1f514f060f58b049cbe0f411ffb6dfcc0000001ff20cb17ddfe1f0491d1dcbcbb82df48119cbe0f1e0f40920df066f092bddf4c0df070ec0e2e0f22cc20bdfdf2f90001ff2284fcb02cbe1f0223b2ba0001ffbdfdf20c1df0e2ec299be0f1e0f852df00e2d90001ff09b66f01c0001ff29a6f2c51df3c0df03340df98b0598e0f49035f520b12df35fa0fdf956dcb99b9f8e0f1e0f418566f0581df99e2f02f99158b08989880e2fec209be2fe1fec898b8ecec98ec8ec66f09e2f88ec00ec0020040f40f02fb3df00e1f002009b12023e040f040f66f0040fcd0001ff00560df988b0599cb422fcc5a12df2022f366df0591bf09081422f022f8066f0e61df0e90905670df88cc0498cb49ccec912df2009fe1f049cccc84cc098066f09cc80cc220ec0e2cb20c1fc1f22c1fe1f02b9f1dd2f0980c402c1f0c1f66f0461df29c1f1d905 92))) (by decide +kernel)
def Zgw : List Zi := Zl Ze 512 10 (unB 67 0x3c020402868040680c80408050d0080d628008100a1a0101ac14010201434020358042c040286804068018040805178080d60a008100a2f0101a00608020149602035804081c0292c04068018040805248080d6010b0100a490101a0060102015d40203400c020402cdc04068018040805328080d00f008100a021481a 15)
def Zqa : List Nat := [391,2811,2243,3258,3994372,333,256,908,3364,3447,15948036,292,3251,926,906,10385668]
set_option maxHeartbeats 0 in
lemma Zqb : Zd Zg Zgw := capStepP Zqa (by decide +kernel) Zab (Zk 43 652 0 (Zb Zh 762 (unW 0xd4f1e044f1e021e020e03dfdf03af1e0460001ff0142df9b0e02c021e060f0e024f00b2f00f2ff2f2e0cd0df0e0db0d4f011f0e02044f068ddf044f02003dfdf03af0e02c2c022df059b00e7bdf02c2c44f020e071f71f60f0e024f00814df044f0f2ff2f32f0e0bd0df0d4f0d4f00d4f11ffb6df0044f1e099f3d7df241e057edf99f57edf03af03af0b02df51d1d99f99f11f2c4060f0024f24f017dfb2ff2ff2f00ad0df540df50ec9503fd4f5035f44f9520340001ff25205057edf182df57edf13af43af12c2c56d9b552c52c2c560f0eb0001ff5524fb2ff2ff2f15941df55760df500ec0559bd4f22f044f00260001ff00e7f162df0251e05701ef05701ef073f551bf0073f36edf36edf5060f0071df5024f24f0b2ff2ff2f001cf5580df1e0d4f0e0db1e0c40001ff2e08b2e0272df0e03d7df03d7df1e02c0561f61fdb1b73f000b02c0102c2c3e024f00b2f1e060061f7d0df61f0acf5480df508c8cd4f5035f80b55a30001ff4b6f855f62df13d7df43d7df12c6d1b0e52c12c2c50eb0001ff5524fb2f154f0001ff550db0d4f0e0db0db017edf084f084f0bdedf1e03d7df1e0261f61fdb20084f02c2cbdedf3e0db2db024f009bf084f059f59fa6f0e04d0df00dbd4fdb0a32df022db1db011f011f34f84f20c1f20e03d7df03d7df0dbd2f0050db24f0561df2034f59f59f005780df1e0d4f011f4e0530001ff00fb3df0e7f008b2e0482df0e0e7f0e7f0e061f002c51b02c2c11f00b02c0102c2c3e024f24f017df00b2f1e0602c0de0001ff0060001ff5680df1e051bd4f22f008bf0b50e7f0e7ffb0e0062df0e7f0e7f073f51bf00573f173f73f00f61df5024f24f0b2f001cf50e0d4f1e034f0051f7e019e0589bdf41cf0e089bdf01e624f66b2f6e685bdf0e60e1d4f1e134f852e105ec93e101250552c93e152c51e624f66b2fae68c00cd4f000c034f003b42f2e0ec90b510c87f5fc0fc0250e01d951d0c87f505001e624f6634f6e6446df0e68b00cb034f03d03d20e0e1f08b0c20001ff8cb81d02000a0001ff81cbe52df80034f234f20032f0e0cb24f00b2f001d08b0001ffde0001ff0074f9b 98))) (by decide +kernel)
def Zgx : List Zi := Zl Ze 512 10 (unB 67 0xc02049c81404068018040822028080d0000081044050101a002040e0880a0203400c0204180140406801804088e028080d6010207162050101a00601024e00a0203400c0204308140406801804082d028080d00f008100a470101a00601020148e0203400c020402a68040680180408053f0080d00304004081a0101a 15)
def Zqc : List Nat := [911,3388,2988,3169,2243,3006,3994372,1113,1367,256,3251,14641477,2799,2698,15948036,357]
set_option maxHeartbeats 0 in
lemma Zqd : Zd Zg Zgx := capStepP Zqc (by decide +kernel) Zab (Zk 43 652 0 (Zb Zh 770 (unW 0x80df220e0f2004fc0e03d2e210e200200220e0220e0e1f20b2e201ef5422f5f8f022e051e0626200e201ef00b520e0fe0fec220ec0a42dffc02210e2002020220e0220020ec299b22f9022cc222c020ec0031e0620e0de0df3340001fffc610dff9f2ec2eced0001ff2bd0001ff2610df220be90001ff22f0b610df2ec22c3c0001ff610df1a0001ff610df610df2ec21f0001ff610df6cf990df4fc422642df0e2610df7e2c1f22c1f25422f5422d2f20b2610df545225d2161df1e2c1f250b522e0f0e21fc102e210e204e210e210e21122f112261f61fba0001ff0e261f61f9c1df0e21e1026260e2121ae0001ff1180df0b10e0f1001fc0e0ec93e11e0110e02500e201ef090e122f122f1052e011e060b610e0b41df0b112db0cfc2642df3e2120220c0c1f0e2c1f0e20522f50cd2f24db2d00001ff20c05c1f400e0f1e0fc4e0db1db5e020e034f0e059b22f1e02c2c3b002c2c00f2f6671f0e680f0e671f71f0e671f71f2e620e0f2001fcfcdb0e01e2db1db0e211f011f0202022db1db02010021db122f102261f61fdaf0e22c2ca0f2f6659f59fa6f0e680f6e6a48df3e620e0f2000cfc0e01e210e20e020220034f00250c22f502261f61f12261f61f120001ff0f2f6659f0e680f5e6a34df3e60fc00fc044f0e020040f0025e01d1dabf0542df9b22f00c1f02c0201d1d5e0b2f0059f59f2e04e0df0e0db1e0fc044f1e020040f0012e025e0f02df059b22f00c1f02c0201d1d5e0b2f0059f59f006001e0001ff0280df0e0e0f3e044f1e022e012e025e0e02df0599f22f00c1f02c026e0b2f1e0600fd0001ff0380df0e0e0f1e0fc044f1e022e08b2e025e02c2cfa0001ff02c5ed1df22f02c0202c0202c2c5e0b2f1e0602c01e0df044f02022084f20040f22099ffcfcbdfdf02284f184f020100840001ff2c1f261f2abdfdf9b22f342df022ab1df0e0b2f022a6f0300f2ff2f20bc00fd0df3 88))) (by decide +kernel)
def Zdy : List Zi := Zl Ze 512 10 (unB 70 0x300ac008050101a000c02e7020140406800f0085808050101a780c0216020140406b2030085808050101a1820021602014040680030094c08050101a000c024a02014040686010b12808050101a000c02990201404068003040045c050101a003c02040e014040686280081038050101a18048a040e0140406800300810b8050101a 15)
def Zku : List Nat := [911,2988,3518,357,3429,3994372,386,3251,2746,2799,1107,14641477,2698,1113,926,15948036]
set_option maxHeartbeats 0 in
lemma Zkv : Zd Zg Zdy := capStepP Zku (by decide +kernel) Zab (Zk 43 652 0 (Zb Zh 762 (unW 0x60df3e060f060f020db0db0060f060f4e027e0012df04421e03af00d0f014f3e0604301ef2e0a0e060f022e060f00fc4e060f025e060f0ec099b23e0d0f014f060f0e0f2ff2f0063e0ef0df05db60df00c52df81e1010110e011024d0fd0f0e022f0070f80e11bf010473f73fd0f1e01002d7f0001ff0e11e01cf0df0df1070df897f010e051f080e0652df0811010e022f22f3e010d0fd0f022f070f70f8070f70f811bf0073f73fd0f2e0771df8001cf8f60df80dbdb11e0530001ff081e089b022f22f0022f044f00ff0001ff1e034f34f22f0322df08070f81bf0073f73f0071f71f066f0671df80e01cf8fba60df09109b225aaf20001ff1122f0e101fd0001ff42f84f10242a7c0001ff0122f122f70f573f73f5cf11bf01473f73fba0001ff0aea0001ff103b7f0001ff1e11cfcf0dfa770dfe40001ff0400cccc4cf4140cc04cc0e08c0001ff852df0240e009f00cc4414cc44cc04d0f1e040080f80f6cccc2e0af0dfccc40001ff094cfec19cc00ccfc0cccc0e0ec0f92df9b02ec1e00b099cb19cc9909d0f0066f00900692e09f0df9960df980b059cb81422fcc422f22f05e92df9d0fd0f08022f570f9170f70f91bf0973f73fd0f66f0171df990591cf9970df5e0f9f1e0e7f2e0d0f0a92df1e0d0fd0f0e0d0fd0f1e04414e0d0f4e062e0d0f008f0df0e00e2022001fc0202084f100201000e261f61f1a0001ff20e1022da0001ff2e01a1df2120100201002f0df10fc00cfc0e0ef0001ff2e297f197f0e21e0221e01d2b9f40c41d0d2f02e0001ff1e00c1e0bf0001ff274f2001d00f0df3f7ff7f00c0cfb6df0c008ca42df420c2110c0c110c0c0200c1d51d1d0cb9f0c1dd2f04080f80f52bddf0a40c1d497f02fcfcdb0c00ec0e2db1db0e2112202db0e201db9fdbe201efe201ef50c1dd2f048f6df050961df20c1d4202200920dffc0e0ef0001ff2e2db1db0e20e0e7bdf220220034f020289b80228b22be0001ff0066f0031e071f71f6201f0001ff00ee0df3 91))) (by decide +kernel)
def Zdz : List Zi := Zl Ze 512 10 (unB 71 0x780c1401020140406b5018280204028080d32030500408050101a0c100a008100a02034000c4a010201404068001a3c0204028080d00031580408050101a0c142b008100a02034000c26010201404068001cec0204028080d00031c00408050101a00060e008100a02034000c033a02014040680078044e04028080d060a0089c08050101a 15)
def Zkw : List Nat := [1431,3453,292,3447,256,3994372,3006,268,2799,14641477,2763,908,3251,2291,3258,1107]
set_option maxHeartbeats 0 in
lemma Zkx : Zd Zg Zdz := capStepP Zkw (by decide +kernel) Zab (Zk 43 652 0 (Zb Zh 819 (unW 0x150df8a1fa1f005fb880047b0001ffec8a8bdf4e10858c8f2015922df8848f6ddf1e180f80f0e10baf8180f24f651df81d50001ff4050df4a1fa1f005fb440772dfec4135f35f11e0f14bdf0e101014582015446d2e1d4f0baf4180f24f551df41f40df8a1fa1f005c40001ff88005ec835f35f18e0f411f11f188044f952080da2df34f5856d9b0e8171f71f532f0baf8380f24f9451df80d0001ff3bb40dfa1fa1f8909b2253ba240001ff1e0f2e1019e0001ff5d242a6b0001ff084f1e15a13f5cf6d0e14aa0001ff1ab8f103bbaf1180f24f11fb0001ff211df1a1fa1f1045f8ececa8ecec6af8ecbc0001ff800ecb8510001ffec2809bfa0001ff9bcb9bcbc72df8ec188b88e90001ffcb8cb86e0001ff32f8ec0880f80f69bcb80fcb24f0ecbdc0001ff86f0001ff4c0001ff750df0ba1fa1f05ec911e0f0e1dbdb3e100e18525052e15ec91db1db1e1549f5110160b61180f124f2e1051df0b11a1fa1f03fece0f92dece0fe0f19f9fec9f50001ffec09cbcbecec92ec09aa2df9bcb9bcb0b9919cc99dbcb9cb93c1df32f990969cb80f924fcb9cb99011df9a40df9a1fa1f0b958e0f8e0fe0f149cb4159210001ff859a2df5196dcb9932f9bb0001ff991580f24ff41df99aa50dfa1fa1f8b002f0ecf4fc9f0e0f1b0037f940001ff001b00a0017b0001ff2940001ff007b0001ffc40001ff004a2df0e0420001ff1bf0001ff61f61f3b300001fff62df61f61f200001ff1b73f640001ff0ac0001fff42df2e06fb61f0001ff0080f1b24f00b2f0e061f5f0001ff61fa90dfa1fa1f16e0d4f3e02bddf0e060f2e09bf1a6f1e060f1e04e1df0181fdf11e02e680f80f0e680f80f6624f4e6a1fa1f32f032f0ec7a6fa6f101100110011a6f05a2df001121009bf1a6f10040f0e0720001ff0bb62df3e1df70c0001ff1a6f110c1fd42df05e6a6f6e38df0e615e6ae50dfa1fa1f0aec75e1012bddf11aa0001ff850001ff2530001ff076a0001ff1eaf1e17d0001ff540001ff6e1c42df2c1df6e6a37df0e614e6a1fa1f20e0f200462df2e2db1db2000c00c1f02200c1f0025db0c50273f73f0b1e080f500626224f0e0c1f000b58031ef8031ef0060f060f025e040f0200fb3df2e0197f120e0e7f3e080f0080f2e024f0e040f00101df0840df4a1fa1f09b1e0f460f960f2520400e1040f20401fb3df116d1154358df1e7f40bb0001ff4180f1124f40fd41df41 110))) (by decide +kernel)
def ZdA : List Zi := Zl Ze 512 10 (unB 71 0x60104814040680002340204028080d00004580408050101a00001b008100a0203400027a0102014040680019900204028080d00039e00408050101a640628008100a02035880c500102014040680019f40204028080d000f0400408050101a000650008100a02034000c800102014040680019100204028080d000f0500408050101a 15)
def Zky : List Nat := [911,1438,2763,2468,3006,256,3994372,292,3251,3193,1107,2799,15948036,3429,10385668,2793]
set_option maxHeartbeats 0 in
lemma Zkz : Zd Zg ZdA := capStepP Zky (by decide +kernel) Zab (Zk 43 652 0 (Zb Zh 697 (unW 0xae70dfaae0f1ad91f3dfc12d0001fff00001ff5cf3bdb18d0001ff420001ffef0001ff70f512dfeaf0c0001ff12b2b052df6c1dfe5edf662b8e610db10fc01fc0e012db1e08b0e1021e012e0a110db10fc01fc0e012db1e01d8ba0fdf0e1021e012e0e11df16d21ef8b8b0db8b0fc0750001fffc0e0ea0001ff2db1e08b282df0e1df262df020071f002e0001ff2e0d11dfc90df10e0f1001fc0e012db1e01d8b0e10208e60060f260f220e0f2001fc0040f02217ddf001000e261f61f3b0001ff20e1026d1df2e06262010e040f00c11df1630df0b05ec911e0f1e1fb6df135f18525051135f0e1592e170f55110160b61e2f4e170f0b70f10e01012e01010e0f011f11f00fb6df0044f0e034f34f0220df17ddf34f0122df08220df220df0071f71f032f080f80f02bddf0a11df430df1e0101060f060f01010e0f011f11f060ffb6df4e0417ddfe1f045449f407b1df0060f080f80f02bddf402582df2e2e0f2e212020cfc0c2c1f0e235f22c1f0e250c70f50c20b0e20262620c50c52c1f250b500220fc02212001fc02020bd6df100201001d0e21a0001ff20e1022da0001ff2e08a1df212010020100711df110200e2022060f022fcfc0099ffc044f220010e200220040f0e0aa0001ff0e2ae1df20a0001ff9b162df0c1f20060f0e0620300b2f0e0611df3000e20e0f0e2dbdb12002211f11f001fc0202022db1db0201000e2c6f20e10222d1df2e071f71f62010020100a120e0f0e2e0fe0f12060f0220099ffc044f220010e20022db040f0e0ec0e2ec299b90c1f20060f0e0620300b2f0e0411df35dc40df043bf81fc0e1fcfc011fcfca8bdf1802f240b5f11a8bdf0e145e0001ff8e18df3e1b9f479f110151f4bf11a8bdf4e14c0001ff311df11 81))) (by decide +kernel)
def ZdB : List Zi := Zl Ze 512 10 (unB 62 0xf0182002040101ad40608008100406990182002040101ac40608008100406833202002040101a0cfa08008100406800190002040101a0c1044008100406830402802040101a0c100113810040683040042c040101a000608008b804068304004081c0101a000601020c00406800180408610101a 15)
def ZkA : List Nat := [911,3518,2468,357,3429,3994372,386,926,333,14641477,2698,3511,2799,2793,1367,15948036]
set_option maxHeartbeats 0 in
lemma ZkB : Zd Zg ZdB := capStepP ZkA (by decide +kernel) Zab (Zk 43 652 0 (Zb Zh 669 (unW 0x200e2022bd6df2122010201022017edf10201d1db1f220f12df22d0f217edf0e1020102010022017edf10e0341df1e20df2200e20220121220214bdf210220110205d20e12df22d0f20e1feedf02080f80f1028ddf0e0220103fdf0e0241df12010e2044f1e2084f2122022011f11f10200234f234f0220df0202c2ce90001ff22022402df262f9b2a2df02071f71fbc0066f00fe0001ff267f2030e0141df3530df220d0fd0f0e2022012122022010060f022040e1f25e0001ff22d0f249f0e40208f0001ff2bc014f0e022030e0041df32260f260f2240f3e2fb3df212111e261f61fad220d0001ff21e11e25f0001ff212240f240f22e1e31df122fa2df9e21211e20c0c22d2f20d0001ff240c70f40c1e25f0001ff2bc1e22e0cd31df32212112db121211f0e12ec2d0f9e1df1e121271f3e1b31df144f5e212260f240f2e21299f9b24bf22d0f0e27e1df262f9b1a2df99f14f22b2f2e2bc299f399f399fa31df3a350df3b3b24a3b24d0fad0f6a2df17edf17edfce149f413f4d0f42fd0f1d0001fff46df6e18af0e1a3bf5e10a0001ff931df11040f22022060f260f022120022bdedf11e02fb3df200100225cf211222c2cad1df011e040f240f2012071f71f11e0731df1a370df3b3b0e124a3b24d0fad0fb92df2e122f4e1470ff90001ff70f4d0f0d0001ff0e11bf3e10b0001ff2e1a4c0001ff3e170f631df70f134f22121120e12f90001ff2d0f0d0001ff1170f1121b2f25f0001ff3e1431df17e20c0c22892df2e212e2bdedf11e211f111f1e2d2f28f1df240c70f40c2e21e0c223bf2bc20c331df312120e12212db1211f120a0001ff1e12d0f7f1df22e12ea0001ff11231df112120e12212db1211f12eb0001ff1e12d0f8d1df9e6 80))) (by decide +kernel)
def ZdC : List Zi := Zl Ze 512 10 (unB 62 0x3050042c040281a001e08008100406a60182002040101a 3)
def ZkC : List Nat := [911,2988,1438,357,14641477,256,1367,3006,3251,2799,3994372,2698,333,3173,2793,3258]
set_option maxHeartbeats 0 in
lemma ZkD : Zd Zg ZdC := capStepP ZkC (by decide +kernel) Zab (Zk 43 652 0 (Zb Zh 132 (unW 0x60001ff0b570df0b570f9116d149f593e19b6df3e11bf101135f135f180e51135f152c52e10b1e2f0e1c71df0b4e1a531efa531ef0e2121e121d7a0001ff22d0001ff1e1212ae0001ff3e1541df14331ef4331ef44f1e2084f2201210200234f234f0220df020a26a0001ff22022502df262f9b3a2df020b1f2bc0066f00b8f24d0001ff2030e0441df3 18))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Ztt : List Zi := (((Zgo ++ (Zgp ++ Zgq)) ++ ((Zgr ++ Zgs) ++ (Zgt ++ Zgu))) ++ (((Zgv ++ Zgw) ++ (Zgx ++ Zdy)) ++ ((Zdz ++ ZdA) ++ (ZdB ++ ZdC))))
set_option maxRecDepth 16384 in
lemma Zko : Zd Zg Ztt := (Za (Za (Za ZpL (Za ZpN ZpP)) (Za (Za ZpR ZpT) (Za ZpV ZpX))) (Za (Za (Za ZpZ Zqb) (Za Zqd Zkv)) (Za (Za Zkx Zkz) (Za ZkB ZkD))))
def Zgy : List Zi := Zl Ze 512 11 (unB 58 0x30500408050101ac0245020140406b0089c08050101ac0216020140406b0081038050101ac0204028680406b008100a4b0101ac0204028082006b008100a021081ac0204028082406b008100a0203162c0204028080c4cb008100a02030ea00601020140407b008100a020301e 15)
def Zqe : List Nat := [1438,2698,3104,2991,256,908,7926532,926,3193,1171,357,10385668,2799,3187,15948036,2291]
set_option maxHeartbeats 0 in
lemma Zqf : Zd Zg Zgy := capStepP Zqe (by decide +kernel) Zko (Zk 43 213 0 (Zb Zh 796 (unW 0xad20df8b0baf4faa1a5f162f0b78f78f0e178f1ea0001ffa40001ff8b0001ff0ba730001ffb8f62f17b0001ff10b355dfa4fc94df1e00001ff1ff0df0b1756df0b64f1ad11aa6f5f2e1fb162f64fad530df025df8b2e178f78f005df2e18bec11005df1b7f1b1f2e18bec1005df137f2e17c0001ff79f11145df113bddf3bddf1163e1740df1fb018b0289df660001ff289df008f210d5f00178f00a84df0cd0001ff20802df12b00740001ff3d1bc0001ff22d02b78f02db0001ff1e011060d42df0e0a84df00c6f2baf20dfa2d18b0ba060001ff3cf0b11abddf2b112b1e90001ffb30001ff8a0001fff4f1aa0001ff0ba06f2ba0f18abdf0b710001ffff0df0b1c82df12b10b8abdf8af12b1e1a8af62b2b0e12b9ebdf1100001ff2b3b28c287f51f78f87f8b28c3b950001ff2aa0001ff21860001ff260001ff2187f2282df27c0001ff2b7f2282df87f4aadf242f756df0b2d0bebf87f202df2d02f42f262f87f5d87f87f12aa65d2282df13febf87fdaf300001ff3b0ec0289df08c78f0022df8b3d0050001ff20a84df00ebcdf13febcdf210d5fdb0001ffd5f0100460001ffec5a0001ffc50001ff5af0282df204aadf4aadfac0001ff213f03c9df0e05cf00142df001060075f900001ff10005df100abbdf178f0e0dc1e30001ff100bd0001ff8b101010100860001ff0e10f9f0756df756dfbf0001ff111e011e0796df796df10600220001ff1a8bec3b8bcc02f78fcc8b98fec51f02f83fc2fcc4a2df8bfb8b355df06f6af3bebfcc3cf355dfe10001ff2c0001fff40001ff1ecabddf79fabddf450001ff1ccea0001ffd90001ffb6feccc422dfeccc64f0eccc6febfcc64f620001ff1cc6ec11005df2e178f1fb3d42ddf138f1e10a9dffbc2fc94df1fb11ebf113f0a9dfc00001ff91f8b5e13b0001ffef0001ff3e1145df3e1ebf1d30001ff0e1615d091f0083f78f0a005dc2f062f0e0355dfc2f5d0a9df03f8abdf26f0202df2d02ff00001ffae0001ff8b42f0020001ff0ad0001ff630001ff105e0001ff011e0eaf00142df0e00a9dfa4f0a9dff30001ff10608c010422df0178f0422df003ba1e0422dfeca12b0a10001ff0462df2b0e6782df6f84df66782df2e63cf0e62b0e613f0e60c0001ff0e63e178f1fb3d2e1fb3d1e1fb160df6782df6105df10e6782df4e6c2f8b1e610e66b0001ff13f1e6cc0001ff0e63d0100178f0a003bfb0a84df0e03da12b0282df200001ff03bddf2e62b66102df2b2e68b0e656edf0b0001ff56edf0e6d42df2bd42df0e6ebf6cfebf0e6a02ff4f2d2b03f78f2b64ff9f02f42f83fe4f2b0a9df75f4cf62f62fe4f3b0a9df2b5d0a9dfa7f3c9df2d6a5f675f3b6b1f6aa12b1178f151ff4f51f8c12b10a9df51fa5fada12b0a9df1fb0a9df130df2b0e62b0e62b0e62b0e6d84df2b663c9df8b3c9df0e6660001ff0e66b0001ff2b1e67b0df0e6 131))) (by decide +kernel)
def Zgz : List Zi := Zl Ze 512 11 (unB 62 0x608008100406800780408050101a3c0601020140406b50180408050101a640601020140406b10180408050101a0c5001020140406830400408050101a 8)
def Zqg : List Nat := [911,2208,3258,2799,3006,3251,3994372,333,2698,1367,256,14641477,357,3429,15948036,1024]
set_option maxHeartbeats 0 in
lemma Zqh : Zd Zg Zgz := capStepP Zqg (by decide +kernel) Zko (Zk 43 213 0 (Zb Zh 404 (unW 0xb1f54f3badc1fb1adf4f0e1ad0001ff820001ff7e0001ffc10001ff3b1c84dfff0001ff1151f1fbc8f2e1c8f500001ff8b0e18b830001ffb90001ffb5f025df1ea0001ff18bebf440001ffb5f1c84df02f13c0001ffa4f13cf2e1b1f137f500001ff025df8b118b0108b010108b02d08b0530001ff0ad0001ff23f9df0e08b0ebfebf2d8b8b0acf8bb5f1c84dfad0001ff0201060105cf0012e037f75fb20df8b8b0118b01a89df2b1012b08b0930001ff08b00ad0001ff20d5f008b02d8b0acf8bdd0df1c84df2b83ddf02010782df782df60bcbdf0e0197ddf2e0f40df2b8b018b8b08b8b0815df815df108b006b0001ff0022df8b630001ff0ad0001ff2007e9df08b0355df355df440001ff8b8b08b0d0001ff140001ffc84df6c0001ff02f90001ff010395df395df600422df0062f0e064f00c6fa4fc20df8b8b018b8b08b8b0100289df02b0001ff08b0a30001ff08b00dd0001ff20e04a2df8b06f8b37ddf0b37f8abdf0b04aadf2010daf8b603c9df0e0c8f1e01e9df0c6f730df3211ef3211ef8b2e1e94df11815df1805df0e17b0001ff740001fffb2e1abbdf1c16df11ac0001ff430001ffeaf3e1c84df1815df14c0001ff79f1e1782df782df61bfbdf11955df2e1b40df18b203f2c2f2e94df1213a0001ff22bb40001ff1e18c0001ff2b1f2dc1730001ff19d0001ff2112630001ff5d0001ff2a330001ff06f1c84dfa50001ff1ce0001ff25d64f22d12a3b6f5f2e123b75f1b6f62f 68))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Ztu : List Zi := (Zgy ++ Zgz)
set_option maxRecDepth 16384 in
lemma Ztv : Zd Zg Ztu := (Za Zqf Zqh)
def Ztw : List Zi := [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]
def Ztx : List Nat := [2208,911,386,1438,2291,357,7926532,3193,926,1367,3251,2698,10385668,2799,15948036,256]
set_option maxHeartbeats 0 in
lemma Zty : Zd Zg Ztw := capStepP Ztx (by decide +kernel) Ztv (Zk 43 23 0 (Zb Zh 35 (unW 0xaad83ffb2b3de41df2b02f98fadad91fc2f2b42fe4fb1f244dfc2fec3dfa2b51fa2ba2ba0e2ba2ba45f 6))) (by decide +kernel)
lemma Ztz : Zd Zg [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := Zty

def T_raw : Nat := 33579411537608816
def wit : Circuit := ⟨[⟨.or, [2,4]⟩, ⟨.and, [6,1]⟩, ⟨.or, [5,7]⟩, ⟨.not, [8]⟩, ⟨.and, [9,2]⟩, ⟨.and, [8,1]⟩, ⟨.or, [10,4]⟩, ⟨.and, [0,7]⟩, ⟨.and, [12,3]⟩, ⟨.or, [14,13]⟩, ⟨.not, [15]⟩, ⟨.or, [11,12]⟩, ⟨.and, [16,17]⟩], 18⟩
lemma wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
lemma wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := Zks wit_legal (by decide +kernel)
lemma upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
lemma lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact ZdO (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 4) (p1 := 12) (p2 := 14) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change ZN true stop_R stop_T 10; exact stop_L) (by decide) Ztz h hlt

end PEqualNP.Outside.V_meta_127514__k13_aux

theorem PEqualNP.Outside.V_meta_127514__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (33579411537608816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (33579411537608816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127514__k13_aux.upper, PEqualNP.Outside.V_meta_127514__k13_aux.lower⟩
