import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127592__k13_aux
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez, as used in the merged V_meta_127264__k13.lean
   (odinfree). Namespace and row payload changed. Counted-NOT split (ZC, ZcJ, Zdu) added. -/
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
def ZbV (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
lemma ZY {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
lemma Zig {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (ZbV d) b a := by
  rcases ZY h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, ZbV, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
lemma Zof {u d} (h : allowed u d) : allowed u (ZbV d) ∧ ZbV (ZbV d) = d := by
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
private lemma Zdd {u target k S} (h : ZT u target k S) : ∀ a ∈ S, proper a := by
  induction h using ZT.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma Zog {u target k S} (h : ZT u target k S) : S.card ≤ k + 1 := by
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
private lemma ZaB (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma Zai (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma Zar (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
lemma Zam {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
lemma ZbI (a : Sig) : nrm false a = a := rfl
lemma ZrF (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, Zai, Bool.not_true]
lemma Zoh {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
lemma Zih (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
lemma Zjl (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, Zai, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, Zih]
lemma ZbZ {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
lemma ZjB {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact ZbZ h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
lemma ZaQ (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
lemma Zoi (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply Zam
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ZaQ, ha, hb, Zar, Zai, Bool.and_true, Bool.and_false,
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
def ZaG (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma Zii (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Zam <;> intro i <;>
    simp only [Zar, Zap, ZaB, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma ZpW : neg zero = one ∧ neg one = zero := by decide
private lemma Zcr {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma Zjm {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := Zii a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := Zii b
  by_cases he : a = b
  · subst b
    left
    rcases ZY hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases Zcr ha with rfl | rfl | ⟨ham, hap⟩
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
  rcases Zcr hb with rfl | rfl | ⟨hbm, hbp⟩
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
lemma Zde (a : Sig) : nrm true a ≠ one := by
  intro h
  have := ZrF a
  rw [h, ZaB] at this
  exact Bool.noConfusion this
lemma ZgQ {u w a b} (d : Bool) (ha : ZaG u w a) (hb : ZaG u w b) :
    ZaG u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := Zjm (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold ZaG
    simp only [ZbI] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := Zoi d a b
    unfold ZaG
    rw [eq]
    exact Zjm e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨Zde a, Zde b⟩)
lemma ZaT {u w} {v : Sig} (h : v = zero ∨ v = one) : ZaG u w v := by
  refine Or.inr fun hp => ?_
  have := ZjB hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma ZcK {u} (w : List Sig) (i : Nat) : ZaG u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact ZaT (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
lemma ZpX {w a} (h : ZaG true w a) : ZaG true w (neg a) := by
  unfold ZaG
  rwa [Zjl]
def ZG (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma ZpY (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ZG g = false) :
    ZaG u (w.map (nrm u)) (gv w g) ∨ (ZG g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : ZaG u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply Zam
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ZaQ, ZaB, Bool.and_true]; simp only [ite_true, ZaQ, Zap, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (ZaT (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (ZcK w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact ZgQ d (ZcK w i) (ZcK w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact ZaT (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, ZpW]))
    | cons i l => exact ZpX (ZcK w i)
private lemma Zoj {u target} {w : List Sig} {z : Sig} {k S c} (h : ZT u target k S)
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
    · have hp := Zdd h z hm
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
private lemma Zok (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (Zap _).symm
  | some a => rfl
private lemma ZrG (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, Zok]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact ZaB _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [ZaQ]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact Zap _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [ZaQ]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [Zai, Zap]
    | cons a l => exact Zai _ _
private lemma Zij (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, ZrG i g w (hg g (List.mem_cons_self ..))]
abbrev Zr (R : Type) := R → Bool
def inv {R} (a : Zr R) : Zr R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Zr R) : Zr R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Zr R) : Zr R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Zu {R} (a : Zr R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Zr R) : Nat := by
  classical exact if Zu a then 1 else 0
noncomputable def mass {R} (xs : List (Zr R)) : Nat := (xs.map cost).sum
def Zl {R} (u : Bool) (pool : List (Zr R)) (v : Zr R) : Prop :=
  v ∈ pool ∨ Zu v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Zr R)) := ∀ a ∈ xs, Zl u pool a
def ZB {R} (u : Bool) (roots : List (Zr R)) : Nat → List (Zr R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Zr R)) (a b : Zr R), ZB u roots p bank ∧ Zl u bank a ∧
      Zl u bank b ∧ c = combine op a b :: bank
lemma ZB.start {R u} {roots : List (Zr R)} : ZB u roots 0 roots := rfl
lemma ZB.two {R u} {roots : List (Zr R)} {p bank a b} (op : Bool) (h : ZB u roots p bank)
    (ha : Zl u bank a) (hb : Zl u bank b) : ZB u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
lemma ZB.ind {R u} {roots : List (Zr R)} {motive : ∀ p bank, ZB u roots p bank → Prop}
    (start : motive 0 roots ZB.start)
    (two : ∀ {p bank a b} (op : Bool) (h : ZB u roots p bank) (ha : Zl u bank a)
      (hb : Zl u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (ZB.two op h ha hb))
    {p bank} (h : ZB u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Zr R) : Nat → List (Zr R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Zr R) (rest : List (Zr R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
lemma Run.stop {R u} {goal : Zr R} : Run u goal 0 [goal] := List.Perm.refl _
lemma Run.perm {R u} {goal : Zr R} {s : Nat} {xs zs : List (Zr R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
lemma Run.two {R u} {goal : Zr R} {s : Nat} {a b : Zr R} {rest : List (Zr R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
lemma Run.ind {R u} {goal : Zr R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
lemma Zbk {R} (a : Zr R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
lemma ZgR {R} (a : Zr R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
lemma Zau {R} {a : Zr R} (h : Zu a) : Zu (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma ZaN {R} (a : Zr R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
lemma Zdl {R} (a : Zr R) : cost (inv a) = cost a := by
  have : Zu (inv a) ↔ Zu a := ⟨fun h => ZaN a ▸ Zau h, Zau⟩
  by_cases h : Zu a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Zu (inv a) from fun x => h (this.mp x), ite_false]
lemma ZaR {R u} {bank : List (Zr R)} {a} (hu : u = true) (h : Zl u bank a) : Zl u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (ZaN a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (Zau h))
  · exact Or.inl h
lemma ZhF {R} {a b : Zr R} (op) (h : Zu a) (g : Zu b) : Zu (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
lemma ZhG {R u} (op) {a b : Zr R} {bank}
    (h : Zu a ∨ Zu b) (ha : Zl u bank a) (hb : Zl u bank b) : Zl u bank (combine op a b) := by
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
lemma ZaC {R u} {bank v} (w : Zr R) (h : Zl u bank v) : Zl u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
lemma ZjC {R u} (roots : List (Zr R)) {p bank a b} (op) (hp : ZB u roots p bank)
    (ha : Zl u bank a) (hb : Zl u bank b) :
    ∃ q next, ZB u roots q next ∧ Zl u next (combine op a b) ∧
      (∀ v, Zl u bank v → Zl u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Zu a ∨ Zu b
  · refine ⟨p, bank, hp, ZhG op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Zu a <;> by_cases cb : Zu b
    · simp only [cost, ca, cb, ZhF op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Zu a := fun h => c (Or.inl h)
    have cb : ¬Zu b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ZB.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => ZaC _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
lemma Zdv {R u} {bank : List (Zr R)} {d a b} (hd : allowed u d) (ha : Zl u bank a) (hb : Zl u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Zl u bank x ∧ Zl u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases ZY hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, ZaR hu hb, rfl, Zdl b⟩
  · exact ⟨false, inv a, b, rfl, ZaR hu ha, hb, Zdl a, rfl⟩
lemma Zdf {R u} (roots : List (Zr R)) {p bank a b} (d) (hd : allowed u d) (hp : ZB u roots p bank)
    (ha : Zl u bank a) (hb : Zl u bank b) :
    ∃ q next, ZB u roots q next ∧ Zl u next (comb d a b) ∧
      (∀ v, Zl u bank v → Zl u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := Zdv hd ha hb
  rw [e, ← cx, ← cy]
  exact ZjC roots op hp hx hy
lemma Zav {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
lemma contraction {R u} {goal : Zr R} (nc : ¬Zu goal) {s ws}
    (h : Run u goal s ws) (roots : List (Zr R)) {p bank}
    (hp : ZB u roots p bank) (hs : supply u bank ws) :
    ∃ q next, ZB u roots q next ∧ Zl u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := Zdf roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases Zav hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Zav hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := ZgR a (kept kb b rest) ka
    have hlen' := ZgR b rest kb
    rw [Zbk] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [Zbk, Zbk]
    omega
def observe (a : Sig) : Zr Row := fun r => bit r a
def table (f : Zr Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
lemma Zaw (f : Zr Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma Zbn (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact Zaw (observe v) ⟨j, hj⟩
lemma ZhH (f : Zr Row) : observe (table f) = f := by funext r; exact Zaw f r
lemma Zjn (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact Zai _ _
lemma ZfP (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, Zar, comb]; split_ifs <;> rfl
lemma Zca {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
lemma ZaD {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
lemma ZaO (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma ZaH (a b : Sig) (U : Finset Sig) :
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
lemma ZpZ {u} {T : Sig} {k S} (h : ZT u T k S) (v : List Sig)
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
    have bm := ZaD kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := ZaD ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [ZaO, ZaO, er]
      exact ZaH a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, Zca, Zca, ZfP] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
lemma Zol (f : Zr Row) : table (inv f) = neg (table f) := by
  rw [← Zbn (neg (table f)), Zjn, ZhH]
lemma Zjg (d : Bool) (f g : Zr Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply Zam; intro r; rw [Zaw, ZaQ, Zaw, Zaw]; cases d <;> rfl
lemma Zbo {u} {bank : List (Zr Row)} {a} (h : Zl u bank a) :
    ZaG u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply ZaT
    cases b
    · exact Or.inl (Zam fun i => (Zaw _ i).trans (Zap i).symm)
    · exact Or.inr (Zam fun i => (Zaw _ i).trans (ZaB i).symm)
  · have := Zol a
    refine Or.inl ?_
    rw [← Zjl, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
lemma ZfQ {u} {roots : List (Zr Row)} {p bank}
    (h : ZB u roots p bank) {T k S} (run : ZT u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ ZT u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using ZB.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, Zjg] at sub
    have rep := ZgQ d (Zbo ha) (Zbo hb)
    obtain ⟨k', S', hk, run', sub'⟩ := Zoj (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def Zae (a : Sig) : Bool := !(bit 0 a)
lemma ZrH {u} {w : List Sig} (h : w.all Zae = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact Zoh (by have hw := List.all_eq_true.mp h a ha; simp only [Zae, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
lemma ZjD {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : Zae T = true) (nR : roots.all Zae = true)
    (h : ZB u (roots.map observe) p bank) (hit : Zl u bank (observe T)) :
    ∃ k S, k ≤ p ∧ ZT u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := Zbo hit
  rw [Zbn] at hm
  unfold ZaG at hm
  rw [Zoh (by simp only [Zae, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := ZfQ h (ZT.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, Zbn, List.map_id']
  rw [e, ZrH nR] at hs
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
        exact hd (by rw [Zar, Zar, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
lemma Zik {u T k S} (h : ZT u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := Zba h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
lemma Zcs {u T k S} (h : ZT u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using ZT.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [Zar] at hp hn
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
def Zrf (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ZB u (roots.map observe) p bank → Zl u bank (observe T) → L ≤ p
def Zw (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬ZT u T k S
def Zcu (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
lemma Zdm {u roots T L} (hp : proper T) (nT : Zae T = true) (nR : roots.all Zae = true)
    (essential : ∀ a ∈ roots, Zcu T roots a)
    (noRun : Zw u T L roots.toFinset) : Zrf u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := ZjD hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact Zik run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
lemma Zbb {v : Sig} (hv : proper v) : ¬Zu (observe v) := by
  rintro ⟨b, h⟩
  have hr : ZaG false [] v := by
    apply ZaT
    cases b
    · exact Or.inl (Zam fun i => (congrFun h i).trans (Zap i).symm)
    · exact Or.inr (Zam fun i => (congrFun h i).trans (ZaB i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
lemma Zom (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
lemma ZjE (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def Zcv (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
lemma Zx (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
lemma ZQ (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
lemma Zak (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
lemma ZaU (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
lemma nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
lemma ZaI (w p : Nat) : Zcv w (Nat.pow 2 p) = w.testBit p := by
  unfold Zcv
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
lemma ZfR (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply Zam; intro r; rw [Zar, Zx, Zx, Zx]
  by_cases h0 : o = 0
  · subst h0; exact ZQ a b _
  by_cases h1 : o = 1
  · subst h1; exact Zak a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [ZaU, ZQ]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [ZaU, ZQ]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
lemma Zqa (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
lemma Zon : W full = one := by
  apply Zam; intro r; rw [Zx, ZaB]; revert r; decide +kernel
lemma ZcL {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def Zaf (R : List Nat) : List Sig := R.map fun i => W (xN i)
def ZX (u : Bool) (R : List Nat) (T L : Nat) : Prop := Zrf u (Zaf R) (W T) L
def Zz (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (Zaf R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev Zxt (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ Zae (W T) = true ∧ (Zaf R).Nodup ∧ (Zaf R).all Zae = true ∧
  (∀ a ∈ Zaf R, Zcu (W T) (Zaf R) a) ∧ proper (W T)
lemma ZbJ {T R E} (h : Zz T R E = true) : Zxt T R := by
  simp only [Zz, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ Zaf R, Zcu (W T) (Zaf R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [Zx, Zx]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [Zx, Zx]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (Zx 0 T).trans h0; simp only [Zae, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (Zx 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [Zae, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, Zap, Zap] at hd; exact hd rfl
      · intro hh; rw [hh, ZaB, ZaB] at hd; exact hd rfl
lemma Zxu {u T R E K} (hB : Zz T R E = true) (h : Zw u (W T) K (Zaf R).toFinset) :
    ZX u R T (K + 1) := by
  have b := ZbJ hB
  exact Zdm b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
lemma Zbs : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def Zaj (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma Zbl {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
lemma Zoo {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (Zaj ws a b d ka kb).length ≤ cap →
      Zw u T (cap - 1) (Zaj ws a b d ka kb).toFinset) :
    Zw u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using ZT.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := Zdd tail _ (Finset.mem_insert_self _ _)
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
      rw [ZaO, ZaO, er, he, her]
      exact ZaH a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := ZaD kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (Zaj ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ZaD ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (Zaj ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := Zog tail
    have len : (Zaj ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Zcb (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def Zac (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def ZO (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def Zab (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
lemma Zcc (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zab rest a b z ka kb).map W).toFinset = (Zac rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [Zab, Zac, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
lemma Zdw (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (Zab rest a b z ka kb).length = (Zac rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [Zab, Zac, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
lemma ZjF {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ Zab rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [Zab, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
lemma ZgS {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (Zac rest a b z ka kb).Nodup) :
    ((Zab rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((Zab rest a b z ka kb).map W).toFinset.card = (Zac rest a b z ka kb).length := by
    rw [Zcc, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, Zdw]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
lemma Zby : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (Zby h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
lemma Zil {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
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
lemma ZgT {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := Zil h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => ZcL (h2 x hx) (h2 y hy) e⟩
def Zq (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Zw u (W T) k (s.map W).toFinset
lemma Zs (u T k) : Zq u T k [] := fun _ h => by cases h
private lemma Zas {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || ZO z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || ZO z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact Zon))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
lemma Zv {u R T E K W'} (hB : Zz T R E = true) (hI : Zq u T K W')
    (h : W'.contains (R.map xN) = true) : ZX u R T (K + 1) := by
  apply Zxu hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [Zaf, List.map_map, Function.comp_def] using this
def Zk {R S : Type} (rows : S → R) (a : Zr R) : Zr S := fun r => a (rows r)
lemma ZhI {R S : Type} (rows : S → R) (k : Bool) (a : Zr R) (ws) :
    (kept k a ws).map (Zk rows) = kept k (Zk rows a) (ws.map (Zk rows)) := by cases k <;> rfl
lemma Zbp {R S : Type} (rows : S → R) (d) (a b : Zr R) :
    Zk rows (comb d a b) = comb d (Zk rows a) (Zk rows b) := by unfold comb; split_ifs <;> rfl
lemma Zim {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (Zk rows goal) s (ws.map (Zk rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, ZhI, Zbp] at ih ⊢; exact Run.two op hd ka kb ih
lemma Zdx {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Zu (Zk rows goal)) {roots : List (Zr S)} {p bank L}
    (hp : ZB u roots p bank) (hs : supply u bank (ws.map (Zk rows)))
    (hl : ∀ q bs, ZB u roots q bs → Zl u bs (Zk rows goal) → L ≤ q) :
    L + mass (ws.map (Zk rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (Zim rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev ZI := Nat × Nat × List Nat × Bool
def Zd (u : Bool) (R : List Nat) (T : Nat) (s : ZI) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ Zaf R, Zl u (roots.map observe) (Zk f (observe a))) ∧
    ¬Zu (Zk f (observe (W T))) ∧
    ∀ p bank, ZB u (roots.map observe) p bank → Zl u bank (Zk f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def Zdy : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && Zdy xs
lemma Zop {l : List Nat} (h : Zdy l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [Zdy, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def Zbt : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => Zbt vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
lemma Zcd (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
lemma Zqb (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    Zbt vs w r < 64 := by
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
    (Zbt vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [Zbt, ih _ _ hni, Zak, Zcd, decide_eq_false hne, Bool.and_false, Bool.or_false]
lemma Zin (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (Zbt vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [Zbt, List.getElem_cons_zero]
      rw [ZbA vs _ _ v hv_not, Zak, Zcd, hw v (List.mem_cons_self ..), ZjE, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [Zbt, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [Zak, Zcd, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def Zio (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  Zdy vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := Zbt vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
lemma Zo {u R T E R' E' G d L vs w flip} (_hB : Zz T R E = true) (hB' : Zz G R' E' = true)
    (hL : ZX u R' G L) (h : Zio u R T R' G d vs w flip = true) : Zd u R T (d, L, vs, flip) := by
  have b' := ZbJ hB'
  simp only [Zio, Zom, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := Zop hnd
  let f : Row → Row := fun r => ⟨Zbt vs w r.val, Zqb vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := Zx _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ Zaf R, Zl u ((Zaf R').map observe) (Zk f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : Zk f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, Zx, Zbs ⟨vs[j], hi6⟩ (f r), Zbs ⟨j, hj6⟩ r]
        exact Zin vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : Zk f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, Zbs ⟨i, hi6⟩ (f r)]
        exact ZbA vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, Zaf R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : Zk f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, Zx]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact Zbb b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zk f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, Zx]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => Zbb b'.2.2.2.2.2 (by rw [← ZaN (observe (W G))]; exact Zau hc)
  · cases flip
    · have obs : Zk f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, Zx]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zk f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, Zx]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := ZaR hu ha
      rw [ZaN] at ha'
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
def Zip (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => Zip u (bif Zcb u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def Ziq (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Zr Row := Zk f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Zr Row)) (P : List Nat) : Prop := ∀ v ∈ P, Zl u bank (RF f v)
lemma ZbB (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := Zx _ _
lemma ZfS {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [Zx] at h; rw [ZbB, ZbB]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
lemma ZfT {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [ZbB]; exact Nat.zero_testBit _
lemma Zoq {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
lemma ZuV {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [Zx] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [ZbB, ZbB]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
lemma ZjG {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Zu (RF f v) := by
      rw [← ZfS dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, ZfT]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, Zoq dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
lemma Zxv {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Zl u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← ZfS dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, ZfT]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, Zoq dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, ZuV dom] at e
    have e' := ZaR hu e; rwa [ZaN] at e'
lemma Zor {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : Zcb u o = true) (hr : ZB u roots p bank) (hP : PS u f bank P)
    (ha : Zl u bank (RF f a)) (hb : Zl u bank (RF f b)) :
    ∃ next, ZB u roots (p + 1) next ∧ PS u f next P ∧ Zl u next (RF f (nb o a b)) ∧ ∀ v, Zl u bank v → Zl u next v := by
  obtain ⟨e, he, heq⟩ := Zqa u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [ZfR, heq, ZfP, Zbp]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := Zdv (d := e) he ha hb
  refine ⟨_, ZB.two op hr hx hy, fun v hv => ZaC _ (hP v hv), ?_, fun v hv => ZaC _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
lemma Zjo {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Zl u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, ZfT⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
lemma Zos {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : ZB u roots p bank)
    (hP : PS u f bank P) : ∃ next, ZB u roots (p + cs.length) next ∧ PS u f next (Zip u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, ZB u roots (p + 1) next ∧ PS u f next (bif Zcb u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : Zcb u c.1
      · refine ⟨_, ZB.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => ZaC _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := Zor c.1 _ _ ho hr hP (Zjo hP c.2.1) (Zjo hP c.2.2)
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
def Zan (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then Zan u d P vs (Nat.add acc 1)
    else if avD u d P m then Zan u d P vs acc
    else none
def ZbK (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def ZfU (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : ZP) : Bool :=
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
lemma ZbC {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Zl u bank (RF f v) :=
  Zxv dom hP (by simpa only [av, avD] using h)
lemma Zbu {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), Zan u d P l acc = some s0 →
      (∀ v ∈ l, Zl u bank (RF f v)) ∧ acc + sumc d l = s0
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
        obtain ⟨ih1, ih2⟩ := Zbu dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ZbC dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := Zbu dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ZbC dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
lemma Zjp {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, Zbk]; exact Nat.add_le_add (ZjG dom v) ih
lemma ZgU {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Zr Row)) :
    ZbK d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [ZbK, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (ZjG dom a) _
lemma Zjq (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zac rest a b z ka kb).map observe).map (Zk f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [Zac, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def ZbS (u : Bool) (_R : List Nat) (T : Nat) (c : ZP) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Zr Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Zu (Zk f (observe (W T))) ∧ ZB u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, ZB u (roots.map observe) p bank → Zl u bank (Zk f (observe (W T))) → c.2.1 ≤ p
lemma Zot {u R T c k rest a b o ka kb} (hc : ZbS u R T c) (ho : Zcb u o = true)
    (nd : (Zac rest a b (nb o a b) ka kb).Nodup)
    (h : ZfU u k rest a b (nb o a b) ka kb c = true) :
    Zw u (W T) k (Zac rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold ZfU at h
  cases hr0 : Zan u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := Zbu dom hP rest 0 s0 hr0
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
    have key : ∃ q bank', ZB u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Zl u bank' (RF f (nb o a b)) ∧
        (∀ v, Zl u bank v → Zl u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (ZbK c.1 ka a + ZbK c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := Zor o a b ho hr hP (ZbC dom hP ha') (ZbC dom hP hb')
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
    have supp : supply u bank' (((Zac rest a b (nb o a b) ka kb).map observe).map (Zk f)) := by
      rw [Zjq]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Zl u bank' v := by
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
    have bound := Zdx f (ZpZ run _ nd rfl) nc r1 supp lo
    rw [Zjq, Zbk] at bound
    have m1 := ZgU dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := ZgU dom kb b (rest.map (RF f))
    have m3 := Zjp dom rest
    have m4 := ZjG dom (nb o a b)
    omega
def ZR (u : Bool) (Z : List ZI) (c : Nat × List (Nat × Nat × Nat)) : ZP :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, Zip u (Ziq s.1 s.2.2.1) c.2)
lemma ZA {u R T} {Z : List ZI} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, Zd u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ZR u Z), ZbS u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (Ziq (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [ZfS dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := Zos q.2 (ZB.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [ZR, Nat.zero_add] using b1, b2, lo⟩
def Zbg (_l : List Nat) (v : Nat) : Nat := v
lemma Zou : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (Zbg l a) = W (Zbg l b) → W a = W b := by
  intro l hl a b h
  exact h
def ZhJ (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
lemma ZjH {u T k} (l : List Nat) (hT : ZhJ T l = true) (s : List Nat)
    (h : Zw u (W T) k ((s.map (Zbg l)).map W).toFinset) : Zw u (W T) k (s.map W).toFinset := by
  rw [show (s.map (Zbg l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def Zy (q : KwD) : KwM := q
def ZjI (_T : Nat) (_q : KwD) : Bool := false
def Zov (_l : List Nat) (_q : KwM) : Bool := false
lemma Zqc {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : ZjI T q = true) (h : Zov l (Zy q) = true) : Zw false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
lemma Zct (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
lemma ZfV (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := Zct (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
lemma Zbh {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
lemma ZaJ (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := ZfV b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
lemma Zdg {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
lemma Zir {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [ZQ, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
lemma Zdh {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← Zir hv]
  rw [ZaJ, Nat.testBit_two_pow_sub_one]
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
lemma Zcw (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (ZU N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [ZU, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := Zcw N m x hx
    change x * (1 + ZU N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (ZU N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * ZU N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + ZU N m * x * 2 ^ N < 2 ^ N + ZU N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = ZU N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * ZU N m + 1) * 2 ^ N := by rw [Nat.mul_comm (ZU N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
lemma Zcx (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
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
      exact Zcx N m x hx i' j (by omega) hj
def Zag (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif Zcv w m then blkM else 0) (Nat.mul (Zag blkM pow2N w ms) pow2N)
lemma Zis (N w : Nat) : ∀ P : List Nat,
    Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, Zag, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := Zis N w ps
    simp only [List.map_cons, Zag, List.length_cons, Nat.succ_mul, ZaI]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
lemma Zit (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, Zag, Zak, ZaI]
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
      exact Zit N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def ZM (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif Zcv w m then 1 else 0) (Nat.mul (ZM w ms) 2)
lemma ZbT (w : Nat) : ∀ Q : List Nat, ZM w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, ZM, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := ZbT w qs
    simp only [List.map_cons, ZM, List.length_cons, Nat.pow_succ, ZaI]
    change ((bif w.testBit q then 1 else 0) ||| (ZM w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
lemma Zdi (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (ZM w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, ZM, Zak, ZaI]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (ZM w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (ZM w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show ZM w (qs.map (Nat.pow 2)) * 2 = ZM w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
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
      change (ZM w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show ZM w (qs.map (Nat.pow 2)) * 2 = ZM w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact Zdi w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
lemma ZfW {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Zw uB (W T) k (l.map W).toFinset := by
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
  · obtain ⟨v, hv, hvp, hvq⟩ := Zcs run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [Zx]; exact hpi.2) (by rw [Zx]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [Zx] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := Zba run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [Zx, Zx, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [Zx, Zx]; exact hw0 x hx
def Zce : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: Zce 15 [x] xs
  | n + 1, acc, x :: xs => Zce n (x :: acc) xs
def Zf (l : List α) : List (List α) := Zce 16 [] l
lemma Zow {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ Zce k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold Zce at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold Zce at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold Zce at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
lemma Zox {l b : List α} {x : α} (hb : b ∈ Zf l) (hx : x ∈ b) : x ∈ l := by
  rcases Zow hb hx with h | h
  · cases h
  · exact h
def Zbv (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
lemma Zcy {l : List α} {i : Nat} {x : α} (h : Zbv (Zf l) i = some x) : x ∈ l := by
  unfold Zbv at h
  cases hb : nth (Zf l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact Zox (Zby hb) (Zby h)
abbrev ZK := List ZP × List KwD × List (List Nat) × List Nat × List Nat
def ZK.cuts (t : ZK) : List ZP := t.1
def ZK.kws (t : ZK) : List KwD := t.2.1
def ZK.perms (t : ZK) : List (List Nat) := t.2.2.1
def ZK.mts (t : ZK) : List Nat := t.2.2.2.1
def ZK.xts (t : ZK) : List Nat := t.2.2.2.2
def Zdz (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match Zbv cuts i with
    | some c => ZfU u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match Zbv kwms (Nat.sub i n0) with
      | some q => Zov (Zab rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), Zbv nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := Zab rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => ZO w s) else kd.all (fun w => ZO (Zbg l w) s))
    | _, _ => false
def ZS : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match ZS ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def Zbw (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if Zdz u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def ZZ (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match Zbw u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match Zbw u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match Zbw u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  Zbw u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def Zax (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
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
def Zdn (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match Zax u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => Zdn u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def ZfX (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match Zdn u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => ZfX u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def ZuW (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := Zag blkM pow2N w PM
  let vw := Nat.mul (ZM w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def ZjJ (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(ZO T s)) then none
  else
    let winfo := s.map (ZuW u blkM pow2N repM allM PM QM)
    ZfX u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (ZS winfo) 0 hs
def ZbL (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZP)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match ZjJ u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => ZbL u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev ZJ (u : Bool) (R : List Nat) (T : Nat) (t : ZK) : Prop :=
  (∀ c ∈ t.cuts, ZbS u R T c) ∧ t.kws.all (ZjI T) = true ∧ t.perms.all (ZhJ T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def ZdA (T : Nat) (t : ZK) : Bool :=
  t.kws.all (ZjI T) && t.perms.all (ZhJ T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
lemma ZH {u R T t} (hc : ∀ c ∈ t.cuts, ZbS u R T c) (h : ZdA T t = true) : ZJ u R T t := by
  simp only [ZdA, Zom, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
lemma ZjK {u R T t k next o rest a b ja jb i} (ht : ZJ u R T t)
    (hn : ∀ s ∈ next, Zw u (W T) k (s.map W).toFinset)
    (ho4 : Zcb u o = true) (nk : (Zac rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zab rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : Zdz u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next) rest a b (nb o a b) ja jb i = true) :
    Zw u (W T) k (Zac rest a b (nb o a b) ja jb).toFinset := by
  unfold Zdz at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : Zbv (Zf next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ Zab rest a b (nb o a b) ja jb, ZO (Zbg l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (Zby hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [ZhJ, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← Zcc]
          apply ZjH l hsym
          have hsub : (((Zab rest a b (nb o a b) ja jb).map (Zbg l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((Zab rest a b (nb o a b) ja jb).map (Zbg l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (Zbg l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, Zou l hlt5 he⟩
            exact hgen _ (ZgS nk)
          have hcard : (s.map W).toFinset.card ≤ (((Zab rest a b (nb o a b) ja jb).map (Zbg l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (Zcy hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : Zbv (Zf (t.kws.map Zy)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← Zcc]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Zcy hg)
          have hqok : ZjI T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (Zab rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [Zdw]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [Zac, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact Zqc (ZgS nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : Zbv (Zf t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact Zot (ht.1 q (Zcy hg)) ho4 nk hi
def ZaV (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ZF (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
lemma ZdB (u : Bool) (P Q : List Nat) : ZF u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
lemma ZV {u P Q m1 m2 l1 l2} (h1 : ZF u P Q m1 l1) (h2 : ZF u P Q m2 l2) :
    ZF u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [Zak, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
lemma Zay {u P Q x} (hx : ZaV u P Q x) : ZF u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
lemma ZrI (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (ZM w (Q.map (Nat.pow 2))) (ZU Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    ZaV u P Q (w, Zag (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (Zag (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (Zag (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (ZM w (Q.map (Nat.pow 2))) (ZU N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := Zis N w P
  have hvw : vw < 2 ^ (M * N) := Zcw N M (ZM w (Q.map (Nat.pow 2))) (ZbT w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact Zdg
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := Zit N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [Zcx N M (ZM w (Q.map (Nat.pow 2))) (ZbT w Q) i j hi hj, Zdi w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, Zdh hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, ZQ, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, ZaU, etu, etv']
    simp only [↓reduceIte]
lemma ZgV (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, ZaV u P Q x) →
    ZF u P Q ((ZS ws).headD 0) (ws.map Prod.fst)
  | [], _ => ZdB u P Q
  | x :: xs, hxs => by
    have ih := ZgV u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := Zay (hxs x (List.mem_cons_self ..))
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
lemma ZdC {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ZF u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
lemma ZdD {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ZF u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ Zdg
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [ZQ, Zdh hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [ZaU, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
lemma Zat (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (Zac rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [Zac, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
lemma Zcf {u : Bool} {R : List Nat} {T0 : Nat} {t : ZK} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : ZJ u R T0 t) (hn : ∀ sx ∈ next, Zw u (W T0) k (sx.map W).toFinset)
    (ho4 : Zcb u o = true) (nk : (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zab (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : ZF u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : Zbw u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Zw u (W T0) k (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold Zbw at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : Zdz u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact ZjK ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact ZfW ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
lemma Ziu {u : Bool} {R : List Nat} {T0 : Nat} {t : ZK} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : ZJ u R T0 t) (hn : ∀ sx ∈ next, Zw u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : ZF u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : ZF u t.mts t.xts kaM [a]) (hkb : ZF u t.mts t.xts kbM [b])
    (hkz : ZF u t.mts t.xts kz [nb o a b])
    (hchk : ZZ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Zw u (W T0) k (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : Zcb u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [Zcb, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (Zac (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := ZaD jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, ZaD ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases Zav hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases Zav h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ Zab (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases ZjF hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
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
  set cuts := Zf t.cuts
  set kwms := Zf (t.kws.map Zy)
  set nx := Zf next
  set m0 := Nat.lor kRest kz
  cases h1 : Zbw u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : Zbw u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : Zbw u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact Zcf ht hn opk nk sub rlen_eq hfit (ZV hkR hkz) (Zat (prefWs ++ bsWs) a b z false false) hchk
        · exact Zcf ht hn opk nk sub rlen_eq hfit (by have h := ZV (ZV hkR hkz) hkb; rwa [List.append_assoc] at h) (Zat (prefWs ++ bsWs) a b z false true) h3
        · exact Zcf ht hn opk nk sub rlen_eq hfit (by have h := ZV (ZV hkR hkz) hka; rwa [List.append_assoc] at h) (Zat (prefWs ++ bsWs) a b z true false) h2
        · exact Zcf ht hn opk nk sub rlen_eq hfit (by have h := ZV (ZV hkR hkz) (ZV hka hkb); rwa [List.append_assoc] at h) (Zat (prefWs ++ bsWs) a b z true true) h1
lemma Zjh {u : Bool} {R : List Nat} {T : Nat} {t : ZK} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : ZJ u R T t) (hn : ∀ sx ∈ next, Zw u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : ZaV u t.mts t.xts (a, ua, va, kaM)) (hb : ZaV u t.mts t.xts (b, ub, vb, kbM))
    (hkR : ZF u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : Zax u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Zw u (W T) k (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    Ziu ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (Zay ha) (Zay hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold Zax at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s then some hs
        else ZZ false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := Zas hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := ZdC (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [ZQ, ZQ, Zak, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ZQ, ZQ]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := Zas hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZO (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := ZdC (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [ZQ, Zak, ZQ, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [Zak, Zak]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s then some hs
        else ZZ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZO (Nat.lor a b) s then some hs1
          else ZZ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZO (Nat.xor a (Nat.land a b)) s then some hs2
            else ZZ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := Zas hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := ZdD (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [ZQ, ZQ]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := Zas hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZO (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := ZdD (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [Zak, Zak]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := Zas hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZO (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := ZdD (u := true) (z := nb 2 a b) (@Zbh ua ub _ ha.1) (@Zbh va vb _ ha.2.1) (fun i j hi hj => by
              rw [ZaJ, ZaJ, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [ZaU, ZQ, ZaU, ZQ]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := Zas hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || ZO (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := ZdD (u := true) (z := nb 3 a b) (@Zbh ub ua _ hb.1) (@Zbh vb va _ hb.2.1) (fun i j hi hj => by
              rw [ZaJ, ZaJ, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [ZaU, ZQ, ZaU, ZQ]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
lemma Zjr {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZP)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaV u P Q x) → ZF u P Q prefK prefWs →
    Zdn u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (ZS ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      ZF u P Q kRest (pW ++ bW) ∧
      Zax u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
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
      have hsuf := ZgV u P Q tl htl
      unfold Zdn at hgo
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
        have hsf_cov : ZF u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := ZV hkP hsf_cov
        cases hpk_eq : Zax u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : ZF u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZV (Zay hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : Zdn u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (ZS tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
lemma ZrJ {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZP)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaV u P Q x) → ZF u P Q prefK prefWs →
    ZfX u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (ZS ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZF u P Q kRest (pW ++ bW) ∧
        Zax u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZF u P Q kRest (pW ++ bW) ∧
        Zax u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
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
      unfold ZfX at hgo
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
        cases hbk0 : Zdn u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : Zdn u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (ZS tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := Zjr tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := Zjr tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : ZF u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZV (Zay hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : ZfX u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (ZS tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
lemma ZuX {u R T E t k next s hs hs_out} (hB : Zz T R E = true) (ht : ZJ u R T t)
    (hn : ∀ sx ∈ next, Zw u (W T) k (sx.map W).toFinset)
    (h : ZjJ u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next) s hs = some hs_out) :
    Zw u (W T) (k + 1) (s.map W).toFinset := by
  have b := ZbJ hB
  unfold ZjJ at h
  dsimp only at h
  cases hpre : asc s && !(ZO T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := ZgT ha
    have lt := (Zil ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := ZcL (lt x hx) b.1 e; subst this
      have : ZO x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (ZuW u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (ZU t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, ZaV u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact ZrI u t.mts t.xts (lt w hw)
    apply Zoo ndW hTm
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
    have hgo' : ZfX u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
        s [] winfo s (ZS winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := ZrJ winfo s [] 0 hs hs_out hfst.symm hwinfo (ZdB u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        ZaV u t.mts t.xts (p1, u1, v1, k1) → ZaV u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ZF u t.mts t.xts kRest (pW ++ bW) →
        Zax u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Zw u (W T) k (Zac (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact Zjh ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (ZfR d a c) fits
      have e : (Zaj (s.map W) (W a) (W c) d ka kb).toFinset = (Zac (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold Zaj Zac; rw [ZfR]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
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
      have hfl := Zof hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [ZfR]; exact (Zig hd _ _).symm) fits
      have e : (Zaj (s.map W) (W a) (W c) d ka kb).toFinset = (Zac (pW ++ bW) c a (nb (ZbV d) c a) kb ka).toFinset := by
        unfold Zaj Zac; rw [ZfR, Zig hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
lemma Zcz {u R T E t k next} (hB : Zz T R E = true) (ht : ZJ u R T t)
    (hn : ∀ sx ∈ next, Zw u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    ZbL u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next) Ws hs = true →
    Zq u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold ZbL at hl
    cases h1 : ZjJ u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact ZuX hB ht hn h1
      · exact Zcz hB ht hn ss hs' hl st hst
def Zoy (t : ZK) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ZU t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ZL (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : ZK)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List ZP)) (kwms : List (List KwM)) : Prop :=
  Zz T R E = true ∧ ZJ u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = ZU t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = Zf t.cuts ∧ kwms = Zf (t.kws.map Zy)
lemma ZE {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : Zz T R E = true) (ht : ZJ u R T t)
    (hc : Zoy t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    ZL u R T E t n0 n1 blkM M N pow2N repM allM PM QM (Zf t.cuts) (Zf (t.kws.map Zy)) := by
  simp only [Zoy, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
lemma Zh {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : ZL u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : Zq u T k next) (hnl : nl = next.length) (hnx : nx = Zf next)
    (h : ZbL u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    Zq u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact Zcz hB ht hI Wpart hs h
def ZdE (cs : List (List Nat)) (i : Nat) : Nat :=
  match Zbv cs i with | some v => v | none => 0
def Ziv : List Nat → List Nat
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
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: Ziv ws
def ZfY (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => ZfY v n (v :: acc)
def Zbx (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := ZdE pal b
      Zbx pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := ZdE pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        Zbx pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            Zbx pal prev n rest2 (ZfY prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else Zbx pal prev n rest (ZfY prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := ZdE pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            Zbx pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            Zbx pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            Zbx pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            Zbx pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def Zb (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  Zbx pal 0 tokens (Ziv ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ZW : List Sig := Zaf [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (ZW.getD i.val zero)
lemma ZrK : List.ofFn (fun i : Fin 6 => ZW.getD i.val zero) = ZW := rfl
lemma sampled (r : Row) : List.ofFn (sample r) = ZW.map (bit r) := by rw [← ZrK, List.map_ofFn]; rfl
lemma Zoz : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
lemma ZgW (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (Zx r (xN 0)).trans (Zbs 0 r)
  | ⟨1, _⟩ => exact (Zx r (xN 1)).trans (Zbs 1 r)
  | ⟨2, _⟩ => exact (Zx r (xN 2)).trans (Zbs 2 r)
  | ⟨3, _⟩ => exact (Zx r (xN 3)).trans (Zbs 3 r)
  | ⟨4, _⟩ => exact (Zx r (xN 4)).trans (Zbs 4 r)
  | ⟨5, _⟩ => exact (Zx r (xN 5)).trans (Zbs 5 r)
lemma ZoA (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (ZgW r)
  rw [he]; exact Zoz r
lemma Ziw (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [Zx]; simp only [fOf, ZoA]
lemma Zjs (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates ZW).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← Zok, Zij _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def ZhK (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
lemma Zix (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (ZhK b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [ZgW]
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
lemma Zji (x : Fin 6 → Bool) :
    sample (ZhK (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [Zix]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
lemma Zjj {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates ZW).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates ZW).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← Zji x]
  change (C.wires (List.ofFn (sample (ZhK (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← Zjs C h C.output (ZhK (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', Ziw]
lemma ZoB (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
lemma ZaE (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact ZoB g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma Zbd (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, ZG g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [ZG, h, Bool.true_eq_false] at this
private lemma ZdF (gs : List Gate) (h : gs.countP ZG = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ ZG g = true ∧
      (∀ x ∈ pre, ZG x = false) ∧ (∀ x ∈ post, ZG x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : ZG g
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
      have hz0 : gs.countP ZG = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : ZG x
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
private lemma ZdG {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma Ziy (gs : List Gate) :
    gs.countP ZG + gs.countP (fun q => !ZG q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases ZG g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def ZjL (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
def ZC (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ ZC T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        ZC T n k (m - 1) (insert (neg a) U))
lemma ZC.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, ZC T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
lemma ZC.stop' {T : Sig} (n k m : Nat) (hp : proper T) : ZC T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
lemma ZC.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : ZC T n k m (insert (bin d a b) U)) :
    ZC T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZC.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : ZC T n k m (insert (neg a) U)) : ZC T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZC.mono {T : Sig} : ∀ {n k m S}, ZC T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → ZC T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
lemma ZC.proper_mem {T : Sig} {n k m S} (h : ZC T n k m S) : ∀ x ∈ S, proper x := by
  refine ZC.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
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
lemma ZC.size {T : Sig} {n k m S} (h : ZC T n k m S) : S.card ≤ k + 1 := by
  refine ZC.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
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
lemma ZC.diff {T : Sig} {n k m S} (h : ZC T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine ZC.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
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
      rw [Zai, Zai, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
lemma ZcM {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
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
lemma ZC.markov {T : Sig} {n k m S} (h : ZC T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine ZC.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (ZcM hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (ZcM hd h12) (ZcM hd h23) (ZcM hd h34)⟩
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
noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (Zk f (observe s))
lemma ZaW (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (Zk f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
lemma ZcA (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (Zk f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
lemma Zaq (f : Row → Row) (a : Sig) :
    Zk f (observe (neg a)) = inv (Zk f (observe a)) := by
  rw [Zjn]; rfl
lemma ZC.contract {T : Sig} {n k m S} (h : ZC T n k m S) (f : Row → Row)
    (nc : ¬Zu (Zk f (observe T))) :
    ∀ {roots : List (Zr Row)} {p bank}, ZB true roots p bank →
      (∀ s ∈ S, Zl true bank (Zk f (observe s))) →
      ∃ q next, ZB true roots q next ∧ Zl true next (Zk f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine ZC.ind (motive := fun k _ S => ∀ {roots : List (Zr Row)} {p bank}, ZB true roots p bank →
      (∀ s ∈ S, Zl true bank (Zk f (observe s))) →
      ∃ q next, ZB true roots q next ∧ Zl true next (Zk f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := Zdf roots d (Or.inl hd) hp ha hb
    rw [← Zbp, ← ZfP] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Zl true n1 (Zk f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [ZcA f hu] at le2
    have m1 := ZaW f a (insert b U)
    have m2 := ZaW f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Zl true bank (Zk f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [Zaq]; exact ZaR rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [ZcA f hu, Zaq, Zdl] at le2
    have m1 := ZaW f a U
    exact ⟨q, nx, r2, hT, by omega⟩
def ZaK (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
lemma ZdH {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply Zam; intro r; rw [Zai, Zx, Zx, ZaU]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
lemma ZcN {T Tp : Nat} (h : ZaK T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [ZaK, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, ZdH])
lemma ZgX {T Tp : Nat} (h : ZaK T Tp = true) (f : Row → Row) {bank : List (Zr Row)}
    (ha : Zl true bank (Zk f (observe (W T)))) : Zl true bank (Zk f (observe (W Tp))) := by
  rcases ZcN h with e | e
  · rwa [← e]
  · rw [e, Zaq] at ha
    have := ZaR rfl ha; rwa [ZaN] at this
lemma ZuY {T Tp : Nat} (h : ZaK T Tp = true) (f : Row → Row)
    (nc : ¬Zu (Zk f (observe (W Tp)))) : ¬Zu (Zk f (observe (W T))) := by
  rcases ZcN h with e | e
  · rwa [e]
  · rw [e, Zaq]; intro hc; exact nc (ZaN (Zk f (observe (W Tp))) ▸ Zau hc)
def ZbD (k : Nat) (l : List Nat) (c : ZP) : Bool :=
  match Zan true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma ZjM (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
lemma Zqd {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : ZP} (hc : ZbS true R Tp c) (hr : ZaK T Tp = true)
    (nd : (l.map W).Nodup) (h : ZbD k l c = true) : ∀ n m, ¬ZC (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold ZbD at h
  cases hr0 : Zan true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := Zbu dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Zl true bank (Zk f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (ZuY hr f nc) hreach hs
    have hb := lo q nx r2 (ZgX hr f hT)
    rw [ZjM f nd] at le2
    have := Zjp dom l
    omega
def tbP (w r : Nat) : Bool := Zcv w (Nat.pow 2 r)
lemma ZoC (w r : Nat) : tbP w r = w.testBit r := ZaI w r
def ZcO (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma Ziz {T k m p q : Nat} {l : List Nat} (h : ZcO T m p q l = true) :
    ∀ n, ¬ZC (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZcO, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, ZoC] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, tp⟩, tq⟩, hl⟩ := h
  let r : Row := ⟨p, hp⟩
  let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (Zx r T).trans tp
  have ts : bit s (W T) = false := (Zx s T).trans tq
  cases hm : Nat.beq m 0
  · obtain ⟨v, hv, hne⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have c := hl x hx
    simp only [hm, Bool.cond_false, beq_iff_eq] at c
    exact hne (by rw [Zx, Zx]; exact c)
  · have lr : LeS (l.map W).toFinset r s := by
      intro e he hre
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have c := hl x hx
      simp only [hm, Bool.cond_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rw [Zx] at hre ⊢
      rcases c with c | c
      · change x.testBit p = true at hre; rw [c] at hre; exact Bool.noConfusion hre
      · exact c
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def ZbW (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
lemma ZgY {T k m c : Nat} {l : List Nat} (h : ZbW T m c l = true) :
    ∀ n, ¬ZC (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZbW, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, ZoC, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, t1⟩, t2⟩, t3⟩, t4⟩, hl⟩ := h
  have l64 : ∀ x, x % 64 < 64 := fun x => Nat.mod_lt _ (by omega)
  let r1 : Row := ⟨c % 64, l64 _⟩
  let r2 : Row := ⟨c / 64 % 64, l64 _⟩
  let r3 : Row := ⟨c / 4096 % 64, l64 _⟩
  let r4 : Row := ⟨c / 262144 % 64, l64 _⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [Zx] at hre ⊢; exact hij x hx hre
  have imp : ∀ {a b : Bool}, (a = false ∨ b = true) → a = true → b = true := by
    intro a b h ha; rcases h with h | h
    · rw [ha] at h; exact Bool.noConfusion h
    · exact h
  exact (run.markov).2 hm r1 r2 r3 r4
    (le r1 r2 fun x hx => imp (hl x hx).1.1) (le r2 r3 fun x hx => imp (hl x hx).1.2) (le r3 r4 fun x hx => imp (hl x hx).2)
    ((Zx _ _).trans t1) ((Zx _ _).trans t2) ((Zx _ _).trans t3) ((Zx _ _).trans t4)
def ZjN (T p q : Nat) : Bool := Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q)
def ZhL (m p q : Nat) (l : List Nat) : Bool :=
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma Zqe {T m p q : Nat} {l : List Nat} (h1 : ZjN T p q = true) (h2 : ZhL m p q l = true) :
    ZcO T m p q l = true := by
  unfold ZcO; unfold ZjN at h1; unfold ZhL at h2; rw [h1, h2]; rfl
def ZiA (T c : Nat) : Bool :=
  tbP T (c % 64) && !(tbP T (c / 64 % 64)) && tbP T (c / 4096 % 64) && !(tbP T (c / 262144 % 64))
def ZdI (m c : Nat) (l : List Nat) : Bool :=
  Nat.ble m 1 && l.all (fun e => (!(tbP e (c % 64)) || tbP e (c / 64 % 64)) && (!(tbP e (c / 64 % 64)) || tbP e (c / 4096 % 64)) &&
    (!(tbP e (c / 4096 % 64)) || tbP e (c / 262144 % 64)))
lemma ZoD {T m c : Nat} {l : List Nat} (h1 : ZiA T c = true) (h2 : ZdI m c l = true) :
    ZbW T m c l = true := by
  unfold ZiA at h1; unfold ZdI at h2; unfold ZbW
  simp only [Bool.and_eq_true] at h1 h2 ⊢
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  exact ⟨⟨⟨⟨⟨b1, a1⟩, a2⟩, a3⟩, a4⟩, b2⟩
def ZaX (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: ZaX w xs
def ZcP (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || ZO z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def ZcQ (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif ZO z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def Zbm (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then ZcP s k m a b (ZaX b (ZaX a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => ZcQ s k m a (ZaX a s)) else [])
abbrev Zi := List Nat × Nat × Nat
def Zbe (T : Nat) (cuts : List ZP) (D : List Zi) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => ZbD k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => ZO x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then ZcO T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => ZbW T m c kid
  | none => false
def ZcR (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then ZhL m (c / 64) (c % 64) kid else ZdI m (c - 4096) kid)
def ZcS (T : Nat) (CP : List Nat) : Bool :=
  CP.all (fun c => bif Nat.blt c 4096 then ZjN T (c / 64) (c % 64) else ZiA T (c - 4096))
def Zao (T : Nat) (cuts : List ZP) (D : List Zi) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || ZcR T CP kid m then Zao T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif Zbe T cuts D CH kid k m h then Zao T cuts D CH CP ks hs' else none
def Zcg (T : Nat) (cuts : List ZP) (D : List Zi) (CH CP : List Nat) (e : Zi) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZO T e.1) then Zao T cuts D CH CP (Zbm e.1 e.2.1 e.2.2) hs else none
def ZcJ (T : Nat) (cuts : List ZP) (D : List Zi) (CH CP : List Nat) : List Zi → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match Zcg T cuts D CH CP e hs with
    | none => false
    | some hs' => ZcJ T cuts D CH CP es hs'
def Zrg (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else ZdE WS (c % B - 1) :: Zrg WS B f (c / B)
def Zn (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List Zi :=
  cs.map (fun c => (Zrg WS B 16 (c / 4), t - c % 4, c % 4))
def unW (n : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => n % 18446744073709551616 :: unW (n / 18446744073709551616) f
def unB (b x : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => x % 2 ^ b :: unB b (x / 2 ^ b) f
def Zm (nc nD : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | p, h :: hs =>
    bif Nat.ble 1048576 h then (nc + (p + (h - 1048576) - 128)) :: Zm nc nD (p + (h - 1048576) - 128) hs
    else h :: Zm nc nD (bif Nat.ble nc h && Nat.blt h (nc + nD) then h - nc else p) hs
def Zrh (T : Nat) (e : Zi) : Prop := ∀ n, ¬ZC (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def Zc (T : Nat) (D : List Zi) : Prop := ∀ e ∈ D, Zrh T e
lemma ZdJ (T : Nat) : Zc T [] := fun _ h => by cases h
lemma Za {T D1 D2} (h1 : Zc T D1) (h2 : Zc T D2) : Zc T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
lemma ZbE {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    Zao T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || ZcR T CP x.1 x.2.2) = true ∨
      ∃ h, Zbe T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold Zao at hc
    cases he : (Nat.blt (k + 1) kid.length || ZcR T CP kid m)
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
lemma Zqf {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zi} {CH CP : List Nat}
    (hraw : ZaK T Tp = true) (hcuts : ∀ x ∈ cuts, ZbS true R Tp x) (hD : Zc T D) (hH : ZcS T CP = true)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || ZcR T CP kid m) = true ∨ ∃ h, Zbe T cuts D CH kid k m h = true) :
    ∀ n, ¬ZC (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, hcm, hc⟩ := List.any_eq_true.mp h
      have hh := List.all_eq_true.mp hH c hcm
      cases hb : Nat.blt c 4096
      · rw [hb] at hc hh; exact ZgY (ZoD hh hc) n run
      · rw [hb] at hc hh; exact Ziz (Zqe hh hc) n run
  unfold Zbe at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact ZgY h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact Ziz h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (Zby hn)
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
      exact Zqd (hcuts c (Zby hn)) hraw nd h n m run
lemma Zch {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (ZaX w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := Zch hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [ZaX, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (ZcL (h x (List.mem_cons_self ..)) hw h')
      simp only [ZaX, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
lemma ZiB (w : Nat) : ∀ (l : List Nat), ∀ x ∈ ZaX w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold ZaX at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ZiB w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
lemma ZoE {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
lemma Zjt {z : Nat} {s : List Nat} (h : z ∈ s) : ZO z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
lemma Zqg (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
lemma ZiC {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : ZO z s = false := by
  cases hm1 : ZO z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)
lemma ZjO {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zi} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaK T Tp = true) (hcuts : ∀ x ∈ cuts, ZbS true R Tp x) (hD : Zc T D) (hH : ZcS T CP = true)
    {e : Zi} {hs r : List Nat} (h : Zcg T cuts D CH CP e hs = some r) : Zrh T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold Zcg at h
  cases hst : (asc s && !(ZO T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := ZgT hasc
  have s64 := (Zil hasc).2
  have allk := ZbE _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ Zbm s k m, (x.1.map W).Nodup → ∀ n, ¬ZC (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => Zqf hraw hcuts hD hH nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcL (s64 a ha) hT ea] at ha
    rw [Zjt ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcL (s64 a ha) hT ea] at ha
    rw [Zjt ha] at hTs; exact Bool.noConfusion hTs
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
        rw [ZfR]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, ZoE hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := ZaX y (ZaX x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := Zch (s64 x hx) s s64'
        have h2 := Zch (s64 y hy) (ZaX x s) (fun t ht => s64 t (ZiB _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ Zbm s k m := by
        unfold Zbm
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold ZcP
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || ZO (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, Zon])⟩, ZiC hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, Zca, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [Zbl (swnd.erase _), Zbl swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (ZcL (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, ZaO, ZaO, restS, Zeq]
        congr 1
        exact ZaH (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, ZaD ka _ _ (ZaD kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases Zav hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases Zav hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases Zav hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := ZdH.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := ZaX a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := Zch (s64 a ha) s s64'
    have kmem : kid ∈ Zbm s k m := by
      unfold Zbm
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold ZcQ
      dsimp only; rw [ZiC hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, Zca, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, ZaO, Zbl swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact Zqg (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, ZaD ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases Zav hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
lemma ZiD {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zi} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaK T Tp = true) (hcuts : ∀ x ∈ cuts, ZbS true R Tp x) (hD : Zc T D) (hH : ZcS T CP = true) :
    ∀ (D' : List Zi) (hs : List Nat), ZcJ T cuts D CH CP D' hs = true → Zc T D'
  | [], _, _ => ZdJ T
  | e :: es, hs, h => by
    unfold ZcJ at h
    cases hst : Zcg T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ZjO hT hraw hcuts hD hH hst
      · exact ZiD hT hraw hcuts hD hH es hs' h x hx
lemma Zdj {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
lemma ZjP (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (ZG g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (ZG g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : ZG g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => ZbI a)
    have r := ZpY false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold ZaG represented at r; rw [ZbI] at r
      exact absurd hp (r.resolve_left hn)
    · rw [ZbI] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [ZG] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := ZbZ hp
      exact ⟨w.getD i zero, Zdj rfl pa.1, pa, rfl⟩
lemma Zqh {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, ZC T n (gs.countP (fun g => !ZG g)) (gs.countP ZG) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, ZC.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !ZG g) = gs.countP (fun g => !ZG g) + (if ZG g then 0 else 1) := by
      rw [List.countP_cons]; try (cases ZG g <;> simp)
    have c2 : (g :: gs).countP ZG = gs.countP ZG + (if ZG g then 1 else 0) := by
      rw [List.countP_cons]; try (cases ZG g <;> simp)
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
      rcases ZjP w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply ZC.two' hd pa pb hab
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
        · apply ZC.one' pa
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
lemma Zjk {T p0 p1 p2 p3 : Nat} (hnm : ZjL T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP ZG := by
  classical
  simp only [ZjL, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  have twoNots : 2 ≤ C.gates.countP ZG := by
    by_contra hlt2
    have hle1 : C.gates.countP ZG ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := Zoz ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP ZG) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, ZG g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        ZaE C.gates (Zbd C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (ZbN p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP ZG = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := ZdF C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [ZG, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        ZaE pre (Zbd pre lgpre hpre) (x p0) (x p1) rfl (ZbN p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        ZaE pre (Zbd pre lgpre hpre) (x p1) (x p2) rfl (ZbN p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        ZaE pre (Zbd pre lgpre hpre) (x p2) (x p3) rfl (ZbN p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [ZbM, ZbM]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [ZbM, ZbM]; simp only [x, List.length_ofFn]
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
        have hstep23 := ZdG l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply ZaE post (Zbd post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := Zbq g hgop hpre01 hv1
        have hstep01 := ZdG l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply ZaE post (Zbd post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
lemma Zdu {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : ZaK T Tp = true) (hnm : ZjL T p0 p1 p2 p3 = true)
    (hB : Zz Tp [0, 1, 2, 3, 4, 5] E = true) (hf : ZX true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : Zc T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := Zjk hnm C legal correct
  have hsum := Ziy C.gates
  have b := ZbJ hB
  have hT64 : T < 2 ^ 64 := by simp only [ZaK, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases ZcN hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply ZbZ; rw [Zih]; exact b.2.2.2.2.2
  have goalEq : (execute C.gates ZW).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (Zjs C legal C.output r).trans ((correct (sample r)).trans (Ziw T r).symm)
  obtain ⟨n, S, run, sub⟩ := Zqh C.gates ZW legal pT (Zdj goalEq pT.1)
  have eqS : S = ZW.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases ZcN hraw with e | e
        · rwa [e]
        · rw [e, Zai, Zai]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP ZG
  · have nc : ¬Zu (Zk id (observe (W T))) := Zbb pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (ZB.start (u := true) (roots := ZW.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (ZgX hraw id hT)
    omega
  · have m2 : C.gates.countP ZG = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = ZW.toFinset := by
      simp only [ZW, Zaf, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
noncomputable def ZfZ (p : Nat → Bool) (l : List Nat) : Bool := List.rec true (fun h _ r => p h && r) l
lemma ZcT (p : Nat → Bool) : ∀ l, ZfZ p l = l.all p
  | [] => rfl
  | h :: t => by show (p h && ZfZ p t) = _; rw [ZcT p t]; rfl
noncomputable def Zdo (z : Nat) (l : List Nat) : Bool := List.rec false (fun x _ r => Nat.beq x z || r) l
lemma ZbX (z : Nat) : ∀ l, Zdo z l = ZO z l
  | [] => rfl
  | h :: t => by show (Nat.beq h z || Zdo z t) = _; rw [ZbX z t]; unfold ZO; rfl
noncomputable def ZbU {α : Type} (l : List α) : Nat := List.rec 0 (fun _ _ r => r + 1) l
lemma ZcU {α : Type} : ∀ l : List α, ZbU l = l.length
  | [] => rfl
  | _ :: t => by show ZbU t + 1 = _; rw [ZcU t]; rfl
noncomputable def ZiE {α : Type} (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none) (fun x _ r n => bif Nat.beq n 0 then some x else r (n - 1)) l
lemma Zju {α : Type} : ∀ (l : List α) (n : Nat), ZiE l n = nth l n
  | [], _ => rfl
  | x :: t, 0 => rfl
  | x :: t, n + 1 => by
    show (bif Nat.beq (n + 1) 0 then some x else ZiE t (n + 1 - 1)) = _
    rw [show Nat.beq (n + 1) 0 = false from rfl, Nat.add_sub_cancel, Zju t n]; rfl
abbrev ZbF := List (List Nat × Nat × Nat)
noncomputable def Zga (l1 l2 : ZbF) : ZbF := List.rec l2 (fun h _ r => h :: r) l1
lemma ZcV (l2 : ZbF) : ∀ l1, Zga l1 l2 = l1 ++ l2
  | [] => rfl
  | h :: t => by show h :: Zga t l2 = _; rw [ZcV l2 t]; rfl
noncomputable def fmR (f : Nat → ZbF) (l : List Nat) : ZbF := List.rec [] (fun h _ r => Zga (f h) r) l
lemma ZoF (f : Nat → ZbF) : ∀ l, fmR f l = l.flatMap f
  | [] => rfl
  | h :: t => by show Zga (f h) (fmR f t) = _; rw [ZcV, ZoF f t, List.flatMap_cons]
noncomputable def ZiF (w : Nat) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun x xs r => bif Nat.beq x w then xs else x :: r) l
lemma Zjv (w : Nat) : ∀ l, ZiF w l = ZaX w l
  | [] => rfl
  | x :: t => by show (bif Nat.beq x w then t else x :: ZiF w t) = _; rw [Zjv w t]; rfl
noncomputable def Zqi (s : List Nat) (k m a b : Nat) (rest : List Nat) : ZbF :=
  Zga (let z := Nat.land a b
    bif Nat.beq z 0 || Nat.beq z full || Zdo z s then [] else
    [(z :: a :: b :: rest, k - 1, m), (z :: a :: rest, k - 1, m), (z :: b :: rest, k - 1, m), (z :: rest, k - 1, m)])
   (let z := Nat.lor a b
    bif Nat.beq z 0 || Nat.beq z full || Zdo z s then [] else
    [(z :: a :: b :: rest, k - 1, m), (z :: a :: rest, k - 1, m), (z :: b :: rest, k - 1, m), (z :: rest, k - 1, m)])
lemma ZrL (s : List Nat) (k m a b : Nat) (rest : List Nat) : Zqi s k m a b rest = ZcP s k m a b rest := by
  unfold Zqi ZcP
  have e10 : Nat.beq 1 0 = false := rfl
  simp only [e10, ZcV, ZbX, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, nb, kept, List.append_nil,
    Nat.beq_refl, Bool.false_eq_true, cond_true, cond_false, ite_true, ite_false, List.cons_append, List.nil_append]
noncomputable def Zqj (s : List Nat) (k m a : Nat) (rest : List Nat) : ZbF :=
  let z := Nat.xor a full
  bif Zdo z s then [] else [(z :: a :: rest, k, m - 1), (z :: rest, k, m - 1)]
lemma ZrM (s : List Nat) (k m a : Nat) (rest : List Nat) : Zqj s k m a rest = ZcQ s k m a rest := by
  unfold Zqj ZcQ
  simp only [ZbX, List.map_cons, List.map_nil, kept, ite_true, Bool.false_eq_true, ite_false]
noncomputable def ZjQ (s : List Nat) (k m : Nat) : ZbF :=
  Zga (bif Nat.blt 0 k then fmR (fun a => fmR (fun b =>
      bif Nat.blt a b then Zqi s k m a b (ZiF b (ZiF a s)) else []) s) s else [])
  (bif Nat.blt 0 m then fmR (fun a => Zqj s k m a (ZiF a s)) s else [])
lemma Zqk (s : List Nat) (k m : Nat) : ZjQ s k m = Zbm s k m := by
  unfold ZjQ Zbm
  simp only [ZcV, ZoF, Zjv, ZrL, ZrM]
noncomputable def Zql (p : Nat → Bool) (l : List Nat) : Bool := List.rec false (fun h _ r => p h || r) l
lemma Zjw (p : Nat → Bool) : ∀ l, Zql p l = l.any p
  | [] => rfl
  | h :: t => by show (p h || Zql p t) = _; rw [Zjw p t]; rfl
noncomputable def ZhM (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  Zql (fun c => bif Nat.blt c 4096 then
      (bif Nat.beq m 0 then ZfZ (fun e => !(tbP e (c / 64)) || tbP e (c % 64)) kid else ZfZ (fun e => !(xor (tbP e (c / 64)) (tbP e (c % 64)))) kid)
    else Nat.ble m 1 && ZfZ (fun e => (!(tbP e ((c - 4096) % 64)) || tbP e ((c - 4096) / 64 % 64)) &&
      (!(tbP e ((c - 4096) / 64 % 64)) || tbP e ((c - 4096) / 4096 % 64)) &&
      (!(tbP e ((c - 4096) / 4096 % 64)) || tbP e ((c - 4096) / 262144 % 64))) kid) CP
lemma ZrN (x y : Bool) : (!(xor x y)) = (x == y) := by cases x <;> cases y <;> rfl
lemma ZiG (T : Nat) (CP kid : List Nat) (m : Nat) : ZhM CP kid m = ZcR T CP kid m := by
  unfold ZhM ZcR ZhL ZdI; rw [Zjw]; congr 1; funext c
  cases Nat.blt c 4096
  · simp only [Bool.cond_false, ZcT]
  · cases Nat.beq m 0 <;> simp only [Bool.cond_true, Bool.cond_false, ZcT, ZrN]
noncomputable def avR (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ r => (Nat.beq x m || (u && Nat.beq x (Nat.xor d m))) || r) P
lemma ZoG (u : Bool) (d : Nat) (m : Nat) : ∀ P, avR u d P m = avD u d P m
  | [] => rfl
  | x :: t => by
    show ((Nat.beq x m || (u && Nat.beq x (Nat.xor d m))) || avR u d t m) = _
    rw [ZoG u d m t]; unfold avD; rfl
noncomputable def ZhN (u : Bool) (d : Nat) (P : List Nat) (l : List Nat) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun acc => some acc) (fun v _ r acc =>
    bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then r (Nat.add acc 1)
    else bif avR u d P (Nat.land v d) then r acc else none) l
lemma Zdp (u : Bool) (d : Nat) (P : List Nat) : ∀ (l : List Nat) (acc : Nat), ZhN u d P l acc = Zan u d P l acc
  | [], _ => rfl
  | v :: vs, acc => by
    show (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then ZhN u d P vs (Nat.add acc 1)
      else bif avR u d P (Nat.land v d) then ZhN u d P vs acc else none) = _
    rw [Zan, ZoG, Zdp u d P vs, Zdp u d P vs]
    cases (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) <;> cases avD u d P (Nat.land v d) <;> rfl
noncomputable def ZiH (k : Nat) (l : List Nat) (c : ZP) : Bool :=
  match ZhN true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma ZoH (k : Nat) (l : List Nat) (c : ZP) : ZiH k l c = ZbD k l c := by
  unfold ZiH ZbD; rw [Zdp]
noncomputable def ZhO (T : Nat) (cuts : List ZP) (D : List Zi) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h (ZbU cuts) then (match ZiE cuts h with | some c => ZiH k kid c | none => false) else
  let h1 := h - ZbU cuts
  bif Nat.blt h1 (ZbU D) then (match ZiE D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq (ZbU e.1) (ZbU kid) && ZfZ (fun x => Zdo x e.1) kid
    | none => false) else
  let h2 := h1 - ZbU D
  bif Nat.blt h2 4096 then ZcO T m (h2 / 64) (h2 % 64) kid else
  match ZiE CH (h2 - 4096) with
  | some c => ZbW T m c kid
  | none => false
lemma Zqm (T : Nat) (cuts : List ZP) (D : List Zi) (CH : List Nat) (kid : List Nat) (k m h : Nat) :
    ZhO T cuts D CH kid k m h = Zbe T cuts D CH kid k m h := by
  unfold ZhO Zbe; simp only [ZcU, Zju, ZcT, ZbX, ZoH]
noncomputable def ZdK (T : Nat) (cuts : List ZP) (D : List Zi) (CH CP : List Nat) (ks : ZbF) : List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → Option (List Nat)) (fun hs => some hs) (fun x _ r hs =>
    bif Nat.blt (x.2.1 + 1) (ZbU x.1) || ZhM CP x.1 x.2.2 then r hs else
    match hs with
    | [] => none
    | h :: hs' => bif ZhO T cuts D CH x.1 x.2.1 x.2.2 h then r hs' else none) ks
lemma ZcB (T : Nat) (cuts : List ZP) (D : List Zi) (CH CP : List Nat) :
    ∀ (ks : ZbF) (hs : List Nat), ZdK T cuts D CH CP ks hs = Zao T cuts D CH CP ks hs
  | [], _ => rfl
  | (kid, k, m) :: ks, hs => by
    show (bif Nat.blt (k + 1) (ZbU kid) || ZhM CP kid m then ZdK T cuts D CH CP ks hs else
      match hs with
      | [] => none
      | h :: hs' => bif ZhO T cuts D CH kid k m h then ZdK T cuts D CH CP ks hs' else none) = _
    cases hs with
    | nil => rw [Zao.eq_2, ZcU, ZiG T]; simp only [ZcB T cuts D CH CP ks]
    | cons h hs' => rw [Zao.eq_3, ZcU, ZiG T]; simp only [Zqm, ZcB T cuts D CH CP ks]
noncomputable def stR (T : Nat) (cuts : List ZP) (D : List Zi) (CH CP : List Nat) (e : Zi) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(Zdo T e.1) then ZdK T cuts D CH CP (ZjQ e.1 e.2.1 e.2.2) hs else none
noncomputable def ZdL (T : Nat) (cuts : List ZP) (D : List Zi) (CH CP : List Nat) (D' : List Zi) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true) (fun e _ r hs =>
    match stR T cuts D CH CP e hs with
    | none => false
    | some hs' => r hs') D'
lemma ZiI (T : Nat) (cuts : List ZP) (D : List Zi) (CH CP : List Nat) :
    ∀ (D' : List Zi) (hs : List Nat), ZdL T cuts D CH CP D' hs = ZcJ T cuts D CH CP D' hs
  | [], _ => rfl
  | e :: es, hs => by
    have hst : stR T cuts D CH CP e hs = Zcg T cuts D CH CP e hs := by
      unfold stR Zcg; rw [ZbX, Zqk, ZcB]
    show (match stR T cuts D CH CP e hs with
      | none => false
      | some hs' => ZdL T cuts D CH CP es hs') = _
    rw [hst, ZcJ]
    cases Zcg T cuts D CH CP e hs with
    | none => rfl
    | some hs' => exact ZiI T cuts D CH CP es hs'
lemma ZiJ {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zi} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaK T Tp = true) (hcuts : ∀ x ∈ cuts, ZbS true R Tp x) (hD : Zc T D) (hH : ZcS T CP = true)
    (D' : List Zi) (hs : List Nat) (h : ZdL T cuts D CH CP D' hs = true) : Zc T D' :=
  ZiD hT hraw hcuts hD hH D' hs (by rw [← ZiI]; exact h)
def w0 : Nat := 0xf0f0f0f0f0f0f0f0
def w1 : Nat := 0xffff0000ffff0000
def w2 : Nat := 0xaaaaaaaaaaaaaaaa
def w3 : Nat := 0xcccccccccccccccc
def w4 : Nat := 0xff00ff00ff00ff00
def w5 : Nat := 0xffffffff00000000
def w6 : Nat := 0x3333333333333333
def w7 : Nat := 0xfff0fff0fff0fff0
def w8 : Nat := 0xcccccccc00000000
def w9 : Nat := 0xc0c0c0c0c0c0c0c0
def w10 : Nat := 0xfffff0f0fffff0f0
def w11 : Nat := 0xa0a0a0a0a0a0a0a0
def w12 : Nat := 0xffffff00ffffff00
def w13 : Nat := 0x33333333ffffffff
def w14 : Nat := 0xfcfcfcfcfcfcfcfc
def w15 : Nat := 0xeaeaeaeaeaeaeaea
def w16 : Nat := 0xffffaaaaffffaaaa
def w17 : Nat := 0x8888888888888888
def w18 : Nat := 0xff000000ff00
def w19 : Nat := 0xe0e0e0e0e0e0e0e0
def w20 : Nat := 0xccccc0c0ccccc0c0
def w21 : Nat := 0x3030303030303030
def w22 : Nat := 0xfffffff0fffffff0
def w23 : Nat := 0xfafafafafafafafa
def w24 : Nat := 0xaaaaa0a0aaaaa0a0
def w25 : Nat := 0xeeeeeeeeeeeeeeee
def w26 : Nat := 0xcc00cc00cc00cc00
def w27 : Nat := 0xffff3333ffff3333
def w28 : Nat := 0xffa0ffa0ffa0ffa0
def w29 : Nat := 0xffc0ffc0ffc0ffc0
def w30 : Nat := 0xffaaffaaffaaffaa
def w31 : Nat := 0xa8a8a8a8a8a8a8a8
def w32 : Nat := 0xecececececececec
def w33 : Nat := 0xf000f000f000f000
def w34 : Nat := 0xffffa0a0ffffa0a0
def w35 : Nat := 0xc0c0c0c000000000
def w36 : Nat := 0xcc00cc00cc00cc
def w37 : Nat := 0x303030303030303
def w38 : Nat := 0x2222222222222222
def w39 : Nat := 0xf000f000f000f0
def w40 : Nat := 0xf0f03030f0f03030
def w41 : Nat := 0xf3f3f3f3f3f3f3f3
def w42 : Nat := 0xf0f00000f0f0
def w43 : Nat := 0xffffc0c0ffffc0c0
def w44 : Nat := 0xf0f00000f0f00000
def w45 : Nat := 0xeeeeeeee00000000
def w46 : Nat := 0xfcfcfcfc00000000
def w47 : Nat := 0xff00aa00ff00aa
def w48 : Nat := 0x8888888800000000
def w49 : Nat := 0xf030f030f030f030
def w50 : Nat := 0xccc0ccc0ccc0ccc
def w51 : Nat := 0xf0000000f
def w52 : Nat := 0xffff3030ffff3030
def w53 : Nat := 0xfafafafa00000000
def w54 : Nat := 0xffffccccffffcccc
def w55 : Nat := 0x3030303ffffffff
def w56 : Nat := 0xeaeaeaea00000000
def w57 : Nat := 0xf000f000f000f00
def w58 : Nat := 0xbbbbbbbbbbbbbbbb
def w59 : Nat := 0x8080808080808080
def w60 : Nat := 0xf0f0c0c0f0f0c0c0
def w61 : Nat := 0xffffcccc00000000
def w62 : Nat := 0xffff3333ffffffff
def w63 : Nat := 0xeaeaeaeaaaaaaaaa
def w64 : Nat := 0xc0c0c0c0c0c0c0c
def w65 : Nat := 0x333300003333
def w66 : Nat := 0xc8c8c8c8c8c8c8c8
def w67 : Nat := 0xf0f0a0a0f0f0a0a0
def w68 : Nat := 0xecececec00000000
def w69 : Nat := 0xfcfcfcfcf0f0f0f0
def w70 : Nat := 0x1313131313131313
def w71 : Nat := 0xa8a8a8a8a0a0a0a0
def w72 : Nat := 0xc8c8c8c800000000
def w73 : Nat := 0xe0e0e0e0a0a0a0a0
def w74 : Nat := 0xeeeee0e0eeeee0e0
def w75 : Nat := 0x3300330033003300
def w76 : Nat := 0x3333ffffffff
def w77 : Nat := 0xccccc0c000000000
def w78 : Nat := 0xaa00aa00aa00aa00
def w79 : Nat := 0xfc30fc30fc30fc30
def w80 : Nat := 0xfffffafafffffafa
def w81 : Nat := 0xf3f3f3f3ffffffff
def w82 : Nat := 0xfffffcfcfffffcfc
def w83 : Nat := 0xaaaaa8a8aaaaa8a8
def w84 : Nat := 0xb0b0b0b0b0b0b0b0
def w85 : Nat := 0xfc00fc00fc00fc00
def w86 : Nat := 0xff000f00ff000f00
def w87 : Nat := 0x5500550055005500
def w88 : Nat := 0xeeeeeeeeaaaaaaaa
def w89 : Nat := 0x5f005f005f005f00
def w90 : Nat := 0xfcccfcccfcccfccc
def w91 : Nat := 0xf0f000f0f0f000f0
def w92 : Nat := 0x8a8a8a8a8a8a8a8a
def w93 : Nat := 0xffff2222ffff2222
def w94 : Nat := 0xffe0ffe0ffe0ffe0
def w95 : Nat := 0xf0f03030f0f0f0f0
def w96 : Nat := 0xf300f300f300f300
def w97 : Nat := 0xa2a2a2a2a2a2a2a2
def w98 : Nat := 0xaaaa2222aaaa2222
def w99 : Nat := 0xfffff3f3fffff3f3
def w100 : Nat := 0xbbbbbbbbffffffff
def w101 : Nat := 0x3737373737373737
def w102 : Nat := 0xffffe0e0ffffe0e0
def w103 : Nat := 0x13131313ffffffff
def w104 : Nat := 0xffff3030fffff0f0
def w105 : Nat := 0x37373737ffffffff
def w106 : Nat := 0xf2f2f2f2f2f2f2f2
def w107 : Nat := 0xcf00cf00cf00cf00
def w108 : Nat := 0xb3b3b3b3b3b3b3b3
def w109 : Nat := 0xffc0ffc0ff00ff00
def w110 : Nat := 0xffffc0c0ffff0000
def w111 : Nat := 0xfffffcfc00000000
def w112 : Nat := 0x5050505050505050
def w113 : Nat := 0x30f030f030f030f0
def w114 : Nat := 0xaaa0aaa0aaa0aaa0
def w115 : Nat := 0xaa00aa00aa00aa
def w116 : Nat := 0xcccc00cccccc00cc
def w117 : Nat := 0xffff0f00ffff0f00
def w118 : Nat := 0xf0fcf0fcf0fcf0fc
def w119 : Nat := 0xffccffccffccffcc
def w120 : Nat := 0x2020202020202020
def w121 : Nat := 0x30300000303
def w122 : Nat := 0xa0a0a0a0a0a0a0a
def w123 : Nat := 0xccc0ccc0ccc0ccc0
def w124 : Nat := 0x3030f0303030f030
def w125 : Nat := 0xfaaafaaafaaafaaa
def w126 : Nat := 0x33ff22aa33ff22aa
def w127 : Nat := 0x3330333033303330
def w128 : Nat := 0xffffccccffff0000
def w129 : Nat := 0x8080808000000000
def w130 : Nat := 0xccccc8c8ccccc8c8
def w131 : Nat := 0xf0f0c0c0f0f00000
def w132 : Nat := 0xfffffafa00000000
def w133 : Nat := 0xe2e2e2e2e2e2e2e2
def w134 : Nat := 0xccccc8c800000000
def w135 : Nat := 0xf0000000f000
def w136 : Nat := 0xffff00ccffff00cc
def w137 : Nat := 0xcc0ccc0ccc0ccc0c
def w138 : Nat := 0xfff0ffa0fff0ffa0
def w139 : Nat := 0xffffffa0ffffffa0
def w140 : Nat := 0x303ffffffff
def w141 : Nat := 0xffffff30ffffff30
def w142 : Nat := 0xa2a2a2a2aaaaaaaa
def w143 : Nat := 0xd0d0d0d0d0d0d0d0
def w144 : Nat := 0x50f050f050f050f0
def w145 : Nat := 0xcfcf8a8acfcf8a8a
def w146 : Nat := 0xccccffccccccffcc
def w147 : Nat := 0xff00ff00ff00ff0
def w148 : Nat := 0xeeaaeeaaeeaaeeaa
def w149 : Nat := 0xcccc0c0ccccc0c0c
def w150 : Nat := 0xffaa0000ffaa0000
def w151 : Nat := 0x88aa88aa88aa88aa
def w152 : Nat := 0xc0f0c0f0c0f0c0f0
def w153 : Nat := 0xcccc8888cccc8888
def w154 : Nat := 0xf8f8f8f8f8f8f8f8
def w155 : Nat := 0xf0f0f3f3f0f0f3f3
def w156 : Nat := 0x30303030f0f0f0f
def w157 : Nat := 0x707070707070707
def w158 : Nat := 0x22222222aaaaaaaa
def w159 : Nat := 0x30303030f0f0f0f0
def w160 : Nat := 0xc0c08080c0c08080
def w161 : Nat := 0xcccc8080cccc8080
def w162 : Nat := 0xffccffc0ffccffc0
def w163 : Nat := 0xfffffcfcfffff0f0
def w164 : Nat := 0xe0e0e0e000000000
def w165 : Nat := 0xf0f0c0c000000000
def w166 : Nat := 0xf8f8f8f800000000
def w167 : Nat := 0x7070707ffffffff
def w168 : Nat := 0xbbbbbb00bbbbbb00
def w169 : Nat := 0xf0f02020f0f02020
def w170 : Nat := 0xb3b3b3b3ffffffff
def w171 : Nat := 0xaaaa2222aaaaaaaa
def w172 : Nat := 0xb0b0b0b0f0f0f0f0
def w173 : Nat := 0xffff2222ffffaaaa
def w174 : Nat := 0xfffff3f3ffffffff
def w175 : Nat := 0xaaaaa8a8aaaaa0a0
def w176 : Nat := 0xfcfc0000fcfc
def w177 : Nat := 0xccf0fc00ccf0fc
def w178 : Nat := 0xffff0c0cffff0c0c
def w179 : Nat := 0xff00fff0ff00fff0
def w180 : Nat := 0xfc00fc00fc00fc
def w181 : Nat := 0xffffcc00ffffcc00
def w182 : Nat := 0xff30ff30ff30ff30
def w183 : Nat := 0xcccccc00cccccc00
def w184 : Nat := 0xf0f0f000f0f0f000
def w185 : Nat := 0xcccc0000cccc
def w186 : Nat := 0xcccc0000cccc0000
def w187 : Nat := 0x3030000030300000
def w188 : Nat := 0xdcdcdcdcdcdcdcdc
def w189 : Nat := 0x7575000075750000
def w190 : Nat := 0x3333000033330000
def w191 : Nat := 0xff000000ff000000
def w192 : Nat := 0xcfcfcfcfcfcfcfcf
def w193 : Nat := 0xabababababababab
def w194 : Nat := 0x3333303033333030
def w195 : Nat := 0x8888808088888080
def w196 : Nat := 0xeeeeececeeeeecec
def w197 : Nat := 0xffff0303ffffffff
def w198 : Nat := 0xffb0ffb0ffb0ffb0
def w199 : Nat := 0xbbb0bbb0bbb0bbb0
def w200 : Nat := 0xfff0ff30fff0ff30
def w201 : Nat := 0xc0c0c0c0cccccccc
def w202 : Nat := 0xf2f2f2f2fafafafa
def w203 : Nat := 0xffe0ffe0ffa0ffa0
def w204 : Nat := 0xeeeee0e0aaaaa0a0
def w205 : Nat := 0xffffe0e0ffffa0a0
def w206 : Nat := 0x2a2a2a2a2a2a2a2a
def w207 : Nat := 0x3232323232323232
def w208 : Nat := 0xf050f050f050f050
def w209 : Nat := 0xf500f500f500f500
def w210 : Nat := 0xfcfc0cfcfcfc0cfc
def w211 : Nat := 0x3ff02aa03ff02aa
def w212 : Nat := 0xfff0aaa0fff0aaa
def w213 : Nat := 0xccff88aaccff88aa
def w214 : Nat := 0xf0ffa0aaf0ffa0aa
def w215 : Nat := 0xfcfcf0fcfcfcf0fc
def w216 : Nat := 0xc0cff0c0c0cff0c
def w217 : Nat := 0xffff0cccffff0ccc
def w218 : Nat := 0x3300f3003300f300
def w219 : Nat := 0xf330f330f330f330
def w220 : Nat := 0xfcfc00fcfcfc00fc
def w221 : Nat := 0xff000c00ff000c00
def w222 : Nat := 0xc000c000c000c000
def w223 : Nat := 0xf0f0fff0f0f0fff0
def w224 : Nat := 0xffcc0000ffcc
def w225 : Nat := 0xfff00000fff0
def w226 : Nat := 0x33cc33cc33cc33cc
def w227 : Nat := 0xfffff000fffff000
def w228 : Nat := 0xffff00f0ffff00f0
def w229 : Nat := 0xcf8acf8acf8acf8a
def w230 : Nat := 0xaaf0aaf0aaf0aaf0
def w231 : Nat := 0xaa0aaa0aaa0aaa0a
def w232 : Nat := 0xf0ff0000f0ff0000
def w233 : Nat := 0xf5f50000f5f50000
def w234 : Nat := 0xfff00000fff00000
def w235 : Nat := 0x5050000050500000
def w236 : Nat := 0xf0000000f0000000
def w237 : Nat := 0x3322332233223322
def w238 : Nat := 0xddccddccddccddcc
def w239 : Nat := 0xaaa0aaa0aaa0aaa
def w240 : Nat := 0xfa00fa00fa00fa00
def w241 : Nat := 0x33ff000033ff0000
def w242 : Nat := 0x8888aaaa8888aaaa
def w243 : Nat := 0xcc00ff00cc00ff00
def w244 : Nat := 0xf0f0f000f0f0f0
def w245 : Nat := 0xffcc0000ffcc0000
def w246 : Nat := 0xffccccccffcccccc
def w247 : Nat := 0xff000000ff0000
def w248 : Nat := 0xaaaa8888aaaa8888
def w249 : Nat := 0xffff8888ffff8888
def w250 : Nat := 0x33330000ffff
def w251 : Nat := 0xffff0303ffff0303
def w252 : Nat := 0xeeeeeaeaeeeeeaea
def w253 : Nat := 0xf0f08080f0f08080
def w254 : Nat := 0xf0f0f3f3ffffffff
def w255 : Nat := 0x33003f0033003f
def w256 : Nat := 0xbbbbb0b0bbbbb0b0
def w257 : Nat := 0xfafaf2f2fafaf2f2
def w258 : Nat := 0xffffa2a2ffffa2a2
def w259 : Nat := 0xffffb0b0ffffb0b0
def w260 : Nat := 0xfffff2f2fffff2f2
def w261 : Nat := 0x3333373733333737
def w262 : Nat := 0xffeeffe0ffeeffe0
def w263 : Nat := 0xeeeeecec00000000
def w264 : Nat := 0xfbfbfbf0fbfbfbf0
def w265 : Nat := 0xffffbbb0ffffbbb0
def w266 : Nat := 0xbbbbbb00ffffff00
def w267 : Nat := 0xf0f02020f0f0a0a0
def w268 : Nat := 0xffffff30fffffff0
def w269 : Nat := 0x33333737ffffffff

def Zci : Nat := 1736164148113840152
def ZiK : List Nat := [0,1,2]
def ZuZ : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZcC : Zz Zci ZiK ZuZ = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zva : List ZI := []
lemma ZrO : ∀ p ∈ Zva, Zd true ZiK Zci p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZyH : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZjR : ZK := (ZyH.map (ZR true Zva),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxw : ZJ true ZiK Zci ZjR := ZH (ZA ZrO (by decide +kernel)) (by decide +kernel)
def Zxx : List Nat := [8,16]
def Zxy : List Nat := [1,2,4,32,64,128]
def Zvb := Zf ZjR.cuts
def Zvc := Zf (ZjR.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZiL : ZL true ZiK Zci ZuZ ZjR 0 0 63 2 6 64 65 4095 Zxx Zxy Zvb Zvc := ZE ZcC Zxw (by decide +kernel)
set_option maxRecDepth 16384 in
def Zqn : List (List Nat) := [[0,1,2,11,10,8,5,3,9,4,7,6,12,13,14]]
set_option maxRecDepth 16384 in
def ZiM : List (List Nat) := [[w122,w112,w3],[w64,w21,w2],[w17,w25,w0],[w206,w3,w0],[w207,w2,w0],[0x4c4c4c4c4c4c4c4c,w2,w0],[0x5454545454545454,w3,w0],[w31,w3,w0],[w2,w84,w3],[w2,w66,w0],[w2,w3,w143],[w2,w3,w106],[w2,w3,0xf4f4f4f4f4f4f4f4],[w2,w32,w0],[w3,w15,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvd : Zq true Zci 2 ZiM := Zh (nl := 0) (nx := []) (Zb Zqn 0 []) ZiL (Zs true Zci 1) rfl rfl (by decide +kernel)
def Zve := Zf ZiM
set_option maxRecDepth 16384 in
lemma Zvf : 15 = ZiM.length := rfl
set_option maxRecDepth 16384 in
def ZiN : List (List Nat) := [[w122,w2,w3,w0],[w64,w2,w3,w0],[w38,w2,w3,w0],[w21,w2,w3,w0],[0x4444444444444444,w2,w3,w0],[w112,w2,w3,w0],[w17,w2,w3,w0],[w11,w2,w3,w0],[w2,w9,w3,w0],[w2,w3,w25,w0],[w2,w3,w0,w23],[w2,w3,w0,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvg : Zq true Zci 3 ZiN := Zh (nl := 15) (nx := Zve) (Zb Zqn 18 [0x73b62b2051b14310,764290]) ZiL Zvd Zvf rfl (by decide +kernel)
def Zvh := Zf ZiN
set_option maxRecDepth 16384 in
lemma Zvi : 12 = ZiN.length := rfl
set_option maxRecDepth 16384 in
def ZiO : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvj : Zq true Zci 4 ZiO := Zh (nl := 12) (nx := Zvh) (Zb Zqn 12 [0x7135604a9280b]) ZiL Zvg Zvi rfl (by decide +kernel)
def ZzD := Zf ZiO
set_option maxRecDepth 16384 in
lemma ZzE : 1 = ZiO.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zgb : ZX true ZiK Zci 5 := Zv ZcC Zvj (by decide +kernel)

def ZcD : Nat := 12462776235714718964
def Zgc : List Nat := [0,1,2,3]
def Zvk : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
lemma ZiP : Zz ZcD Zgc Zvk = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvl : Zd true Zgc ZcD (52428,5,[2,3,0],true) := Zo (w := 2) ZiP ZcC Zgb (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zqo : List ZI := [(52428,5,[2,3,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrP : ∀ p ∈ Zqo, Zd true Zgc ZcD p := by
  intro p hp
  simp only [Zqo, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zvl
set_option maxRecDepth 16384 in
def ZyI : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZjS : ZK := (ZyI.map (ZR true Zqo),[],[[]],[2,4,5,6,7,10,11,13,15],[0,1,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxz : ZJ true Zgc ZcD ZjS := ZH (ZA ZrP (by decide +kernel)) (by decide +kernel)
def ZxA : List Nat := [4,16,32,64,128,1024,2048,8192,32768]
def ZxB : List Nat := [1,2,8,256,512,4096,16384]
def Zvm := Zf ZjS.cuts
def Zvn := Zf (ZjS.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvo : ZL true Zgc ZcD Zvk ZjS 1 1 127 9 7 128 72624976668147841 9223372036854775807 ZxA ZxB Zvm Zvn := ZE ZiP Zxz (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyJ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZiQ : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvp : Zq true ZcD 5 ZiQ := Zh (nl := 0) (nx := []) (Zb ZyJ 2 [36832]) Zvo (Zs true ZcD 4) rfl rfl (by decide +kernel)
def ZzF := Zf ZiQ
set_option maxRecDepth 16384 in
lemma ZzG : 1 = ZiQ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvq : ZX true Zgc ZcD 6 := Zv ZiP Zvp (by decide +kernel)

def ZcE : Nat := 10002647400676625104
def Zgd : List Nat := [0,1,2,3]
def Zvr : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZiR : Zz ZcE Zgd Zvr = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvs : Zd true Zgd ZcE (13107,5,[0,3,2],false) := Zo (w := 0) ZiR ZcC Zgb (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zqp : List ZI := [(13107,5,[0,3,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrQ : ∀ p ∈ Zqp, Zd true Zgd ZcE p := by
  intro p hp
  simp only [Zqp, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zvs
set_option maxRecDepth 16384 in
def ZyK : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZjT : ZK := (ZyK.map (ZR true Zqp),[],[[]],[4,6,7,9,11,15],[0,1,2,3,5,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxC : ZJ true Zgd ZcE ZjT := ZH (ZA ZrQ (by decide +kernel)) (by decide +kernel)
def ZxD : List Nat := [16,64,128,512,2048,32768]
def ZxE : List Nat := [1,2,4,8,32,256,1024,4096,8192,16384]
def Zvt := Zf ZjT.cuts
def Zvu := Zf (ZjT.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvv : ZL true Zgd ZcE Zvr ZjT 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 ZxD ZxE Zvt Zvu := ZE ZiR ZxC (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyL : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZiS : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvw : Zq true ZcE 5 ZiS := Zh (nl := 0) (nx := []) (Zb ZyL 2 [45024]) Zvv (Zs true ZcE 4) rfl rfl (by decide +kernel)
def ZzH := Zf ZiS
set_option maxRecDepth 16384 in
lemma ZzI : 1 = ZiS.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvx : ZX true Zgd ZcE 6 := Zv ZiR Zvw (by decide +kernel)

def Zdq : Nat := 7378697629483820646
def ZiT : List Nat := [0,1]
def Zvy : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
lemma ZcF : Zz Zdq ZiT Zvy = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zvz : List ZI := []
lemma ZrR : ∀ p ∈ Zvz, Zd true ZiT Zdq p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZyM : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZjU : ZK := (ZyM.map (ZR true Zvz),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxF : ZJ true ZiT Zdq ZjU := ZH (ZA ZrR (by decide +kernel)) (by decide +kernel)
def ZxG : List Nat := [2,4]
def ZxH : List Nat := [1,8]
def ZvA := Zf ZjU.cuts
def ZvB := Zf (ZjU.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvC : ZL true ZiT Zdq Zvy ZjU 0 0 3 2 2 4 5 15 ZxG ZxH ZvA ZvB := ZE ZcF ZxF (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyN : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZiU : List (List Nat) := [[w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvD : Zq true Zdq 2 ZiU := Zh (nl := 0) (nx := []) (Zb ZyN 0 []) ZvC (Zs true Zdq 1) rfl rfl (by decide +kernel)
def ZzJ := Zf ZiU
set_option maxRecDepth 16384 in
lemma ZzK : 1 = ZiU.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zge : ZX true ZiT Zdq 3 := Zv ZcF ZvD (by decide +kernel)

def ZcG : Nat := 3182967604875373612
def Zgf : List Nat := [0,1,2]
def ZvE : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zcj : Zz ZcG Zgf ZvE = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvF : Zd true Zgf ZcG (170,3,[1,2],false) := Zo (w := 1) Zcj ZcF Zge (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zqq : List ZI := [(170,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrS : ∀ p ∈ Zqq, Zd true Zgf ZcG p := by
  intro p hp
  simp only [Zqq, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZvF
set_option maxRecDepth 16384 in
def ZyO : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZjV : ZK := (ZyO.map (ZR true Zqq),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxI : ZJ true Zgf ZcG ZjV := ZH (ZA ZrS (by decide +kernel)) (by decide +kernel)
def ZxJ : List Nat := [4,8,32]
def ZxK : List Nat := [1,2,16,64,128]
def ZvG := Zf ZjV.cuts
def ZvH := Zf (ZjV.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvI : ZL true Zgf ZcG ZvE ZjV 1 1 31 3 5 32 1057 32767 ZxJ ZxK ZvG ZvH := ZE Zcj ZxI (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyP : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZiV : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvJ : Zq true ZcG 3 ZiV := Zh (nl := 0) (nx := []) (Zb ZyP 2 [480]) ZvI (Zs true ZcG 2) rfl rfl (by decide +kernel)
def ZzL := Zf ZiV
set_option maxRecDepth 16384 in
lemma ZzM : 1 = ZiV.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zgg : ZX true Zgf ZcG 4 := Zv Zcj ZvJ (by decide +kernel)

def Zdr : Nat := 12442509728149187756
def ZiW : List Nat := [0,1,2]
def ZvK : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zbf : Zz Zdr ZiW ZvK = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZvL : List ZI := []
lemma ZrT : ∀ p ∈ ZvL, Zd true ZiW Zdr p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZyQ : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZjW : ZK := (ZyQ.map (ZR true ZvL),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxL : ZJ true ZiW Zdr ZjW := ZH (ZA ZrT (by decide +kernel)) (by decide +kernel)
def ZxM : List Nat := [4,8,32,128]
def ZxN : List Nat := [1,2,16,64]
def ZvM := Zf ZjW.cuts
def ZvN := Zf (ZjW.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvO : ZL true ZiW Zdr ZvK ZjW 0 0 15 4 4 16 4369 65535 ZxM ZxN ZvM ZvN := ZE Zbf ZxL (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyR : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZiX : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvP : Zq true Zdr 2 ZiX := Zh (nl := 0) (nx := []) (Zb ZyR 0 []) ZvO (Zs true Zdr 1) rfl rfl (by decide +kernel)
def ZzN := Zf ZiX
set_option maxRecDepth 16384 in
lemma ZzO : 1 = ZiX.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZbG : ZX true ZiW Zdr 3 := Zv Zbf ZvP (by decide +kernel)

def Zds : Nat := 3327647950551526958
def ZiY : List Nat := [0,1,2]
def ZvQ : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
lemma Zaz : Zz Zds ZiY ZvQ = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZvR : List ZI := []
lemma ZrU : ∀ p ∈ ZvR, Zd true ZiY Zds p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZyS : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZjX : ZK := (ZyS.map (ZR true ZvR),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxO : ZJ true ZiY Zds ZjX := ZH (ZA ZrU (by decide +kernel)) (by decide +kernel)
def ZxP : List Nat := [2,4,8,32]
def ZxQ : List Nat := [1,16,64,128]
def ZvS := Zf ZjX.cuts
def ZvT := Zf (ZjX.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvU : ZL true ZiY Zds ZvQ ZjX 0 0 15 4 4 16 4369 65535 ZxP ZxQ ZvS ZvT := ZE Zaz ZxO (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyT : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZiZ : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvV : Zq true Zds 2 ZiZ := Zh (nl := 0) (nx := []) (Zb ZyT 0 []) ZvU (Zs true Zds 1) rfl rfl (by decide +kernel)
def ZzP := Zf ZiZ
set_option maxRecDepth 16384 in
lemma ZzQ : 1 = ZiZ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZaP : ZX true ZiY Zds 3 := Zv Zaz ZvV (by decide +kernel)

def ZaA : Nat := 2004132414813641680
def Zbr : List Nat := [0,1,2,3]
def ZvW : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
lemma ZbH : Zz ZaA Zbr ZvW = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvX : Zd true Zbr ZaA (52428,4,[0,2,3],false) := Zo (w := 2) ZbH Zcj Zgg (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvY : Zd true Zbr ZaA (43690,4,[1,3,2],false) := Zo (w := 1) ZbH Zcj Zgg (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvZ : Zd true Zbr ZaA (65280,3,[2,1,0],true) := Zo (w := 8) ZbH Zbf ZbG (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwa : Zd true Zbr ZaA (61680,3,[3,0,1],true) := Zo (w := 4) ZbH Zbf ZbG (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwb : Zd true Zbr ZaA (34952,3,[2,3],false) := Zo (w := 3) ZbH ZcF Zge (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwc : Zd true Zbr ZaA (21845,3,[2,3,1],false) := Zo (w := 0) ZbH Zaz ZaP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwd : Zd true Zbr ZaA (13107,3,[3,2,0],false) := Zo (w := 0) ZbH Zaz ZaP (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zqr : List ZI := [(52428,4,[0,2,3],false),(43690,4,[1,3,2],false),(65280,3,[2,1,0],true),(61680,3,[3,0,1],true),(34952,3,[2,3],false),(21845,3,[2,3,1],false),(13107,3,[3,2,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrV : ∀ p ∈ Zqr, Zd true Zbr ZaA p := by
  intro p hp
  simp only [Zqr, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZvX
  · exact ZvY
  · exact ZvZ
  · exact Zwa
  · exact Zwb
  · exact Zwc
  · exact Zwd
set_option maxRecDepth 16384 in
def ZyU : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
set_option maxRecDepth 16384 in
def ZjY : ZK := (ZyU.map (ZR true Zqr),[],[[]],[4,6,7,8,9,11,12],[0,1,2,3,5,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxR : ZJ true Zbr ZaA ZjY := ZH (ZA ZrV (by decide +kernel)) (by decide +kernel)
def ZxS : List Nat := [16,64,128,256,512,2048,4096]
def ZxT : List Nat := [1,2,4,8,32,1024,8192,16384,32768]
def Zwe := Zf ZjY.cuts
def Zwf := Zf (ZjY.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZdM : ZL true Zbr ZaA ZvW ZjY 7 7 511 7 9 512 18049651735527937 9223372036854775807 ZxS ZxT Zwe Zwf := ZE ZbH ZxR (by decide +kernel)
set_option maxRecDepth 16384 in
def ZjZ : List (List Nat) := [[4,2,5,3,6,7,8,1,0,13,9,10,11,12,17,18],[14,16,15,25,20,24,22,27,26,19,21,23]]
set_option maxRecDepth 16384 in
def Zja : List (List Nat) := [[w39,w89,w2,w3],[w57,w113,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwg : Zq true ZaA 3 Zja := Zh (nl := 0) (nx := []) (Zb ZjZ 0 []) ZdM (Zs true ZaA 2) rfl rfl (by decide +kernel)
def Zwh := Zf Zja
set_option maxRecDepth 16384 in
lemma Zwi : 2 = Zja.length := rfl
set_option maxRecDepth 16384 in
def Zjb : List (List Nat) := [[w36,w57,w2,w3,w0],[w39,w122,w2,w3,w4],[w39,w11,w2,w3,w4],[w57,w2,w26,w3,w0],[w11,w2,w3,w4,w7],[w2,w26,w3,w0,w7],[w2,w3,w33,w0,w4],[w206,w3,w0,w4],[w113,w2,w3,w0,w4],[0x3f003f003f003f00,w2,w3,w0,w4],[0x44cc44cc44cc44cc,w2,w0,w4],[w144,w2,w3,w0,w4],[w89,w2,w3,w0,w4],[0xaa22aa22aa22aa22,w3,w0,w4],[w114,w3,w0,w4],[w2,0xc4c4c4c4c4c4c4c4,w0,w4],[w2,w123,w0,w4],[w2,w3,w49,w0,w4],[w2,w3,w208,w0,w4],[w2,w3,w0,w96,w4],[w2,w3,w0,w209,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwj : Zq true ZaA 4 Zjb := Zh (nl := 2) (nx := Zwh) (Zb ZjZ 27 [0x220600422006050,0xe0220112250]) ZdM Zwg Zwi rfl (by decide +kernel)
def Zwk := Zf Zjb
set_option maxRecDepth 16384 in
lemma Zwl : 21 = Zjb.length := rfl
set_option maxRecDepth 16384 in
def Zjc : List (List Nat) := [[w115,w2,w3,w0,w4],[w36,w2,w3,w0,w4],[w39,w2,w3,w0,w4],[w122,w2,w3,w0,w4],[w64,w2,w3,w0,w4],[w57,w2,w3,w0,w4],[w11,w2,w3,w0,w4],[w78,w2,w3,w0,w4],[w2,w9,w3,w0,w4],[w2,w26,w3,w0,w4],[w2,w3,w33,w0,w4],[w2,w3,w0,w4,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwm : Zq true ZaA 5 Zjc := Zh (nl := 21) (nx := Zwk) (Zb ZjZ 200 [0xe01e18b3310e00e2,0x41e0ab330e49b014,0x191400120015110e,0xb030e01e213116a1,0x6330e200cb110e3b,0xe4db11330e41e0,0x350b90e340032003,0xe0eb1122e00e210e,0x20e01e2a1b00e21,0x220e021e04b3323b,0x11400e40e05b42e0,0xb330e44e00e4006b,0x2020b2b440e04007,0x31b3110e31104040,0xc1412b01011fb12,0x11330e1301011]) ZdM Zwj Zwl rfl (by decide +kernel)
def Zwn := Zf Zjc
set_option maxRecDepth 16384 in
lemma Zwo : 12 = Zjc.length := rfl
set_option maxRecDepth 16384 in
def Zjd : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwp : Zq true ZaA 6 Zjd := Zh (nl := 12) (nx := Zwn) (Zb ZjZ 22 [0x87b7575b70b791e0,0x2ba4b3b8686b81b]) ZdM Zwm Zwo rfl (by decide +kernel)
def ZzR := Zf Zjd
set_option maxRecDepth 16384 in
lemma ZzS : 1 = Zjd.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwq : ZX true Zbr ZaA 7 := Zv ZbH Zwp (by decide +kernel)

def ZcH : Nat := 790393795055717112
def Zgh : List Nat := [0,1,2,3]
def Zwr : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zka : Zz ZcH Zgh Zwr = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zws : Zd true Zgh ZcH (13107,4,[0,2,3],false) := Zo (w := 0) Zka Zcj Zgg (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zqs : List ZI := [(13107,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrW : ∀ p ∈ Zqs, Zd true Zgh ZcH p := by
  intro p hp
  simp only [Zqs, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zws
set_option maxRecDepth 16384 in
def ZyV : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zkb : ZK := (ZyV.map (ZR true Zqs),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxU : ZJ true Zgh ZcH Zkb := ZH (ZA ZrW (by decide +kernel)) (by decide +kernel)
def ZxV : List Nat := [8,16,32,64,128,512,2048]
def ZxW : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def Zwt := Zf Zkb.cuts
def Zwu := Zf (Zkb.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwv : ZL true Zgh ZcH Zwr Zkb 1 1 511 7 9 512 18049651735527937 9223372036854775807 ZxV ZxW Zwt Zwu := ZE Zka ZxU (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyW : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zje : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zww : Zq true ZcH 4 Zje := Zh (nl := 0) (nx := []) (Zb ZyW 2 [1504]) Zwv (Zs true ZcH 3) rfl rfl (by decide +kernel)
def ZzT := Zf Zje
set_option maxRecDepth 16384 in
lemma ZzU : 1 = Zje.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyX : ZX true Zgh ZcH 5 := Zv Zka Zww (by decide +kernel)

def ZcI : Nat := 791519712142691068
def Zgi : List Nat := [0,1,2,3]
def Zwx : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zkc : Zz ZcI Zgi Zwx = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwy : Zd true Zgi ZcI (13107,4,[0,2,3],false) := Zo (w := 0) Zkc Zcj Zgg (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zqt : List ZI := [(13107,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrX : ∀ p ∈ Zqt, Zd true Zgi ZcI p := by
  intro p hp
  simp only [Zqt, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zwy
set_option maxRecDepth 16384 in
def ZyY : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zkd : ZK := (ZyY.map (ZR true Zqt),[],[[]],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxX : ZJ true Zgi ZcI Zkd := ZH (ZA ZrX (by decide +kernel)) (by decide +kernel)
def ZxY : List Nat := [4,8,16,32,64,128,512,2048]
def ZxZ : List Nat := [1,2,256,1024,4096,8192,16384,32768]
def Zwz := Zf Zkd.cuts
def ZwA := Zf (Zkd.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwB : ZL true Zgi ZcI Zwx Zkd 1 1 255 8 8 256 72340172838076673 18446744073709551615 ZxY ZxZ Zwz ZwA := ZE Zkc ZxX (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyZ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjf : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwC : Zq true ZcI 4 Zjf := Zh (nl := 0) (nx := []) (Zb ZyZ 2 [1504]) ZwB (Zs true ZcI 3) rfl rfl (by decide +kernel)
def ZzV := Zf Zjf
set_option maxRecDepth 16384 in
lemma ZzW : 1 = Zjf.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zza : ZX true Zgi ZcI 5 := Zv Zkc ZwC (by decide +kernel)

def ZbO : Nat := 4485090715960753726
def ZcW : List Nat := [0,1,2]
def Zri : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZhP : Zz ZbO ZcW Zri = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZrY : Zd true ZcW ZbO (85,3,[1,2],false) := Zo (w := 0) ZhP ZcF Zge (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zke : List ZI := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqu : ∀ p ∈ Zke, Zd true ZcW ZbO p := by
  intro p hp
  simp only [Zke, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZrY
set_option maxRecDepth 16384 in
def Zya : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZhQ : ZK := (Zya.map (ZR true Zke),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwD : ZJ true ZcW ZbO ZhQ := ZH (ZA Zqu (by decide +kernel)) (by decide +kernel)
def ZwE : List Nat := [2,4,8,16,32]
def ZwF : List Nat := [1,64,128]
def ZrZ := Zf ZhQ.cuts
def Zsa := Zf (ZhQ.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsb : ZL true ZcW ZbO Zri ZhQ 1 1 7 5 3 8 4681 32767 ZwE ZwF ZrZ Zsa := ZE ZhP ZwD (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyb : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgj : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsc : Zq true ZbO 3 Zgj := Zh (nl := 0) (nx := []) (Zb Zyb 2 [480]) Zsb (Zs true ZbO 2) rfl rfl (by decide +kernel)
def Zzb := Zf Zgj
set_option maxRecDepth 16384 in
lemma Zzc : 1 = Zgj.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyc : ZX true ZcW ZbO 4 := Zv ZhP Zsc (by decide +kernel)

def ZN : Nat := 274705876387885962
def Zaa : List Nat := [0,1,2,3,4]
def Zrj : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
lemma Zad : Zz ZN Zaa Zrj = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zsd : Zd true Zaa ZN (65535,6,[2,0,3,1],false) := Zo (w := 0) Zad ZiP Zvq (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zse : Zd true Zaa ZN (2863311530,6,[3,4,2,1],true) := Zo (w := 1) Zad ZiR Zvx (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsf : Zd true Zaa ZN (1431655765,7,[1,2,3,4],false) := Zo (w := 0) Zad ZbH Zwq (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsg : Zd true Zaa ZN (4042322160,5,[1,0,3,4],false) := Zo (w := 4) Zad Zka ZyX (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsh : Zd true Zaa ZN (3435973836,5,[2,0,4,3],false) := Zo (w := 2) Zad Zkc Zza (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsi : Zd true Zaa ZN (3233857728,4,[0,3,4],false) := Zo (w := 6) Zad ZhP Zyc (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsj : Zd true Zaa ZN (1426085120,3,[4,1,2],true) := Zo (w := 8) Zad Zbf ZbG (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsk : Zd true Zaa ZN (2863267840,3,[3,2,1],true) := Zo (w := 17) Zad Zbf ZbG (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsl : Zd true Zaa ZN (43690,5,[1,3,2],true) := Zo (w := 1) Zad ZcC Zgb (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsm : Zd true Zaa ZN (1145324612,4,[2,4,3],false) := Zo (w := 2) Zad Zcj Zgg (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqv : Zd true Zaa ZN (1077952576,3,[3,4],false) := Zo (w := 6) Zad ZcF Zge (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqw : Zd true Zaa ZN (3855,3,[0,3,1],false) := Zo (w := 0) Zad Zaz ZaP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqx : Zd true Zaa ZN (2852170240,3,[4,1,2],true) := Zo (w := 9) Zad Zbf ZbG (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqy : Zd true Zaa ZN (52428,3,[2,0,3],false) := Zo (w := 2) Zad Zbf ZbG (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqz : Zd true Zaa ZN (286331153,3,[3,4,2],false) := Zo (w := 0) Zad Zaz ZaP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqA : Zd true Zaa ZN (84215045,3,[4,3,1],false) := Zo (w := 0) Zad Zaz ZaP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqB : Zd true Zaa ZN (1431633920,3,[3,2,1],true) := Zo (w := 16) Zad Zbf ZbG (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkf : List ZI := [(65535,6,[2,0,3,1],false),(2863311530,6,[3,4,2,1],true),(1431655765,7,[1,2,3,4],false),(4042322160,5,[1,0,3,4],false),(3435973836,5,[2,0,4,3],false),(3233857728,4,[0,3,4],false),(1426085120,3,[4,1,2],true),(2863267840,3,[3,2,1],true),(43690,5,[1,3,2],true),(1145324612,4,[2,4,3],false),(1077952576,3,[3,4],false),(3855,3,[0,3,1],false),(2852170240,3,[4,1,2],true),(52428,3,[2,0,3],false),(286331153,3,[3,4,2],false),(84215045,3,[4,3,1],false),(1431633920,3,[3,2,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqC : ∀ p ∈ Zkf, Zd true Zaa ZN p := by
  intro p hp
  simp only [Zkf, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zsd
  · exact Zse
  · exact Zsf
  · exact Zsg
  · exact Zsh
  · exact Zsi
  · exact Zsj
  · exact Zsk
  · exact Zsl
  · exact Zsm
  · exact Zqv
  · exact Zqw
  · exact Zqx
  · exact Zqy
  · exact Zqz
  · exact ZqA
  · exact ZqB
set_option maxRecDepth 16384 in
def Zyd : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[]),(2,[]),(2,[(0,0,1)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(3,0,1)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(2,[(3,0,2)]),(2,[(0,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(3,[(1,1,2)]),(4,[(1,1,3)]),(1,[(0,0,2),(2,3,4)]),(2,[(0,0,1),(2,2,4)]),(5,[(1,0,1)]),(6,[]),(1,[(0,2,3)]),(7,[]),(5,[(2,0,1)]),(8,[(0,0,2)]),(1,[(1,2,3)]),(8,[(1,0,2)]),(1,[(1,2,3),(0,0,4)]),(8,[(1,0,2),(0,1,3)]),(8,[(1,0,2),(3,1,3)]),(8,[(2,0,2)]),(1,[(2,2,3)]),(8,[(3,0,2)]),(9,[]),(8,[(0,0,1)]),(8,[(1,0,1)]),(8,[(2,0,1),(1,2,3)]),(10,[]),(8,[(2,0,1),(2,2,3)]),(8,[(2,0,1)]),(1,[(2,0,3)]),(8,[(3,0,1)]),(8,[]),(1,[(0,0,2),(1,3,4)]),(8,[(0,1,2),(1,0,3)]),(8,[(0,1,2),(2,0,3)]),(1,[(0,0,2)]),(8,[(0,1,2)]),(8,[(1,1,2),(0,0,3)]),(8,[(1,1,2),(3,0,3)]),(8,[(1,1,2)]),(8,[(3,1,2)]),(8,[(2,1,2)]),(11,[]),(12,[]),(13,[]),(2,[(0,0,2),(2,2,3)]),(2,[(2,0,2),(2,2,3)]),(2,[(0,1,2),(2,3,4)]),(2,[(2,1,3),(3,2,3)]),(14,[]),(15,[]),(2,[(2,2,3)]),(2,[(3,2,3)]),(2,[(0,1,2),(2,0,4)]),(2,[(2,0,2),(2,1,4)]),(8,[(3,0,2),(2,0,2)]),(16,[]),(2,[(0,0,2),(1,2,3)]),(8,[(0,0,1),(1,0,1)]),(2,[(2,0,3),(2,2,4)]),(2,[(2,0,3)]),(2,[(2,1,3),(2,2,4)]),(2,[(2,1,3)]),(2,[(1,2,3)])]
set_option maxRecDepth 16384 in
def ZhR : ZK := (Zyd.map (ZR true Zkf),[],[[]],[1,3,7,8,9,12,13,14,15,16,17,18,19,22,23,24,25],[0,2,4,5,6,10,11,20,21,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwG : ZJ true Zaa ZN ZhR := ZH (ZA ZqC (by decide +kernel)) (by decide +kernel)
def ZwH : List Nat := [2,8,128,256,512,4096,8192,16384,32768,65536,131072,262144,524288,4194304,8388608,16777216,33554432]
def ZwI : List Nat := [1,4,16,32,64,1024,2048,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zsn := Zf ZhR.cuts
def Zso := Zf (ZhR.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zbz : ZL true Zaa ZN Zrj ZhR 74 74 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) ZwH ZwI Zsn Zso := ZE Zad ZwG (by decide +kernel)
set_option maxRecDepth 16384 in
def ZcX : List (List Nat) := [[36,52,19,21,41,53,59,33,2,51,38,18,54,66,46,29],[25,50,40,31,49,8,11,60,9,12,63,64,3,34,23,14],[74,75,1,76,77,78,80,79,81,15,82,83,61,16,84,85],[92,86,93,87,88,89,90,22,91,30,32,96,111,94,114,95],[100,107,110,97,103,98,102,101,55,105,99,104,108,112,113,115],[116,106,109,13,7,10,73,129,130,117,127,126,125,124,122,123],[119,118,120,128,121,142,137,146,144,145,134,132,133,135,45,136],[131,143,138,139,140,148,141,147,149,27,39,153,152,151,150,20],[67,62,71,72,0,58,157,44,154,158,159,156,37,155,35,57],[69,70,56,42,28,47,183,185,201,203,168,181,189,195,217,169],[194,190,205,214,215,216,182,207,208,218,219,160,161,186,196,184],[211,212,162,163,206,173,213,204,170,191,198,199,164,188,165,175],[177,179,176,180,166,167,209,192,210,193,197,202,174,178,171,172],[187,200,26,43,223,229,230,225,226,6,227,224,228,4,231,233],[234,220,222,5,221,232,17,68,65,48,259,264,257,238,256,243],[250,261,237,260,270,255,258,267,268,265,252,245,247,262,253,254],[248,24,236,235,240,239,242,241,244,249,251]]
set_option maxRecDepth 16384 in
def Zgk : List (List Nat) := [[w42,w2,w79,w12],[w42,w79,w4,w16],[w18,w0,w79,w16],[w33,w79,w30,w1],[w18,w124,w26,w16],[w18,w26,w145,w0],[w3,w210,w4,w16],[w49,w85,w30,w1],[w18,w211,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsp : Zq true ZN 3 Zgk := Zh (nl := 0) (nx := []) (Zb ZcX 0 []) Zbz (Zs true ZN 2) rfl rfl (by decide +kernel)
def Zsq := Zf Zgk
set_option maxRecDepth 16384 in
lemma Zsr : 9 = Zgk.length := rfl
set_option maxRecDepth 16384 in
def Zgl : List (List Nat) := [[w135,w3,w14,w4,w16],[w135,w47,w3,w0,w4],[w42,w36,w2,w14,w12],[w42,w36,w14,w4,w16],[w42,w21,w2,w26,w12],[w42,w21,w26,w4,w16],[w18,w36,w64,w0,w16],[w18,w36,w0,w14,w16],[w18,w21,w26,w0,w16],[w18,w2,w26,w49,w1],[w18,w9,w26,w0,w16],[w36,w33,w14,w30,w1],[w36,w0,w85,w30,w1],[w50,w125,w14,w4,w1],[w50,w14,w4,w30,w1],[w50,w14,w4,w1,w16],[w21,w26,w33,w30,w1],[w2,w49,w96,w4,w1],[w2,w49,w79,w4,w1],[w49,w14,w4,w30,w1],[w42,w47,w21,w3,w4],[w42,w47,w3,w14,w4],[w42,w2,w79,w4,w1],[w18,w47,w57,w3,w0],[w18,w47,w75,w3,w0],[w18,w50,w0,w4,w16],[w18,w2,w0,w79,w1],[w18,w26,w116,w0,w16],[w18,w26,w146,w0,w16],[w18,w3,w107,w0,w16],[w18,w3,w0,w85,w16],[w18,w0,w90,w4,w16],[w47,w3,w0,w4,w117],[w64,w3,w91,w4,w16],[w64,w49,w4,w30,w1],[w50,w49,w4,w30,w1],[w57,w3,w91,w4,w16],[w21,w3,w86,w4,w16],[w2,w33,w79,w4,w1],[w2,w0,w79,w1,w12],[w3,w14,w86,w4,w16],[w0,w79,w4,w30,w1],[w0,w79,w4,w1,w16],[w42,w126,w3,w0,w4],[w176,w47,w3,w0,w4],[w18,w212,w3,w0,w4],[w18,w124,w2,w26,w1],[w18,w124,w3,w4,w16],[w18,w126,w26,w3,w0],[w18,w126,w3,w0],[w18,w126,w3,w0,w4],[w18,w3,w213,w0,w4],[w18,w3,w145,w0,w4],[w18,w3,w0,w214,w4],[w18,w3,w215,w4,w16],[w177,w2,w3,w0,w12],[w177,w3,w0,w4,w16],[w47,w50,w0,w4,w1],[w47,w3,w91,w0,w4],[w47,w3,w0,w96,w1],[w47,w3,w0,w86,w4],[w47,w3,w0,w4,w178],[w47,w0,w90,w4,w1],[w216,w3,w0,w4,w16],[w50,w147,w2,w4,w1],[w50,w0,w4,w217,w16],[w21,w218,w2,w4,w1],[w124,w75,w2,w4,w1],[w2,w3,w210,w4,w1],[w2,w33,w219,w4,w1],[w2,w49,w85,w4,w1],[w26,w145,w0,w4,w1],[w3,w0,w220,w4,w16],[w3,w0,w221,w4,w16],[w148,w0,w79,w4,w1],[w47,0xfff0fa00fff0fa,w3,w0,w4],[w47,0xccc0c8c0ccc0c8c,w0,w4,w1],[w47,w0,0xfcccfcdcfcccfcdc,w4,w1],[0xffa0aa00ffa0aa,w3,w0,w86,w4],[w211,w3,w0,w4,w1],[0xcc00cc00cc00cc0,w147,w2,w4,w1],[0xcff08aa0cff08aa,w3,w0,w4,w1],[0x30ff20aa30ff20aa,w3,w0,w4,w1],[0x30ff30ba30ff30ba,w3,w0,w4,w1],[w2,w49,w219,w4,w1],[w0,w79,0xfebafebafebafeba,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zss : Zq true ZN 4 Zgl := Zh (nl := 9) (nx := Zsq) (Zb ZcX 51 [0xc8c8c6c5c6c5c9bc,0x775c6cdc9cdc9c5c,0x5c9cbc00fcac8c01,0xcc77ac6ac78c6c9c,0xc206ccdcbc0070e0,47]) Zbz Zsp Zsr rfl (by decide +kernel)
def Zst := Zf Zgl
set_option maxRecDepth 16384 in
lemma Zsu : 86 = Zgl.length := rfl
set_option maxRecDepth 16384 in
def Zgm : List (List Nat) := [[w18,w36,w2,w26,w0,w1],[w18,w2,w26,w3,w0,w12],[w135,w2,w3,w14,w4,w1],[w135,w3,w0,w4,w16],[w222,w3,w0,w4,w30,w1],[w42,w36,w2,w3,w0,w12],[w42,w36,w2,w14,w4,w1],[w42,w36,w3,w0,w4,w16],[w42,w21,w2,w26,w4,w1],[w42,w21,w2,w3,w4,w12],[w42,w21,w3,w4,w16],[w42,w2,w26,w3,w0,w12],[w42,w2,w3,w14,w4,w12],[w42,w26,w3,w0,w4,w16],[w42,w3,w14,w4,w16],[w18,w36,w64,w2,w0,w1],[w18,w36,w2,w0,w14,w1],[w18,w36,w3,w0,w16],[w18,w64,w3,w0,w4,w16],[w18,w57,w3,w0,w4,w16],[w18,w21,w2,w26,w0,w1],[w18,w21,w3,w0,w4,w16],[w18,w75,w3,w0,w4,w16],[w18,w2,w9,w26,w0,w1],[w18,w9,w3,w0,w4,w16],[w18,w26,w3,w0,w4,w16],[w18,w26,w3,w0,w16],[w18,w3,w33,w0,w4,w16],[w18,w3,w0,w14,w4,w16],[w36,w64,w2,w0,w1,w12],[w36,w64,w0,w4,w30,w1],[w36,w64,w0,w4,w1,w16],[w36,w2,w33,w14,w4,w1],[w36,w2,w49,w14,w4,w1],[w36,w2,w0,w85,w4,w1],[w36,w2,w0,w14,w1,w12],[w36,w3,w33,w0,w30,w1],[w36,w0,w14,w4,w30,w1],[w36,w0,w14,w4,w1,w16],[w39,w26,w3,w0,w30,w1],[w50,w2,w33,w14,w4,w1],[w50,w2,w14,w4,w1],[w21,w2,w26,w33,w4,w1],[w21,w2,w26,w0,w1,w12],[w21,w26,w0,w4,w30,w1],[w21,w26,w0,w4,w1,w16],[w21,w3,w33,w4,w30,w1],[w2,w9,w26,w0,w1,w12],[w2,w26,w49,w0,w4,w1],[w2,w26,w49,w4,w1],[w2,w3,w91,w0,w4,w12],[w2,w49,w14,w4,w1],[w9,w26,w0,w4,w30,w1],[w9,w26,w0,w4,w1,w16],[w26,w3,w33,w0,w30,w1],[w3,w33,w14,w4,w30,w1],[w3,w33,w14,w4,w1,w16],[w42,w47,w3,w0,w4],[w42,w149,w3,w0,w4,w16],[w42,w3,w0,w86,w4,w16],[w42,w3,w0,w4,w179,w16],[w176,w3,w0,w4,w16],[w18,w36,w2,w3,w49,w1],[w18,w36,w2,w3,w118,w1],[w18,w180,w2,w3,w0,w1],[w18,w47,w3,w0,w4],[w18,w50,w2,w0,w4,w1],[w18,w127,w2,w0,w4,w1],[w18,w2,w26,w116,w0,w1],[w18,w2,w26,w3,w0,w181],[w18,w2,w26,w146,w0,w1],[w18,w2,w123,w0,w4,w1],[w18,w2,w3,w107,w0,w1],[w18,w2,w3,w49,w4,w1],[w18,w2,w3,w0,w85,w1],[w18,w2,w3,w0,w182,w1],[w18,w2,w3,w118,w4,w1],[w18,w2,w0,w90,w4,w1],[w18,w116,w3,w0,w4,w16],[w18,w3,w146,w0,w4,w16],[w18,w3,w91,w0,w4,w16],[w18,w3,w0,w223,w4,w16],[w224,w3,w0,w4,w16],[w225,w3,w0,w4,w16],[w36,w2,w0,w96,w4,w1],[w180,w3,w0,w30,w1],[w47,w64,w3,w0,w4,w1],[w47,w57,w3,w0,w4,w1],[w47,w21,w3,w0,w4,w1],[w47,w75,w3,w0,w4,w1],[w47,w9,w3,w0,w4,w1],[w47,w26,w3,w0,w4,w1],[w47,w3,w33,w0,w4,w1],[w47,w3,w0,w14,w4,w1],[w64,w2,w3,w91,w4,w1],[w64,w2,w49,w4,w1],[w50,w2,w33,w4,w7,w1],[w50,w2,w49,w4,w1],[w50,w2,w0,w96,w4,w1],[w50,w2,w0,w4,w1,w12],[w50,w3,w0,w125,w4,w1],[w50,w3,w0,w4,w30,w1],[w50,w3,w0,w4,w1,w16],[w50,w33,w0,w4,w30,w1],[w50,w0,w125,w4,w1],[w50,w0,w4,w30,w1],[w50,w0,w4,w1,w16],[w57,w2,w3,w91,w4,w1],[w147,w2,w3,w4,w1],[w21,w2,w149,w4,w1],[w21,w2,w183,w0,w4,w1],[w21,w2,w3,w86,w4,w1],[w21,w26,w148,w0,w4,w1],[w113,w3,w148,w0,w4,w1],[w113,w3,w0,w4,w30,w1],[w75,w2,w116,w0,w4,w1],[w75,w2,w49,w4,w1],[w127,w2,w33,w4,w1],[w127,w0,w4,w30,w1],[w127,w0,w4,w1,w16],[w226,w2,w0,w4,w1],[w2,w116,w0,w14,w4,w1],[w2,w3,w107,w0,w1,w12],[w2,w3,w49,w4,w1,w136],[w2,w3,w184,w14,w4,w1],[w2,w3,w0,w85,w1,w12],[w2,w3,w0,w86,w4,w117],[w2,w3,w0,w86,w4,w12],[w2,w3,w118,w4,w1,w136],[w2,w3,w14,w86,w4,w1],[w2,w3,w14,w4,w1,w227],[w2,w0,w79,w4,w1],[w2,w0,w90,w4,w1,w12],[w137,w3,w0,w4,w30,w1],[w137,w3,w0,w4,w1,w16],[w123,w0,w4,w30,w1],[w123,w0,w4,w1,w16],[w3,w107,w0,w4,w30,w1],[w3,w107,w0,w4,w1,w16],[w3,w33,w125,w14,w4,w1],[w3,w49,w0,w4,w30,w1],[w3,w49,w4,w30,w1],[w3,w49,w4,w1,w16],[w3,w91,w0,w4,w16],[w3,w0,w96,w4,w30,w1],[w3,w0,w96,w4,w1,w16],[w3,w0,w85,w4,w30,w1],[w3,w0,w85,w4,w1,w16],[w3,w0,w85,w30,w1],[w3,w0,w86,w4,w16],[w3,w0,w4,w30,w117],[w3,w0,w4,w136,w16],[w3,w0,w4,w228,w16],[w3,w0,w4,w178,w16],[w3,w0,w4,w117,w16],[w3,w118,w4,w30,w1],[w3,w118,w4,w1,w16],[w33,w0,w90,w4,w30,w1],[w0,w125,w90,w4,w1],[w0,w90,w4,w30,w1],[w0,w90,w4,w1,w16],[w18,w124,w2,w3,w4,w1],[w18,w2,w3,w215,w4,w1],[w36,w2,w0,w79,w4,w1],[w177,w2,w3,w0,w4,w1],[w47,0xcc00cc44cc00cc44,w3,w0,w4,w1],[w47,w3,0xccffcceeccffccee,w0,w4,w1],[w47,w3,0xf000f050f000f050,w0,w4,w1],[w47,w3,w0,0xf0fff0faf0fff0fa,w4,w1],[w216,w2,w3,w0,w4,w1],[w50,w2,w0,w4,w1,w217],[0xcfc0cfc0cfc0cfc,w2,w3,w33,w4,w1],[0xf00cf000f00cf00,w2,w3,w0,w4,w1],[w147,w2,w3,w33,w4,w1],[w212,w3,w0,w4,w1],[w124,w2,w3,w4,w1],[0x3030ff303030ff30,w2,w3,w0,w4,w1],[w218,w2,w3,w0,w4,w1],[w226,w2,w26,w0,w4,w1],[w126,w26,w3,w0,w4,w1],[w126,w3,w0,w4,w1],[w2,w26,w0,w79,w4,w1],[w2,0xcc00fcf0cc00fcf0,w3,w0,w4,w1],[w2,0xcccc0ccccccc0ccc,w0,w4,w1],[w2,w3,0xcfcfcf00cfcfcf00,w0,w4,w1],[w2,w3,0xf0f0f030f0f0f030,w4,w1],[w2,w3,w0,0xf3f3f300f3f3f300,w4,w1],[w2,w3,w0,w220,w4,w1],[w2,w3,w0,0xfcfcfc00fcfcfc00,w4,w1],[w2,w3,w0,w221,w4,w1],[w2,w3,w0,0xff003f00ff003f00,w4,w1],[w3,w213,w0,w4,w1],[w3,w107,0xefaaefaaefaaefaa,w0,w4,w1],[w3,w229,w0,w4,w1],[w3,w145,w0,w4,w1],[w3,w49,0xfabafabafabafaba,w4,w1],[w3,w0,w214,w4,w1],[w3,w0,w96,0xfbaafbaafbaafbaa,w4,w1],[w3,w0,w85,0xfeaafeaafeaafeaa,w4,w1],[w3,w0,w4,w117,0xffffafaaffffafaa]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsv : Zq true ZN 5 Zgm := Zh (nl := 86) (nx := Zst) (Zb ZcX 794 [0xe392e15ca2f6750d,0xfbaf2d6c33115c01,0x3d1f8c9c00f8cc1,0xac8b0accc00f69c1,0x8b0cc8b2e010f2e1,0xe1f3108c5b0ac20f,0xb9c0e030f5c04bcc,0xb1bdc50fbc40f2e5,0x2fbcdc1e57575f51,0x70f3b3bbc060f3b,0xf501fc50f80ff1f5,0xf12f770fc02f390,0x4f7522f303d013da,0x55d0f7c0fb0f94f9,0x177fc3d42f732f77,0x35c52f3f0fe0f00e,0x111f2d501fdc0c2f,0xd0d2f5d4d21f0bc1,0x1f7d4d0b0b8c31f6,0x8ddc9c51f16d4d4,0x1fbd221f0ad09d11,0xe2f51fbdcd41fac3,0x25660e0cdbd2fccc,0x116b0d20e05d250e,0xcd4c0d2f00e107d,0xcad2cd4d9dbd4c3d,0x33f2f6c77a4fd3f5,0xa4f3315b5b20f40f,0x62f2e31b394f94f9,0x1e703f6c0e71e50d,0xf0f1002d80f2a0f2,0xb0fcaf772fc0f505,0xfe3f0d50590f0505,0xe0f085f505501fe3,0xb0f0c0faa92f82f6,0x1e50e01cb6b3aa,0x95f4e20dd24e9b22,0x1f033f4b23f13f20,0xf0720f02b4f80f76,0x753f43f090f3f0a0,0xfa2f62f5b40f06c,0x3f11011f11dd0106,0x1671f11dd0e073f6,0x59d28d102d02ddd1,0xd11fbfb18d00ad83,0xf1adc4fc4f0071f9,0x2df0fc4fc4f1e183,0xe50d4f70f30053f,0xf293f6110daf61e0,0xe4f00b3fa3f0610,0x25063f0e050e2550,0xeaf4e2ecec0e050e,0x100e5001e5005500,0x4f030f51990379f5,0x21f05d051f041f0f,0xe085f50f31f00f00,0xcd001e500a5fa5f2,0x11f7d2d8d90f05f3,0x5f0e02e271f7dcd2,0xe52e1551115f1,0xb70f10e6b0e160f1,0xf25f3311cd2d03f6,0x4f3311cd6decec13,0xfcd6d0e0b79f01f0,0x3991e110f30f0ee3,0x331e0f2f9914f993,0x4b002e50e12e50e1,0xe93e023f33c3f3e,0xf0e24c4c1e061f33,0x100cd2d001e50035,0xf11e089f89f1efd1,0x2f615f0043f85fe0,0xf05d082f035f72f9,0x734f24fcb06c1fd1,0x3083fb2fa4f70a4f,0x1e45f2273f0050e0,0x611615f1e152f1e1,0xf30593f663663b3f,0x2f722f77e1f2e732,0x3660e2b3200a3f4,0x3050c2f0330e511,0x2f7b02e7b3050c3f,0x20e2f1e0331c1c01,0x551102f111e00e12,0xf1f9001e900111e2,0x61f334e93e02d]) Zbz Zss Zsu rfl (by decide +kernel)
def Zsw := Zf Zgm
set_option maxRecDepth 16384 in
lemma Zsx : 200 = Zgm.length := rfl
set_option maxRecDepth 16384 in
def Zgn : List (List Nat) := [[w18,w2,w3,w0,w4,w12],[w36,w2,w26,w0,w4,w1],[w39,w2,w3,w33,w4,w1],[0xcc000000cc,w2,w3,w0,w4,w1],[0xf0000000f0,w2,w3,w0,w4,w1],[0xc0c00000c0c0,w2,w3,w0,w4,w1],[0xcc000000cc00,w2,w3,w0,w4,w1],[w135,w2,w3,w0,w4,w1],[0xc000c000c000c0,w2,w3,w0,w4,w1],[w2,w222,w3,w0,w4,w1],[w185,w39,w2,w3,w0,w4,w1],[w185,w2,w3,w33,w0,w4,w1],[w42,w36,w2,w3,w0,w4,w1],[w42,w21,w2,w3,w4,w1],[w42,w2,w26,w3,w0,w4,w1],[w42,w2,w3,w0,w4,w12],[w42,w2,w3,w14,w4,w1],[w42,w3,w0,w4,w16],[w18,w36,w2,w3,w0,w4,w1],[w18,w36,w2,w3,w0,w1],[w18,w39,w2,w3,w0,w4,w1],[w18,w64,w2,w3,w0,w4,w1],[w18,w57,w2,w3,w0,w4,w1],[w18,w21,w2,w3,w0,w4,w1],[w18,w75,w2,w3,w0,w4,w1],[w18,w2,w9,w3,w0,w4,w1],[w18,w2,w26,w3,w0,w4,w1],[w18,w2,w26,w3,w0,w1],[w18,w2,w3,w33,w0,w4,w1],[w18,w2,w3,w0,w14,w4,w1],[w18,w2,w3,w0,w4,w119,w1],[w18,w2,w3,w0,w4,w7,w1],[w18,w3,w0,w4,w16],[w36,w64,w2,w0,w4,w1],[w36,w75,w2,w0,w4,w1],[w36,w2,w3,w33,w0,w4,w1],[w36,w2,w3,w0,w1,w12],[w36,w2,w0,w14,w4,w1],[w36,w3,w0,w4,w30,w1],[w36,w3,w0,w4,w1,w16],[w39,w57,w2,w3,w4,w1],[w39,w2,w26,w3,w0,w4,w1],[w39,w3,w0,w4,w30,w1],[w39,w3,w0,w4,w1,w16],[w64,w2,w3,w0,w4,w1,w12],[w64,w3,w0,w4,w30,w1],[w64,w3,w0,w4,w1,w16],[w57,w2,w3,w0,w4,w1,w12],[w57,w3,w0,w4,w30,w1],[w57,w3,w0,w4,w1,w16],[w21,w2,w26,w0,w4,w1],[w21,w2,w3,w33,w4,w1],[w21,w2,w3,w0,w4,w1,w12],[w21,w3,w0,w4,w30,w1],[w21,w3,w0,w4,w1,w16],[w75,w2,w3,w0,w4,w1,w12],[w75,w3,w0,w4,w30,w1],[w75,w3,w0,w4,w1,w16],[w2,w9,w26,w0,w4,w1],[w2,w9,w3,w0,w4,w1,w12],[w2,w26,w3,w33,w0,w4,w1],[w2,w26,w3,w0,w4,w1,w12],[w2,w26,w3,w0,w1,w12],[w2,w26,w0,w4,w119,w1],[w2,w3,w33,w0,w4,w1,w12],[w2,w3,w33,w14,w4,w1],[w2,w3,w33,w4,w7,w1],[w2,w3,w0,w14,w4,w1,w12],[w9,w3,w0,w4,w30,w1],[w9,w3,w0,w4,w1,w16],[w26,w3,w0,w4,w30,w1],[w26,w3,w0,w4,w1,w16],[w3,w33,w0,w4,w30,w1],[w3,w33,w0,w4,w1,w16],[w3,w0,w14,w4,w30,w1],[w3,w0,w14,w4,w1,w16],[w3,w0,w4,w30,w119,w1],[w3,w0,w4,w30,w7,w1],[w3,w0,w4,w119,w1,w16],[w3,w0,w4,w7,w1,w16],[w42,w2,w149,w3,w0,w4,w1],[w42,w2,w3,w0,w86,w4,w1],[w42,w2,w3,w0,w4,w179,w1],[w176,w2,w3,w0,w4,w1],[w18,w2,w116,w3,w0,w4,w1],[w18,w2,w3,w146,w0,w4,w1],[w18,w2,w3,w91,w0,w4,w1],[w18,w2,w3,w0,w223,w4,w1],[w224,w2,w3,w0,w4,w1],[w225,w2,w3,w0,w4,w1],[w36,w2,w3,w49,w0,w4,w1],[w36,w2,w3,w49,w4,w1],[w36,w2,w3,w0,w4,w1,w136],[w36,w2,w3,w118,w4,w1],[w39,w2,w137,w3,w0,w4,w1],[w180,w2,w3,w0,w4,w1],[w47,w3,w0,w4,w1],[0xff00cc00ff00cc,w2,w3,w0,w4,w1],[0xff00f000ff00f0,w2,w3,w0,w4,w1],[w50,w2,w3,w33,w0,w4,w1],[w50,w2,w3,w0,w4,w1],[w50,w2,w33,w0,w4,w1],[w50,w2,w0,w4,w1],[0xf0f0f000f0f0f00,w2,w3,w0,w4,w1,w12],[w113,w2,w26,w3,w0,w4,w1],[w113,w2,w3,w0,w4,w1],[w127,w2,w0,w4,w1],[0x3333330033333300,w2,w3,w0,w4,w1,w12],[w2,w26,w3,w0,w4,w1,w181],[w2,w137,w3,w0,w4,w1],[w2,w123,w0,w4,w1],[w2,w116,w3,w0,w4,w1],[w2,w149,w3,w0,w4,w1],[w2,w183,w3,w0,w4,w1],[w2,w183,w3,w0,w4,w1,w12],[w2,w3,w107,w0,w4,w1],[w2,w3,w49,w0,w4,w1],[w2,w3,w49,w4,w1],[w2,w3,w91,w0,w4,w1],[w2,w3,w40,w0,w4,w1],[w2,w3,w184,w0,w4,w1],[w2,w3,w184,w0,w4,w1,w12],[w2,w3,w0,w96,w4,w1],[w2,w3,w0,w85,w4,w1],[w2,w3,w0,w86,w4,w1],[w2,w3,w0,0xff003300ff003300,w4,w1],[w2,w3,w0,0xff00cc00ff00cc00,w4,w1],[w2,w3,w0,0xff00f000ff00f000,w4,w1],[w2,w3,w0,w4,0xff00ffccff00ffcc,w1],[w2,w3,w0,w4,w179,w1],[w2,w3,w0,w4,0xff0cff0cff0cff0c,w1],[w2,w3,w0,w4,w182,w1],[w2,w3,w0,w4,w1,w136],[w2,w3,w0,w4,w1,w228],[w2,w3,w0,w4,w1,w178],[w2,w3,w0,w4,w1,w117],[w2,w3,w0,w4,w1,w52],[w2,w3,w0,w4,w1,0xffff3300ffff3300],[w2,w3,w0,w4,w1,w181],[w2,w3,w0,w4,w1,w227],[w2,w3,w0,w4,w117],[w2,w3,w118,w4,w1],[w2,w33,w0,w90,w4,w1],[w2,w0,w90,w4,w1],[w26,w3,w148,w0,w4,w1],[w3,w33,w0,w125,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsy : Zq true ZN 6 Zgn := Zh (nl := 200) (nx := Zsw) (Zb ZcX 2428 [0xc2240e23e422f0e3,0x42f32f0e20e00e26,0xe05c21e0250e20e5,0xe05e601e10e5114,0xe20e2b330e2faf12,0x60e2b33220e16002,0x3300e30bf22114e,0xb1b1000e60332e70,0x10332e3b0e2b0e31,0xe390e11bf610e01,0x4e61318c119c0e2b,0xe00e50e10e20c0c,0xb0e10ac1e070e622,0x31b2001e100e1fbf,0xf2600310131b3832,0x8bccbcdc1060232b,0x6e0c5f1b5f02e10e,0xd0fc003d1008b8b,0xc83108d03633bf31,0x301e3d5f0e3884df,0x3cc4d0d6d3340e2b,0xe5f8c04b0011303,0x88bc2e09d5b005b0,0x9c30e803f0035b6d,0xd003e499f13f3f2f,0x11e40dc08d3d009,0xf34f051b53f8e401,0xfa1b1b25c575fac3,0xa43fb2f75c220075,0x5059badbdaadd1e,0x5df5f06004b034bf,0xb2b306f0091199ad,0xcbcb8b035bf07d82,0x40f83c2fd3fd0f30,0x6f00f3f777b7b20f,0x44f00f83d0fd0f31,0x66780fa0f1010066,0xf0fd0f72b3600e7b,0xb1b0e7d0f76c5c83,0xd0f776ca2f00d2f1,0x63faa5c7750f7d0f,0x9cbcb33f20f80f77,0x93f24fc0f2b3100e,0xf00308c26f005b83,0xa0573fa3fbdb0f6b,0x4f3b3fe2f5105a5,0x6fd4f325f9c314f3,0x5db0fa0f0e1d6e43,0xfdd5550ff0f40f,0x83f7e47d55c0f1e4,0xf4e046f02e6fb664,0x2ad90f0e0f001fe4,0xe54e066f00e256f0,0x261f6070f0510e01,0xf71f23ea0e1b2e27,0x60f002acca202290,0x10f0076f07bf12f0,0x1fbc0061f0e021f0,0x9f4c22ab2bd71f01,0xf0ea4e296f86f22a,0x270f0e2ec2201f10,0x155b9f055750ea1e,0x21f5eac9f31e5a6f,0xdda0e5dca5055e0f,0xe50024e0b6f02e2,0x6fecec231f00e500,0xe231f0e6b4e2bb2c,0xe1d6f0056b3e24c0,0x50e15e6bd9f30e50,0x8bf22083000e50e1,0xbe6f222e0b90f04b,0xe9fe9f01f2e0b5e4,0xf300f6f552e04b4b,0xe4be0f2e05e4bf9,0xb30007f4b5d0e4b0,0xcbb4e0b093b3b2b2,0x1e90af34c4cbbbb4,0x4e09981f81f22e0b,0x9bf906e91af3011,0xe017f97d0e90052e,0xf027f220076fabf2,0x51f2e06052f062,0xe00c12e020fe1ffc,0xf101e1072f0e1220,0x22037f223110e051,0x10d047fe1f08bbbf,0xec2eed57f222e0b0,0x62f1e0b1e8bcbfed,0xf1e8b0b72fededec,0x7f552e08b8b91f91,0x2f1e0dbfed06e8b6,0xfed40f13d11e0105,0xf3f754f54f30077,0x1e7bababecab4e0b,0x7b7ba1fa1f22e0b,0xebff3f05e7b774e,0xf3f00f7b00e7b52e,0xe0f1f002f660087f,0xf066000e60e00e61,0x92f0226644f80f92,0x12e082f07033f06,0xc21b0754f72351f6,0xe1b2254f0e754f76,0x56c74d700e1f92f1,0x56f0fbf2e050e2,0x38a7f97f033f2322,0xf1e0d1f0c1f0b7f9,0xe00cf61f0e041f30,0xf0050e25228cc7f0,0x6f01cf00e7f1e0d7,0xf0f7f6d71f05b22b,0xc1e0b0222cf38208,0x2f1e0b5e3c0b22a,0x3c2af2af44f44f0b,0x1e05e3c01011e03c,0x44fa0f0e3c0e0f1f,0x28f4c4cac220018f,0x2ec62f02f1e72efd,0x1e7abab31f82fec2,0x3cf5e70e1b100155,0xe7055052ff1f4cf7,0x38f750f7f0f778d0,0xf48f4af3afecac00,0x82f72fc1fec68f58,0x224c1e3b2e02270f,0x78f5af1013b3b0e0,0x1e3b01e1d1f088f1,0x5cf33f13e3b9c11,0xf33fc0f3b3b1e155,0xf4c4c10f4e0b0098,0x7af6af4c1e5b4cc1,0xaf5e5b4cf4f24c4c,0x5b21f4e05b5b8af8,0xaf9d5b1e0d1f005b,0xf1b1b5b5b0e1b559,0xa8f6cfb0f3e5b23,0xc6e23e0b2e20e0b0,0x8f1e0bb8f0b0b2e2,0x2e9b4e21e02e24cc,0xe2c4e55e00e50e0,0xd8f004e2c05f1b1b,0x4e51e00e50e8f1e0,0x1104e9bb4f300e9b,0x13f00e3215b5b03f,0x39e0133f2f911310,0x3e023f30030e1b22,0xcf7cf14f3306a5b3,0xf04f63302ca2faa8,0x4f22f330cb6baad2,0xc2c9e025f13309bd,0x5e005f0e2b0e3aa2,0x2b0e3119b9b9e022,0x2032f221e0b4f0e,0xe042f4e660f60050,0x60f250e2512f8f22,0x22f8f09f43f221e6,0x9f0e20c04e6a0e58,0x220e60e00e535f20,0x3320e02ae0220b2f,0xe00e5f4f295f95f,0xacf29cf273f20022,0x2e64f2e4ccf2bcf2,0x77f07fa8f18f7c7c,0x298f1e7c87f2238f,0xf3e7c53f1e7c17f2,0xe0552eabe07c7c83,0x4e1552e6bbe0330,0x5e6130f006619f10,0xe013311e00c0c600,0xe041f1e078f048f1,0xcb30f1e060106060,0xe1fb58f1efb29f1e,0x1f02e611d7f2e102,0xdcf149f60039f104,0x8f2efb68f2efb116,0x3fa7f2e10101efb8,0xe3093b3b2b2b319,0x15e066cbcb59f020,0xe1028f1e10e00e,0xf2e0c8f06fe01001,0x3f21b5e0e7f1e0e8,0x2b30e207b772232b,0xc6f2e0763f80e67,0x20e13314e01e6d6f,0xfe0d8f2e0b8f7e02,0xaa62ea2e2f2a5f05,0xa1b1becf160e01e6,0x4e4b3316f6626f3e,0x260e4b001e64b4b0,0xe73360b5f5e0fcf2,0x71000e67761e7062,0xe32247f60e7000e,0xa01df000e2077672,0x38ae067f057f1e07,0x70ecbc2f37f0e13,0xfb10e00e1086f5e,0x1032f046f0012f1e,0xc1e10222e10e00e,0xc96f2e0cd01df3e,0xf612f010e0ca6f2e,0x60166f02242f6039,0xe6b2c3f22e102211,0x11600e136f1cbcb2,0x6f12e6b000e1f5f,0x8b0e02e8b122f11,0x2e16f0df22116e1b,0x1cb1e3b012e3b300,0xe11e91e1f7f0600e,0xe3038cb3b2311220,0xe6f1e07f01df000,0x4f1e0fb49f6e0f6f,0x7011df0083385e0e,0xe09af007af6af2e0,0x3386e011f0e011f5,0x90e74f2e9a3f08f8,0xfe5f9999f974f74f,0xe109b9b1b1b606c5,0xb0e9d5f990e069f2,0xe1b55f7b0e55f2e7,0x2e72e7b771b1b106,0x3b3e77e01e7070e0,0x3e1be01103b0e02e,0x1b1e302214e1b4e5,0x220e1022624e51e,0x338ce04e51e9b1e3,0xe0220e051e073e2,0x3e00c200e21e00e2,0xc9f0e2b32338d3f2,0x2c2203310e7664ea,0xe6bd9f0e2b30e20e,0xe20e9b224e133134,0x4b302fe0f9f30030,0xf1e2b300233701df,0x33903fe00e93e01a,0xce04e8b0300110e9,0xb7b3e2b30e133131,0x300777b7b31bee07,0x70ea667703773e2b,0xe31b1b773703313,0x11c7f1013b3b3e2b,0xe011993b3b35e133,0x7fe0111df2e00af7,0x2e0a9f7e093369f0,0x234f235f05fe0b9f,0xe103af1e0aaf0ecb,0xe0111e01e100fb02,0x105fe05af2e04af7,0x9f00601e6124f97f,0xab055027f61e7005,0xf119faaf1011e7ab,0x2e10e02ecbb7f029,0x11bbbb055]) Zbz Zsv Zsx rfl (by decide +kernel)
def Zsz := Zf Zgn
set_option maxRecDepth 16384 in
lemma ZsA : 146 = Zgn.length := rfl
set_option maxRecDepth 16384 in
def Zgo : List (List Nat) := [[w185,w2,w3,w0,w4,w1],[w42,w2,w3,w0,w4,w1],[w18,w2,w3,w0,w4,w1],[w36,w2,w3,w0,w4,w1],[w39,w2,w3,w0,w4,w1],[w64,w2,w3,w0,w4,w1],[w57,w2,w3,w0,w4,w1],[w21,w2,w3,w0,w4,w1],[w75,w2,w3,w0,w4,w1],[w2,w9,w3,w0,w4,w1],[w2,w26,w3,w0,w4,w1],[w2,w3,w33,w0,w4,w1],[w2,w3,w0,w14,w4,w1],[w2,w3,w0,w4,w119,w1],[w2,w3,w0,w4,w7,w1],[w2,w3,w0,w4,w1,w54],[w2,w3,w0,w4,w1,w10],[w2,w3,w0,w4,w1,w12],[w3,w0,w4,w30,w1],[w3,w0,w4,w1,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsB : Zq true ZN 7 Zgo := Zh (nl := 146) (nx := Zsz) (Zb ZcX 754 [0xc3e8f1b1e0cc38e4,0xe008f1b9c309f1bb,0x61e01e81e65f0e49,0xd04d80e0881b1b60,0x4f1e0cc15e45e803,0xe5f05fdc10e827fd,0xf0e49e0f7f25fac1,0xbd001e8dd42e84,0x801011e806d09d8d,0x6e40e8ad0e80e00e,0xe4f030f4fbc30e1d,0xf07f03017fdc3c5f,0xf82e1dae45c1e8c8,0xf40f90ff0f1e861,0xf7d5d01fc0f50f8,0xf20fe0fb0f1e8a,0xb6c65edb0e85c4e8,0x8f0096f0a8f0fc2a,0xfaa0e0e7f66f38f1,0x1f7edbaa9c297f98,0xf000edb31f2edb2,0x611f1e06c6060f01,0x2aa6d0a02271f060,0xfc25eeb27d5d70f,0xe0bb8c1b5ff5f1e,0xb6b6bac2c6f16b6b,0xeebe1f2eeb51f7ee,0x113d0102241f1e00,0x220f22e130f1e08c,0xf0e037f0e0c7fee0,0xf2e052f7e080e0d6,0x62f4bae060fbe072,0xe03e81f42e04b40f,0x81e086fb8f1e0bba,0xfe042f2e032f7e08,0x900f92f91e030f05,0x76f6e03e91f42e0,0x80e0d8f0e016f0e,0x2f8e082f2e0f1f7e,0x2f118d5e012f6e02,0xe03ea1f42e0180f0,0x7e080e057f0e0aba,0x11fce053f2e0d1f,0xfe01ba0fc1f1b9e,0xd7e063f2e0a2f0,0x7e0cc0e080e0fc0e,0xab1f0f13f1de003f,0xeabd2fdeab4e6f1e,0xd6db6c60eabe2f2,0x6f770e068f29f1e0,0xe003f077bc667fb,0x607006c6b2f0022f,0xf779d07041f0f2f0,0x5ebb7c0f50f43f23,0xf2ebbc2f9ebb4f6f,0x6fa6f000d10ebbc3,0x1e078f48f19fa7f3,0x71f0f2f12f0083f,0xb3b0e0eb8c114d01,0x3f003b3bdc1b7f13,0x1b0f73f2e1008c19,0xe0d3f2e0a3f00fe0,0xbd5e083f6e010fe,0xe080e046f0e0f8f0,0x5b90fb3f0e5bb4f0,0xf8e014fae034f7e0,0x1f21b0db0afe0b2,0x24f9e077f0e00e2c,0xf4e047fbe004fae0,0x9b0eb9e093f3e088,0x87f0e00e9be0f2,0xe0887e09e41e09e4,0x39f2e069f01e804f,0xafe09e41e09e4088,0x2e0d5f11e83e0880,0xe41eb1f9e408849f,0xf62fb3f13f1eb1f9,0xc1f70f2243f23f02,0x6f9c20259f28f1e8,0x8ad1e892f2273f00,0x8058fac20256f26f,0xfa3fa2f5c4e85c1e,0x1f21f34fd2ff1f52,0x32f51f24fc2f5e4d,0xd3f63f7e41c1c6e4,0xf31f14fe2f82f72f,0x2fe1f04fc3f5e453,0xf3e461f6e4dd1e84,924887]) Zbz Zsy ZsA rfl (by decide +kernel)
def ZsC := Zf Zgo
set_option maxRecDepth 16384 in
lemma ZsD : 20 = Zgo.length := rfl
set_option maxRecDepth 16384 in
def Zgp : List (List Nat) := [[w2,w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsE : Zq true ZN 8 Zgp := Zh (nl := 20) (nx := ZsC) (Zb ZcX 32 [0xe1c7d2e1c5d7e1c,0xfc9c8d3ddccc6d0d,0xd8bcac9d4d85cad8,0x88cdd886cb]) Zbz ZsB ZsD rfl (by decide +kernel)
def Zzd := Zf Zgp
set_option maxRecDepth 16384 in
lemma Zze : 1 = Zgp.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrk : ZX true Zaa ZN 9 := Zv Zad ZsE (by decide +kernel)

def stop_T : Nat := 1953396550114939664
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,0,16),(5,6,38)]
set_option maxHeartbeats 0 in
lemma stop_B : Zz stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma stop_s_0 : Zd true stop_R stop_T (18446744069414584320,9,[3,0,1,2,4],false) := Zo (w := 32) stop_B Zad Zrk (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List ZI := [(18446744069414584320,9,[3,0,1,2,4],false)]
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
def stop_t : ZK := (stop_C.map (ZR true stop_Z),[],[[]],[4,8,9,12,16,17,20,24,25,28,36,38,39,40,41,43,44,46,47,48,49,51,52,56,57,59,60],[0,1,2,3,5,6,7,10,11,13,14,15,18,19,21,22,23,26,27,29,30,31,32,33,34,35,37,42,45,50,53,54,55,58,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_tp : ZJ true stop_R stop_T stop_t := ZH (ZA stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,256,512,4096,65536,131072,1048576,16777216,33554432,268435456,68719476736,274877906944,549755813888,1099511627776,2199023255552,8796093022208,17592186044416,70368744177664,140737488355328,281474976710656,562949953421312,2251799813685248,4503599627370496,72057594037927936,144115188075855872,576460752303423488,1152921504606846976]
def stop_QM : List Nat := [1,2,4,8,32,64,128,1024,2048,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,137438953472,4398046511104,35184372088832,1125899906842624,9007199254740992,18014398509481984,36028797018963968,288230376151711744,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := Zf stop_t.cuts
def stop_K16 := Zf (stop_t.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_cfg : ZL true stop_R stop_T stop_E stop_t 1 1 137438953471 27 37 137438953472 (ofL [137438953473,2251799813701632,268435456,4398046511136,72057594038452224,8589934592,140737488356352,16777216,274877906946,4503599627403264,536870912,8796093022272,144115188076904448,17179869184,281474976712704,33554432,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) stop_PM stop_QM stop_C16 stop_K16 := ZE stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w2,w3,w0,w4,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_9 : Zq true stop_T 9 stop_d_9 := Zh (nl := 0) (nx := []) (Zb stop_P 2 [200672]) stop_cfg (Zs true stop_T 8) rfl rfl (by decide +kernel)
def stop_x_9 := Zf stop_d_9
set_option maxRecDepth 16384 in
lemma stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_L : ZX true stop_R stop_T 10 := Zv stop_B stop_l_9 (by decide +kernel)

def Zck : Nat := 792082670686178046
def ZdN : List Nat := [0,1,2,3]
def Zrl : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zkg : Zz Zck ZdN Zrl = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrm : List ZI := []
lemma ZqD : ∀ p ∈ Zrm, Zd true ZdN Zck p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zye : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZhS : ZK := (Zye.map (ZR true Zrm),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwJ : ZJ true ZdN Zck ZhS := ZH (ZA ZqD (by decide +kernel)) (by decide +kernel)
def ZwK : List Nat := [2,4,8,16,32,64,128,512,2048]
def ZwL : List Nat := [1,256,1024,4096,8192,16384,32768]
def ZsF := Zf ZhS.cuts
def ZsG := Zf (ZhS.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsH : ZL true ZdN Zck Zrl ZhS 0 0 127 9 7 128 72624976668147841 9223372036854775807 ZwK ZwL ZsF ZsG := ZE Zkg ZwJ (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyf : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgq : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsI : Zq true Zck 3 Zgq := Zh (nl := 0) (nx := []) (Zb Zyf 0 []) ZsH (Zs true Zck 2) rfl rfl (by decide +kernel)
def Zzf := Zf Zgq
set_option maxRecDepth 16384 in
lemma Zzg : 1 = Zgq.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyg : ZX true ZdN Zck 4 := Zv Zkg ZsI (by decide +kernel)

def Zcl : Nat := 646839366466537722
def ZdO : List Nat := [0,1,2,3]
def Zrn : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zkh : Zz Zcl ZdO Zrn = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zro : List ZI := []
lemma ZqE : ∀ p ∈ Zro, Zd true ZdO Zcl p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zyh : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZhT : ZK := (Zyh.map (ZR true Zro),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwM : ZJ true ZdO Zcl ZhT := ZH (ZA ZqE (by decide +kernel)) (by decide +kernel)
def ZwN : List Nat := [2,8,16,32,64,128,2048]
def ZwO : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def ZsJ := Zf ZhT.cuts
def ZsK := Zf (ZhT.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsL : ZL true ZdO Zcl Zrn ZhT 0 0 511 7 9 512 18049651735527937 9223372036854775807 ZwN ZwO ZsJ ZsK := ZE Zkh ZwM (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyi : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgr : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsM : Zq true Zcl 3 Zgr := Zh (nl := 0) (nx := []) (Zb Zyi 0 []) ZsL (Zs true Zcl 2) rfl rfl (by decide +kernel)
def Zzh := Zf Zgr
set_option maxRecDepth 16384 in
lemma Zzi : 1 = Zgr.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyj : ZX true ZdO Zcl 4 := Zv Zkh ZsM (by decide +kernel)

def Zcm : Nat := 9870352142957185274
def ZdP : List Nat := [0,1,2,3]
def Zrp : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZdQ : Zz Zcm ZdP Zrp = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrq : List ZI := []
lemma ZqF : ∀ p ∈ Zrq, Zd true ZdP Zcm p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zyk : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZhU : ZK := (Zyk.map (ZR true Zrq),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwP : ZJ true ZdP Zcm ZhU := ZH (ZA ZqF (by decide +kernel)) (by decide +kernel)
def ZwQ : List Nat := [2,8,16,32,64,128,2048,32768]
def ZwR : List Nat := [1,4,256,512,1024,4096,8192,16384]
def ZsN := Zf ZhU.cuts
def ZsO := Zf (ZhU.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsP : ZL true ZdP Zcm Zrp ZhU 0 0 255 8 8 256 72340172838076673 18446744073709551615 ZwQ ZwR ZsN ZsO := ZE ZdQ ZwP (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyl : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgs : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsQ : Zq true Zcm 3 Zgs := Zh (nl := 0) (nx := []) (Zb Zyl 0 []) ZsP (Zs true Zcm 2) rfl rfl (by decide +kernel)
def Zzj := Zf Zgs
set_option maxRecDepth 16384 in
lemma Zzk : 1 = Zgs.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zki : ZX true ZdP Zcm 4 := Zv ZdQ ZsQ (by decide +kernel)

def ZaL : Nat := 38562046048534522
def ZbP : List Nat := [0,1,2,3,4]
def Zrr : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
lemma ZcY : Zz ZaL ZbP Zrr = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZsR : Zd true ZbP ZaL (3435973836,4,[0,2,3,4],false) := Zo (w := 2) ZcY Zkg Zyg (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsS : Zd true ZbP ZaL (252645135,4,[0,1,3,4],false) := Zo (w := 0) ZcY Zkh Zyj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsT : Zd true ZbP ZaL (16711935,4,[0,1,2,4],false) := Zo (w := 0) ZcY ZdQ Zki (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkj : List ZI := [(3435973836,4,[0,2,3,4],false),(252645135,4,[0,1,3,4],false),(16711935,4,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqG : ∀ p ∈ Zkj, Zd true ZbP ZaL p := by
  intro p hp
  simp only [Zkj, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ZsR
  · exact ZsS
  · exact ZsT
set_option maxRecDepth 16384 in
def Zym : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def ZhV : ZK := (Zym.map (ZR true Zkj),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,19,23],[0,2,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwS : ZJ true ZbP ZaL ZhV := ZH (ZA ZqG (by decide +kernel)) (by decide +kernel)
def ZwT : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,8388608]
def ZwU : List Nat := [1,4,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZsU := Zf ZhV.cuts
def ZsV := Zf (ZhV.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zgt : ZL true ZbP ZaL Zrr ZhV 3 3 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) ZwT ZwU ZsU ZsV := ZE ZcY ZwS (by decide +kernel)
set_option maxRecDepth 16384 in
def Zkk : List (List Nat) := [[2,3,0,1,5,4,6]]
set_option maxRecDepth 16384 in
def Zgu : List (List Nat) := [[w17,w23,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsW : Zq true ZaL 3 Zgu := Zh (nl := 0) (nx := []) (Zb Zkk 0 []) Zgt (Zs true ZaL 2) rfl rfl (by decide +kernel)
def ZsX := Zf Zgu
set_option maxRecDepth 16384 in
lemma ZsY : 1 = Zgu.length := rfl
set_option maxRecDepth 16384 in
def Zgv : List (List Nat) := [[w17,w2,w0,w4,w1],[w2,w186,w0,w4,w1],[w2,w3,w23,w4,w1],[w2,w3,w4,w1,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsZ : Zq true ZaL 4 Zgv := Zh (nl := 1) (nx := ZsX) (Zb Zkk 2 [17]) Zgt ZsW ZsY rfl (by decide +kernel)
def Zta := Zf Zgv
set_option maxRecDepth 16384 in
lemma Ztb : 4 = Zgv.length := rfl
set_option maxRecDepth 16384 in
def Zgw : List (List Nat) := [[w2,w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztc : Zq true ZaL 5 Zgw := Zh (nl := 4) (nx := Zta) (Zb Zkk 12 [0x3600251e03421]) Zgt ZsZ Ztb rfl (by decide +kernel)
def Zzl := Zf Zgw
set_option maxRecDepth 16384 in
lemma Zzm : 1 = Zgw.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyn : ZX true ZbP ZaL 6 := Zv ZcY Ztc (by decide +kernel)

def ZbQ : Nat := 1799215504984381688
def ZcZ : List Nat := [0,1,2,3]
def Zrs : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
lemma ZdR : Zz ZbQ ZcZ Zrs = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztd : Zd true ZcZ ZbQ (65280,5,[0,1,2],false) := Zo (w := 8) ZdR ZcC Zgb (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkl : List ZI := [(65280,5,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqH : ∀ p ∈ Zkl, Zd true ZcZ ZbQ p := by
  intro p hp
  simp only [Zkl, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Ztd
set_option maxRecDepth 16384 in
def Zyo : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZhW : ZK := (Zyo.map (ZR true Zkl),[],[[]],[3,4,5,6,7,11,12],[0,1,2,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwV : ZJ true ZcZ ZbQ ZhW := ZH (ZA ZqH (by decide +kernel)) (by decide +kernel)
def ZwW : List Nat := [8,16,32,64,128,2048,4096]
def ZwX : List Nat := [1,2,4,256,512,1024,8192,16384,32768]
def Zte := Zf ZhW.cuts
def Ztf := Zf (ZhW.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztg : ZL true ZcZ ZbQ Zrs ZhW 1 1 511 7 9 512 18049651735527937 9223372036854775807 ZwW ZwX Zte Ztf := ZE ZdR ZwV (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyp : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgx : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zth : Zq true ZbQ 5 Zgx := Zh (nl := 0) (nx := []) (Zb Zyp 2 [36832]) Ztg (Zs true ZbQ 4) rfl rfl (by decide +kernel)
def Zzn := Zf Zgx
set_option maxRecDepth 16384 in
lemma Zzo : 1 = Zgx.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrt : ZX true ZcZ ZbQ 6 := Zv ZdR Zth (by decide +kernel)

def Zcn : Nat := 12460524401540771052
def ZdS : List Nat := [0,1,2,3]
def Zru : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
lemma Zkm : Zz Zcn ZdS Zru = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrv : List ZI := []
lemma ZqI : ∀ p ∈ Zrv, Zd true ZdS Zcn p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zyq : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZhX : ZK := (Zyq.map (ZR true Zrv),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwY : ZJ true ZdS Zcn ZhX := ZH (ZA ZqI (by decide +kernel)) (by decide +kernel)
def ZwZ : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def Zxa : List Nat := [1,2,16,256,512,4096,16384]
def Zti := Zf ZhX.cuts
def Ztj := Zf (ZhX.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztk : ZL true ZdS Zcn Zru ZhX 0 0 127 9 7 128 72624976668147841 9223372036854775807 ZwZ Zxa Zti Ztj := ZE Zkm ZwY (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyr : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgy : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztl : Zq true Zcn 3 Zgy := Zh (nl := 0) (nx := []) (Zb Zyr 0 []) Ztk (Zs true Zcn 2) rfl rfl (by decide +kernel)
def Zzp := Zf Zgy
set_option maxRecDepth 16384 in
lemma Zzq : 1 = Zgy.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zys : ZX true ZdS Zcn 4 := Zv Zkm Ztl (by decide +kernel)

def Zah : Nat := 10002770683417918192
def ZaF : List Nat := [0,1,2,3,4]
def Zrw : List (Nat × Nat × Nat) := [(0,8,9),(1,21,23),(2,0,4),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
lemma ZaY : Zz Zah ZaF Zrw = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztm : Zd true ZaF Zah (4294901760,6,[0,1,2,3],false) := Zo (w := 16) ZaY ZiR Zvx (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztn : Zd true ZaF Zah (858993459,6,[0,3,2,4],false) := Zo (w := 0) ZaY ZdR Zrt (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zto : Zd true ZaF Zah (3435973836,4,[0,2,3,4],false) := Zo (w := 2) ZaY Zkm Zys (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztp : Zd true ZaF Zah (572662306,3,[3,2,4],false) := Zo (w := 1) ZaY Zaz ZaP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztq : Zd true ZaF Zah (4042260480,3,[3,0,1],true) := Zo (w := 20) ZaY Zaz ZaP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztr : Zd true ZaF Zah (855651072,3,[0,2,4],false) := Zo (w := 8) ZaY Zaz ZaP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zts : Zd true ZaF Zah (2863267840,3,[1,3,2],false) := Zo (w := 17) ZaY Zbf ZbG (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztt : Zd true ZaF Zah (858980352,5,[0,3,2],false) := Zo (w := 16) ZaY ZcC Zgb (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkn : List ZI := [(4294901760,6,[0,1,2,3],false),(858993459,6,[0,3,2,4],false),(3435973836,4,[0,2,3,4],false),(572662306,3,[3,2,4],false),(4042260480,3,[3,0,1],true),(855651072,3,[0,2,4],false),(2863267840,3,[1,3,2],false),(858980352,5,[0,3,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqJ : ∀ p ∈ Zkn, Zd true ZaF Zah p := by
  intro p hp
  simp only [Zkn, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Ztm
  · exact Ztn
  · exact Zto
  · exact Ztp
  · exact Ztq
  · exact Ztr
  · exact Zts
  · exact Ztt
set_option maxRecDepth 16384 in
def Zyt : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(3,1,2)]),(0,[]),(1,[]),(2,[]),(0,[(3,1,2),(2,0,4)]),(0,[(2,0,1),(2,2,4)]),(0,[(2,0,1),(0,2,4)]),(3,[]),(0,[(0,0,3),(2,0,1)]),(0,[(3,0,3),(2,0,1)]),(0,[(2,0,1),(3,0,3)]),(1,[(0,2,3)]),(4,[]),(0,[(2,0,2)]),(1,[(0,0,2)]),(1,[(0,0,2),(2,1,4)]),(1,[(0,0,2),(1,1,4)]),(5,[]),(0,[(0,0,2),(1,3,4)]),(0,[(0,0,2),(2,3,4)]),(0,[(0,0,2)]),(1,[(2,0,2),(2,3,4)]),(1,[(2,0,2)]),(0,[(3,0,2),(1,1,4)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(1,[(0,0,1)]),(0,[(1,0,3),(3,1,4)]),(0,[(1,0,3)]),(6,[]),(0,[(2,0,3)]),(0,[(0,0,1),(0,2,4)]),(1,[(2,2,3)]),(0,[(2,2,3),(3,1,2)]),(1,[(0,1,2)]),(1,[(0,1,2),(2,0,4)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(1,[(2,1,2),(2,3,4)]),(1,[(2,1,2)]),(7,[])]
set_option maxRecDepth 16384 in
def ZhY : ZK := (Zyt.map (ZR true Zkn),[],[[]],[4,5,6,7,9,11,12,13,14,15,20,22,23,25,27,31],[0,1,2,3,8,10,16,17,18,19,21,24,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxb : ZJ true ZaF Zah ZhY := ZH (ZA ZqJ (by decide +kernel)) (by decide +kernel)
def Zxc : List Nat := [16,32,64,128,512,2048,4096,8192,16384,32768,1048576,4194304,8388608,33554432,134217728,2147483648]
def Zxd : List Nat := [1,2,4,8,256,1024,65536,131072,262144,524288,2097152,16777216,67108864,268435456,536870912,1073741824]
def Ztu := Zf ZhY.cuts
def Ztv := Zf (ZhY.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZbY : ZL true ZaF Zah Zrw ZhY 43 43 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) Zxc Zxd Ztu Ztv := ZE ZaY Zxb (by decide +kernel)
set_option maxRecDepth 16384 in
def ZdT : List (List Nat) := [[14,9,19,5,13,42,4,1,31,2,16,3,27,43,44,17],[45,6,28,30,46,38,22,32,36,47,48,10,39,26,50,49],[51,52,54,53,55,7,8,56,57,24,15,41,61,81,64,63],[66,60,79,62,65,74,72,70,69,77,78,71,80,76,75,73],[59,58,67,68,18,82,84,85,86,83,29,21,25,35,11,101],[94,100,98,89,90,88,91,102,92,95,96,99,93,87,20,97],[0,34,33,12,37,40,23,110,105,121,113,114,103,122,112,123],[124,108,125,104,120,109,115,116,117,111,118,106,107,119]]
set_option maxRecDepth 16384 in
def Zgz : List (List Nat) := [[w38,w230,w0,w1],[w92,w0,w28,w1],[0x7520752075207520,w0,w4,w1],[w92,w0,w4,w150],[0x7530000075300000,w2,w0,w4],[0x7577000075770000,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztw : Zq true Zah 3 Zgz := Zh (nl := 0) (nx := []) (Zb ZdT 0 []) ZbY (Zs true Zah 2) rfl rfl (by decide +kernel)
def Ztx := Zf Zgz
set_option maxRecDepth 16384 in
lemma Zty : 6 = Zgz.length := rfl
set_option maxRecDepth 16384 in
def ZgA : List (List Nat) := [[w120,w87,w0,w4,w1],[w120,w78,w0,w4,w1],[w120,w2,w44,w0,w4],[w39,w38,w78,w0,w1],[w57,w38,w87,w0,w1],[0x2020000020200000,w2,w44,w0,w4],[w38,w87,w44,w0,w4],[w38,w87,w0,w7,w1],[w38,w78,w33,w0,w1],[w38,w78,w44,w0,w4],[w87,w114,w3,w0,w1],[w92,w11,w0,w4,w1],[w2,w3,0xf0a00000f0a00000,w0,w4],[w115,w92,w0,w4,w1],[w57,w2,w3,w0,w150],[w120,w89,w2,w0,w1],[w120,w2,w0,w28,w1],[w38,w89,w2,w0,w1],[w38,w231,w0,w4,w1],[w38,w114,w0,w4,w1],[w38,w2,w0,w232,w4],[w38,w2,w0,w233,w4],[w38,w2,w0,w4,w234],[w38,w2,w0,w28,w1],[w187,w235,w2,w0,w4],[w187,w2,w236,w0,w4],[w21,w144,w2,w4,w1],[w21,w89,w2,w0,w1],[w21,w2,w0,w4,w150],[w21,w2,w0,w28,w1],[w237,w2,w44,w0,w4],[w112,w92,w0,w4,w1],[w144,w2,w3,w44,w4],[w89,w2,w3,w44,w0],[w92,w2,w44,w0,w4],[w92,w0,w4,w30,w1],[w78,w143,w0,w4,w1],[w78,w188,w0,w4,w1],[w2,w230,w3,w0,w1],[w2,w3,0xf0aaf0aaf0aaf0aa,w0,w1],[w2,w3,w44,w0,w28],[w2,w143,w44,w0,w4],[w2,w188,w44,w0,w4],[w2,w238,w44,w0,w4],[0x2220222022202220,w114,w0,w4,w1],[w21,0x5510551055105510,w0,w4,w1],[w21,w189,w2,w0,w4],[w21,0xaa20aa20aa20aa20,w0,w4,w1],[w21,w2,w0,w4,0xff300000ff300000],[w89,w2,0xdfccdfccdfccdfcc,w0,w1],[0x5f00ff005f00ff00,w2,w3,w44,w0],[0x7530753075307530,w2,w0,w4,w1],[w189,w92,w2,w0,w4],[w189,w2,w0,w4],[0x8a888a888a888a88,w2,w0,w4,w1],[0x8a8aaaaa8a8aaaaa,w2,w44,w0,w4],[w2,w3,w44,w0,0xffa0ff00ffa0ff00],[w2,w229,w0,w4,w1],[w2,0xd0d00000d0d00000,w44,w0,w4],[w2,0xdcdcccccdcdccccc,w44,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztz : Zq true Zah 4 ZgA := Zh (nl := 6) (nx := Ztx) (Zb ZdT 23 [0xb3b90f3b2bac2b5b,0x2b9b5b43b9b21f44,0xbc4fb72f4eb62f]) ZbY Ztw Zty rfl (by decide +kernel)
def ZtA := Zf ZgA
set_option maxRecDepth 16384 in
lemma ZtB : 60 = ZgA.length := rfl
set_option maxRecDepth 16384 in
def ZgB : List (List Nat) := [[w120,w2,w0,w4,w1],[0xa000a000a000a000,w2,w3,w0,w4,w1],[w115,w38,w2,w0,w4,w1],[w115,w21,w2,w0,w4,w1],[w115,w2,w3,w33,w0,w1],[w115,w2,w3,w44,w0,w4],[w39,w38,w2,w0,w4,w1],[w39,w21,w2,w0,w4,w1],[w39,w78,w2,w3,w0,w1],[w39,w2,w3,w44,w0,w4],[w122,w38,w2,w0,w4,w1],[w57,w38,w2,w0,w4,w1],[w57,w87,w2,w3,w0,w1],[w57,w2,w3,w0,w30,w1],[w38,w87,w0,w4,w1],[w38,w11,w2,w0,w4,w1],[w38,w78,w2,w0,w4,w1],[w38,w78,w0,w4,w1],[w38,w2,w33,w0,w4,w1],[w38,w2,w44,w0,w4],[w38,w2,w0,w4,w7,w1],[w21,w112,w2,w0,w4,w1],[w21,w87,w2,w0,w4,w1],[w21,w11,w2,w0,w4,w1],[w21,w78,w2,w0,w4,w1],[w21,w2,w33,w0,w4,w1],[w21,w2,w44,w0,w4],[w21,w2,w0,w4,w30,w1],[w112,w78,w3,w0,w4,w1],[w112,w2,w3,w44,w0,w4],[w87,w11,w3,w0,w4,w1],[w87,w2,w3,w44,w0,w4],[w87,w2,w3,w0,w7,w1],[w11,w78,w3,w0,w4,w1],[w11,w2,w3,w44,w0,w4],[w78,w2,w3,w33,w0,w1],[w78,w2,w3,w44,w0,w4],[w2,w3,w33,w44,w0,w4],[w2,w3,w44,w0,w4,w30],[0xf0000000f00000,w2,w3,w44,w0,w4],[0xfa00fa00fa00fa,w2,w3,w0,w1],[w239,w2,w3,w0,w4,w1],[w120,w11,w2,w0,w4,w1],[w187,w2,w44,w0,w4],[w21,w92,w2,w0,w4,w1],[w21,w2,0xbabababababababa,w0,w4,w1],[w21,w2,w107,w0,w4,w1],[w21,w2,w0,w4,w182,w1],[w207,w2,w0,w4,w1],[w237,w2,w0,w4,w1],[w127,w2,w0,w4,w1],[w235,w2,w3,w44,w0,w4],[w144,w2,w3,w0,w4,w1],[0x5550555055505550,w3,w0,w4,w1],[w89,w11,w2,w3,w0,w1],[w89,w2,w3,w0,w4,w1],[w89,w2,w3,w0,w1],[w92,w2,w0,w4,w1],[0xa0a00000a0a00000,w2,w3,w44,w0,w4],[w11,w2,w3,w0,w28,w1],[0xa0aaa0aaa0aaa0aa,w2,w3,w0,w4,w1],[0xa0f0a0f0a0f0a0f0,w2,w3,w0,w4,w1],[w231,w2,w3,w0,w4,w1],[w114,w2,w3,w0,w4,w1],[w114,w3,w0,w4,w1],[w2,0xaf00af00af00af00,w3,w0,w4,w1],[w2,w3,w236,w44,w0,w4],[w2,w3,w208,w0,w4,w1],[w2,w3,0xf0a0f0a0f0a0f0a0,w0,w4,w1],[w2,w3,w0,w232,w4],[w2,w3,w0,w209,w4,w1],[w2,w3,w0,w233,w4],[w2,w3,w0,w240,w4,w1],[w2,w3,w0,w240,w1],[w2,w3,w0,0xfafa0000fafa0000,w4],[w2,w3,w0,w4,w150],[w2,w3,w0,w4,w234],[w2,w3,w0,w28,w1],[w2,0xcececececececece,w0,w4,w1],[w2,0xcfcccfcccfcccfcc,w0,w4,w1],[w2,w143,w0,w4,w1],[w2,w188,w0,w4,w1],[w2,w238,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtC : Zq true Zah 5 ZgB := Zh (nl := 60) (nx := ZtA) (Zb ZdT 341 [0xb2b3bbc0e3ac36b3,0xb1d1a0fcc0c4bbc5,0x13dbcbc69b2d21f9,0xdca0feb4beb4d731,0x3c0c131f31f12b11,0x616d5d11382f4ceb,0xb5c110c0c117d3b6,0x41ffb445c0e0c6c9,0xd3c13774c6cb0f5b,0xa2b351fadaa79d18,0xed5bdd03bcdbd7ca,0xf000f61f3fd001e4,0xd4c4d0f22b4c0f10,0xfe0f5b43b28c3c2,0x9c40f46c30f05c12,0x17c192f2e00e1ab0,0xf02e571ffb60f50f,0xf6b81f03080f0070,0x61e01e60b1fa1f91,0xf40f22f0ff0f136,0xd70fbb4c1f3e023f,0x60f4b22e00e130fd,0xfcd4b6d4b4bd1f13,0xb663301f20f01f01,0xdad7cf1f6be1f6b6,0xf8fb46bed6b6bccf,0xb314b50f90f12f02,0xc28d22311d84b314,0x1c80f7e08c222f28,0xf3e04da2f0b9c231,0xe17e0113e03db2,0xdc28800f1e20e12e,0xe25d90f3e09d289c,0x232fe0f32f0e2bd0,0x3e0342f1e00ea6b2,0xcb0facac3117d1e1,0xf11f11f31110f66a,0x8d0f8830e111fc0]) ZbY Ztz ZtB rfl (by decide +kernel)
def ZtD := Zf ZgB
set_option maxRecDepth 16384 in
lemma ZtE : 83 = ZgB.length := rfl
set_option maxRecDepth 16384 in
def ZgC : List (List Nat) := [[w115,w2,w3,w0,w4,w1],[w39,w2,w3,w0,w4,w1],[w122,w2,w3,w0,w4,w1],[w57,w2,w3,w0,w4,w1],[w38,w2,w0,w4,w1],[w21,w2,w0,w4,w1],[w112,w2,w3,w0,w4,w1],[w87,w2,w3,w0,w4,w1],[w11,w2,w3,w0,w4,w1],[w78,w2,w3,w0,w4,w1],[w2,w3,w33,w0,w4,w1],[w2,w3,w44,w0,w4],[w2,w3,w0,w23,w4,w1],[w2,w3,w0,w4,w30,w1],[w2,w3,w0,w4,w7,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtF : Zq true Zah 6 ZgC := Zh (nl := 83) (nx := ZtD) (Zb ZdT 442 [0xe2c2f001e27b7b2,0xcb9b221225b20ecb,0x2f1120ecbfb2ebcb,0x4c20e1c0e2db2e2d,0x6c20221c1c3c225c,0xe01eece2f30aa01c,0xc03f002efcf2f220,0x13f117e01008ce,0xe0db0e01e0d23f3,0xc7c0d33f0052f52f,0x2b30e61e024e09cc,0x60f3e7131343f131,0x7dc15b16d50f18c1,0x5e78d77c4c4d1d1e,0xe661f22f3a1f2b3,0xd005d3e981f391f3,0x80f1e99d9bcd70f3,0x53f2e15e9dd003c0,0x1e2c63f221a160e1,0xd2c2c3d1100f02e1,0x160e173f2e12cb,0x140fdc14e81b183f,0xd9c30f889d18821e,0xe12b3c0f1ea008a,0x71f42f293f2c1f3b,0xf100160fa1ebb02f,0xbbedbbbb5da40f20,0x11e1f003b0e7b0e2,0xf6d7b50f7b7b1e1b,0xf7b1b1b122100f20,0xe1b7d5cfd1b1b70,0xbebfd1b0f13b1ddb,0xab0022abab80f2ed,0x8d1e4ab10f02201e,0xdbd00ed51f0041f4,0x2e4d0f2e4adfb2d7,0x10f0a0f0a3f4e5dd,0x11e0110e00e106c0,0x3fb3f4e0b1f1e161,0xe0d3f0e0e0f211c,0x611cd0e10e21e10b,0xe3fcc28b8bd1f1e1,0xbf3f8b0e28b2d011,0x4f004f30f24d22e8,0x1e262200f1f01001,0xe0221e00e20e012f,0xb0e024f1]) ZbY ZtC ZtE rfl (by decide +kernel)
def ZtG := Zf ZgC
set_option maxRecDepth 16384 in
lemma ZtH : 15 = ZgC.length := rfl
set_option maxRecDepth 16384 in
def ZgD : List (List Nat) := [[w2,w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtI : Zq true Zah 7 ZgD := Zh (nl := 15) (nx := ZtG) (Zb ZdT 25 [0x6c4c5b9c5c6eb1e6,0x8c7e5fb6e53c2bcc,0x5e0b7c0b9b3bdc]) ZbY ZtF ZtH rfl (by decide +kernel)
def Zzr := Zf ZgD
set_option maxRecDepth 16384 in
lemma Zzs : 1 = ZgD.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyu : ZX true ZaF Zah 8 := Zv ZaY ZtI (by decide +kernel)

def Zco : Nat := 12948046500200494
def ZdU : List Nat := [0,1,2,3]
def Zrx : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zko : Zz Zco ZdU Zrx = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zry : List ZI := []
lemma ZqK : ∀ p ∈ Zry, Zd true ZdU Zco p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zyv : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZhZ : ZK := (Zyv.map (ZR true Zry),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxe : ZJ true ZdU Zco ZhZ := ZH (ZA ZqK (by decide +kernel)) (by decide +kernel)
def Zxf : List Nat := [2,4,8,32]
def Zxg : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def ZtJ := Zf ZhZ.cuts
def ZtK := Zf (ZhZ.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtL : ZL true ZdU Zco Zrx ZhZ 0 0 4095 4 12 4096 68736258049 281474976710655 Zxf Zxg ZtJ ZtK := ZE Zko Zxe (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyw : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgE : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtM : Zq true Zco 3 ZgE := Zh (nl := 0) (nx := []) (Zb Zyw 0 []) ZtL (Zs true Zco 2) rfl rfl (by decide +kernel)
def Zzt := Zf ZgE
set_option maxRecDepth 16384 in
lemma Zzu : 1 = ZgE.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyx : ZX true ZdU Zco 4 := Zv Zko ZtM (by decide +kernel)

def Zbi : Nat := 9849522676848167088
def Zcp : List Nat := [0,1,2,3]
def Zrz : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
lemma Zda : Zz Zbi Zcp Zrz = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtN : Zd true Zcp Zbi (43690,3,[1,2,3],false) := Zo (w := 1) Zda Zbf ZbG (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtO : Zd true Zcp Zbi (61680,3,[3,1,0],true) := Zo (w := 4) Zda Zaz ZaP (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkp : List ZI := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqL : ∀ p ∈ Zkp, Zd true Zcp Zbi p := by
  intro p hp
  simp only [Zkp, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ZtN
  · exact ZtO
set_option maxRecDepth 16384 in
def Zyy : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def Zia : ZK := (Zyy.map (ZR true Zkp),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxh : ZJ true Zcp Zbi Zia := ZH (ZA ZqL (by decide +kernel)) (by decide +kernel)
def Zxi : List Nat := [16,32,128,2048,32768]
def Zxj : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def ZtP := Zf Zia.cuts
def ZtQ := Zf (Zia.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjx : ZL true Zcp Zbi Zrz Zia 2 2 2047 5 11 2048 17600780175361 36028797018963967 Zxi Zxj ZtP ZtQ := ZE Zda Zxh (by decide +kernel)
set_option maxRecDepth 16384 in
def ZrA : List (List Nat) := [[3,0,1,2]]
set_option maxRecDepth 16384 in
def ZgF : List (List Nat) := [[w39,w2,w3,w4],[w17,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtR : Zq true Zbi 3 ZgF := Zh (nl := 0) (nx := []) (Zb ZrA 0 []) Zjx (Zs true Zbi 2) rfl rfl (by decide +kernel)
def ZtS := Zf ZgF
set_option maxRecDepth 16384 in
lemma ZtT : 2 = ZgF.length := rfl
set_option maxRecDepth 16384 in
def ZgG : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtU : Zq true Zbi 4 ZgG := Zh (nl := 2) (nx := ZtS) (Zb ZrA 4 [12816]) Zjx ZtR ZtT rfl (by decide +kernel)
def Zzv := Zf ZgG
set_option maxRecDepth 16384 in
lemma Zzw : 1 = ZgG.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrB : ZX true Zcp Zbi 5 := Zv Zda ZtU (by decide +kernel)

def Zal : Nat := 9849578202185382704
def ZaM : List Nat := [0,1,2,3,4]
def ZrC : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,0,8),(4,7,23)]
set_option maxHeartbeats 0 in
lemma Zbj : Zz Zal ZaM ZrC = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtV : Zd true ZaM Zal (4042322160,6,[3,4,1,0],true) := Zo (w := 4) Zbj ZdR Zrt (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtW : Zd true ZaM Zal (2863311530,6,[1,2,3,4],false) := Zo (w := 1) Zbj ZiP Zvq (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtX : Zd true ZaM Zal (1431655765,4,[2,3,4,1],false) := Zo (w := 0) Zbj Zko Zyx (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtY : Zd true ZaM Zal (4294901760,5,[0,1,2,3],false) := Zo (w := 16) Zbj Zda ZrB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtZ : Zd true ZaM Zal (286331153,3,[2,3,4],false) := Zo (w := 0) Zbj Zaz ZaP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zua : Zd true ZaM Zal (65535,4,[3,0,2,1],false) := Zo (w := 0) Zbj ZdQ Zki (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zub : Zd true ZaM Zal (251662080,3,[4,1,0],true) := Zo (w := 8) Zbj Zaz ZaP (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkq : List ZI := [(4042322160,6,[3,4,1,0],true),(2863311530,6,[1,2,3,4],false),(1431655765,4,[2,3,4,1],false),(4294901760,5,[0,1,2,3],false),(286331153,3,[2,3,4],false),(65535,4,[3,0,2,1],false),(251662080,3,[4,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqM : ∀ p ∈ Zkq, Zd true ZaM Zal p := by
  intro p hp
  simp only [Zkq, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZtV
  · exact ZtW
  · exact ZtX
  · exact ZtY
  · exact ZtZ
  · exact Zua
  · exact Zub
set_option maxRecDepth 16384 in
def Zyz : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,3)]),(0,[]),(1,[]),(2,[]),(3,[(0,0,1)]),(4,[]),(1,[(3,0,2)]),(1,[(1,0,2)]),(1,[(1,0,3)]),(1,[(2,1,2)]),(0,[(0,0,2)]),(3,[]),(5,[]),(0,[(0,0,2),(2,1,4)]),(6,[]),(0,[(2,0,2)]),(3,[(2,2,3)]),(1,[(1,0,2),(0,3,4)]),(0,[(2,0,2),(2,3,4)]),(1,[(3,0,2),(2,1,4)]),(0,[(0,1,2),(2,0,4)]),(0,[(0,1,2)]),(0,[(2,1,2),(2,3,4)]),(1,[(3,0,3)]),(0,[(2,1,2)]),(0,[(2,0,1)]),(1,[(0,2,3)]),(1,[(0,2,3),(2,1,4)]),(0,[(0,0,1)]),(1,[(3,2,3),(1,0,4)]),(1,[(3,2,3)])]
set_option maxRecDepth 16384 in
def Zib : ZK := (Zyz.map (ZR true Zkq),[],[[]],[4,5,8,9,11,12,13,15,20,21,23,27,31],[0,1,2,3,6,7,10,14,16,17,18,19,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxk : ZJ true ZaM Zal Zib := ZH (ZA ZqM (by decide +kernel)) (by decide +kernel)
def Zxl : List Nat := [16,32,256,512,2048,4096,8192,32768,1048576,2097152,8388608,134217728,2147483648]
def Zxm : List Nat := [1,2,4,8,64,128,1024,16384,65536,131072,262144,524288,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def Zuc := Zf Zib.cuts
def Zud := Zf (Zib.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zdb : ZL true ZaM Zal ZrC Zib 31 31 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) Zxl Zxm Zuc Zud := ZE Zbj Zxk (by decide +kernel)
set_option maxRecDepth 16384 in
def Zic : List (List Nat) := [[14,5,0,9,2,12,1,11,4,7,6,16,23,24,26,28],[15,10,33,32,34,31,36,38,35,37,39,30,40,21,41,17],[3,18,19,42,43,25,8,27,20,13,22,29,44,59,47,55],[48,57,54,58,53,51,52,46,50,49,61,45,56,60]]
set_option maxRecDepth 16384 in
def ZgH : List (List Nat) := [[w39,w241,w2,w3,w4],[w39,w242,w3,w4,w1],[w39,w151,w3,w4,w1],[w39,w2,w243,w3,w1],[w244,w17,w3,w4,w1],[w17,w152,w3,w4,w1],[w17,w3,w0,w4,w245],[w17,w0,w4,w246,w1],[w151,w152,w3,w4,w1],[w39,0x33f3000033f30000,w2,w3,w4],[w39,0x88a888a888a888a8,w3,w4,w1],[0x80f080f080f080f0,w17,w3,w4,w1],[w17,w3,w0,w4,0xff880000ff880000]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zue : Zq true Zal 4 ZgH := Zh (nl := 0) (nx := []) (Zb Zic 0 []) Zdb (Zs true Zal 3) rfl rfl (by decide +kernel)
def Zuf := Zf ZgH
set_option maxRecDepth 16384 in
lemma Zug : 13 = ZgH.length := rfl
set_option maxRecDepth 16384 in
def ZgI : List (List Nat) := [[w39,w75,w2,w3,w4,w1],[w39,w190,w2,w3,w4,w1],[w39,w17,w3,w4,w1],[w39,w2,w26,w3,w4,w1],[w39,w2,w186,w3,w4,w1],[w39,w2,w3,w191,w4,w1],[w247,w17,w3,w0,w4,w1],[w75,w17,w3,w0,w4,w1],[w190,w17,w3,w0,w4,w1],[w17,w3,w0,w191,w4,w1],[w17,w3,w0,w4,w119,w1],[w39,w2,w137,w3,w4,w1],[w39,w2,w3,0xccfcccfcccfcccfc,w4,w1],[w39,w2,w3,w4,0xff0f0000ff0f0000,w1],[w244,w2,w3,w4,w1],[w113,w2,w3,w4,w1],[w75,w151,w3,w0,w4,w1],[w75,w2,w152,w3,w4,w1],[0x3300ff003300ff00,w2,w3,w0,w4,w1],[w241,w2,w3,w0,w4],[0x7700770077007700,w17,w3,w0,w4,w1],[0x7777000077770000,w17,w3,w0,w4,w1],[w17,w3,w0,w4,0xff88ff88ff88ff88,w1],[w242,w3,w0,w4,w1],[w151,w3,w0,w4,w1],[0xaa88aa88aa88aa88,w3,w0,w4,w1],[w2,w152,w3,w4,w1],[w2,w243,w3,w0,w4,w1],[w2,w3,0xccffccccccffcccc,w0,w4,w1],[w2,w3,w0,w4,w245],[w2,w3,w0,w4,w246,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuh : Zq true Zal 5 ZgI := Zh (nl := 13) (nx := Zuf) (Zb Zic 85 [0xb33229b08b37b36b,0x1cbbcbb29acab0b5,0x2233c1c0b8ebadb2,0xb7cfb6c91166ccdb,0xc8c2abec11dc066f,0x117b6c118bfc4489,0x10d9b100e67cbb00,0x4c4c1cb004ceb3]) Zdb Zue Zug rfl (by decide +kernel)
def Zui := Zf ZgI
set_option maxRecDepth 16384 in
lemma Zuj : 31 = ZgI.length := rfl
set_option maxRecDepth 16384 in
def ZgJ : List (List Nat) := [[w36,w2,w3,w0,w4,w1],[w39,w2,w3,w4,w1],[w247,w2,w3,w0,w4,w1],[w75,w2,w3,w0,w4,w1],[w190,w2,w3,w0,w4,w1],[w17,w3,w0,w4,w1],[w2,w26,w3,w0,w4,w1],[w2,w186,w3,w0,w4,w1],[w2,w3,w0,w191,w4,w1],[w2,w3,w0,w4,w119,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuk : Zq true Zal 6 ZgJ := Zh (nl := 31) (nx := Zui) (Zb Zic 228 [0x30e02e15883e04e1,0xb0b00e28c09c01e,0xdbab009b9e37b31d,0xe0c00b0bbb8b0b0b,0x570ceb54e0102d11,0xb0e04d13d2ea52e0,0xcb5885116d05d1e5,0xe1bab5b0101000ea,0x8d0051e2b887d152,0x8b2b77550e1bfb11,0x9d5c1e20e4572b2b,0x3c11e2bd885cad5c,0x2e27b1e2fb881cb1,0xd6b10e27e1eb881c,0x6b6bdd510e711a1c,0x10e2c6e19b6b1001,0x75db2c10e755ed00,0xe4b7551fd14e3b1c,0x8800bb4b4b00f52,0xe910f01e93c0e50e,0x70020f57e0a0e012,7]) Zdb Zuh Zuj rfl (by decide +kernel)
def Zul := Zf ZgJ
set_option maxRecDepth 16384 in
lemma Zum : 10 = ZgJ.length := rfl
set_option maxRecDepth 16384 in
def ZgK : List (List Nat) := [[w2,w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zun : Zq true Zal 7 ZgK := Zh (nl := 10) (nx := Zul) (Zb Zic 23 [0xbab1ceb1e6de4bb4,0xb2e68b1e6db77cb9,505727]) Zdb Zuk Zum rfl (by decide +kernel)
def Zzx := Zf ZgK
set_option maxRecDepth 16384 in
lemma Zzy : 1 = ZgK.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyA : ZX true ZaM Zal 8 := Zv Zbj Zun (by decide +kernel)

def ZbR : Nat := 2893606913523066920
def Zdc : List Nat := [0,1,2]
def ZrD : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zid : Zz ZbR Zdc ZrD = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zuo : Zd true Zdc ZbR (170,3,[1,2],false) := Zo (w := 1) Zid ZcF Zge (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkr : List ZI := [(170,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqN : ∀ p ∈ Zkr, Zd true Zdc ZbR p := by
  intro p hp
  simp only [Zkr, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zuo
set_option maxRecDepth 16384 in
def ZyB : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zie : ZK := (ZyB.map (ZR true Zkr),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxn : ZJ true Zdc ZbR Zie := ZH (ZA ZqN (by decide +kernel)) (by decide +kernel)
def Zxo : List Nat := [8,32]
def Zxp : List Nat := [1,2,4,16,64,128]
def Zup := Zf Zie.cuts
def Zuq := Zf (Zie.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zur : ZL true Zdc ZbR ZrD Zie 1 1 63 2 6 64 65 4095 Zxo Zxp Zup Zuq := ZE Zid Zxn (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyC : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgL : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zus : Zq true ZbR 3 ZgL := Zh (nl := 0) (nx := []) (Zb ZyC 2 [480]) Zur (Zs true ZbR 2) rfl rfl (by decide +kernel)
def Zzz := Zf ZgL
set_option maxRecDepth 16384 in
lemma ZzA : 1 = ZgL.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyD : ZX true Zdc ZbR 4 := Zv Zid Zus (by decide +kernel)

def ZaZ : Nat := 626009900357519536
def Zcq : List Nat := [0,1,2,3]
def ZrE : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
lemma ZdV : Zz ZaZ Zcq ZrE = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zut : Zd true Zcq ZaZ (52428,4,[0,2,3],false) := Zo (w := 2) ZdV Zid ZyD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuu : Zd true Zcq ZaZ (43690,4,[1,2,3],false) := Zo (w := 1) ZdV Zcj Zgg (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zks : List ZI := [(52428,4,[0,2,3],false),(43690,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqO : ∀ p ∈ Zks, Zd true Zcq ZaZ p := by
  intro p hp
  simp only [Zks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Zut
  · exact Zuu
set_option maxRecDepth 16384 in
def ZyE : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def Zif : ZK := (ZyE.map (ZR true Zks),[],[[]],[4,5,7,11],[0,1,2,3,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxq : ZJ true Zcq ZaZ Zif := ZH (ZA ZqO (by decide +kernel)) (by decide +kernel)
def Zxr : List Nat := [16,32,128,2048]
def Zxs : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384,32768]
def Zuv := Zf Zif.cuts
def Zuw := Zf (Zif.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZgM : ZL true Zcq ZaZ ZrE Zif 2 2 4095 4 12 4096 68736258049 281474976710655 Zxr Zxs Zuv Zuw := ZE ZdV Zxq (by decide +kernel)
set_option maxRecDepth 16384 in
def Zkt : List (List Nat) := [[0,1,2,3,4,5,6]]
set_option maxRecDepth 16384 in
def ZgN : List (List Nat) := [[w39,w57,w2,w3],[w239,w3,w0,w4],[w50,w2,w0,w4],[w114,w3,w0,w4],[w2,w123,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zux : Zq true ZaZ 3 ZgN := Zh (nl := 0) (nx := []) (Zb Zkt 0 []) ZgM (Zs true ZaZ 2) rfl rfl (by decide +kernel)
def Zuy := Zf ZgN
set_option maxRecDepth 16384 in
lemma Zuz : 5 = ZgN.length := rfl
set_option maxRecDepth 16384 in
def ZgO : List (List Nat) := [[w39,w2,w3,w0,w4],[w57,w2,w3,w0,w4],[w2,w3,w33,w0,w4],[w2,w3,w0,w4,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuA : Zq true ZaZ 4 ZgO := Zh (nl := 5) (nx := Zuy) (Zb Zkt 10 [0x615403122]) ZgM Zux Zuz rfl (by decide +kernel)
def ZuB := Zf ZgO
set_option maxRecDepth 16384 in
lemma ZuC : 4 = ZgO.length := rfl
set_option maxRecDepth 16384 in
def ZgP : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuD : Zq true ZaZ 5 ZgP := Zh (nl := 4) (nx := ZuB) (Zb Zkt 10 [0x32545e05e13e0]) ZgM ZuA ZuC rfl (by decide +kernel)
def ZzB := Zf ZgP
set_option maxRecDepth 16384 in
lemma ZzC : 1 = ZgP.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyF : ZX true Zcq ZaZ 6 := Zv ZdV ZuD (by decide +kernel)

def Zg : Nat := 16493347523594611951
set_option maxHeartbeats 0 in
lemma Zjy : Zg < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zjz : ZaK Zg stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuE : Zd true stop_R stop_T (6148914691236517205,6,[2,5,3,4,1],false) := Zo (w := 0) stop_B ZcY Zyn (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuF : Zd true stop_R stop_T (280375465082880,5,[0,2,1],true) := Zo (w := 40) stop_B ZcC Zgb (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuG : Zd true stop_R stop_T (13107,3,[3,2,0],false) := Zo (w := 0) stop_B Zaz ZaP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuH : Zd true stop_R stop_T (18374686479671623680,3,[2,1,0],true) := Zo (w := 56) stop_B Zbf ZbG (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuI : Zd true stop_R stop_T (38281180948201472,3,[2,4],false) := Zo (w := 35) stop_B ZcF Zge (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuJ : Zd true stop_R stop_T (18374966859414961920,8,[2,4,1,0,5],true) := Zo (w := 8) stop_B ZaY Zyu (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuK : Zd true stop_R stop_T (18446744069414584320,9,[3,0,1,2,4],false) := Zo (w := 32) stop_B Zad Zrk (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuL : Zd true stop_R stop_T (263882790727680,3,[0,1,5],true) := Zo (w := 12) stop_B Zaz ZaP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuM : Zd true stop_R stop_T (71777214277877760,7,[0,1,2,4],false) := Zo (w := 32) stop_B ZbH Zwq (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuN : Zd true stop_R stop_T (281470681808895,8,[5,1,3,2,0],false) := Zo (w := 0) stop_B Zbj ZyA (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqP : Zd true stop_R stop_T (47851476196393130,6,[5,1,4,2],false) := Zo (w := 1) stop_B ZdV ZyF (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqQ : Zd true stop_R stop_T (14699973484109365248,3,[0,2,4],false) := Zo (w := 42) stop_B Zaz ZaP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqR : Zd true stop_R stop_T (93823560602965,4,[2,5,3,1],false) := Zo (w := 0) stop_B ZdQ Zki (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqS : Zd true stop_R stop_T (187647121205930,5,[5,1,3,2],false) := Zo (w := 1) stop_B Zda ZrB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqT : Zd true stop_R stop_T (186916976765440,3,[2,1,5],true) := Zo (w := 9) stop_B Zaz ZaP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqU : Zd true stop_R stop_T (67555025202708480,3,[4,0,1],true) := Zo (w := 36) stop_B Zbf ZbG (by decide +kernel)
set_option maxRecDepth 16384 in
def Zku : List ZI := [(6148914691236517205,6,[2,5,3,4,1],false),(280375465082880,5,[0,2,1],true),(13107,3,[3,2,0],false),(18374686479671623680,3,[2,1,0],true),(38281180948201472,3,[2,4],false),(18374966859414961920,8,[2,4,1,0,5],true),(18446744069414584320,9,[3,0,1,2,4],false),(263882790727680,3,[0,1,5],true),(71777214277877760,7,[0,1,2,4],false),(281470681808895,8,[5,1,3,2,0],false),(47851476196393130,6,[5,1,4,2],false),(14699973484109365248,3,[0,2,4],false),(93823560602965,4,[2,5,3,1],false),(187647121205930,5,[5,1,3,2],false),(186916976765440,3,[2,1,5],true),(67555025202708480,3,[4,0,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqV : ∀ p ∈ Zku, Zd true stop_R stop_T p := by
  intro p hp
  simp only [Zku, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZuE
  · exact ZuF
  · exact ZuG
  · exact ZuH
  · exact ZuI
  · exact ZuJ
  · exact ZuK
  · exact ZuL
  · exact ZuM
  · exact ZuN
  · exact ZqP
  · exact ZqQ
  · exact ZqR
  · exact ZqS
  · exact ZqT
  · exact ZqU
set_option maxRecDepth 16384 in
def ZyG : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(0,0,2),(0,3,5)]),(6,[(1,0,3),(0,1,2),(0,3,6)]),(7,[]),(6,[(1,2,3),(0,1,5)]),(6,[(1,0,3),(1,2,3),(0,1,6)]),(6,[(1,0,4),(1,2,3),(0,1,6)]),(8,[]),(9,[(0,1,4)]),(6,[(0,1,2)]),(10,[]),(11,[]),(5,[(0,2,3),(0,0,3)]),(9,[(0,1,4),(0,3,4)]),(0,[(0,1,4)]),(0,[(1,0,2)]),(6,[(0,1,2),(0,1,3),(1,0,3)]),(12,[]),(6,[(0,1,2),(0,1,3)]),(5,[(0,2,3)]),(5,[(0,2,3),(0,2,4)]),(6,[(0,1,2),(1,0,3)]),(1,[(0,0,2)]),(8,[(1,2,3)]),(6,[(0,1,2),(1,3,4)]),(13,[]),(6,[(0,1,2),(1,0,4)]),(6,[(1,1,2)]),(5,[(1,2,3)]),(5,[(1,2,3),(0,0,5)]),(5,[(1,2,3),(0,4,5)]),(13,[(0,0,1)]),(6,[(1,1,2),(0,3,5)]),(6,[(0,2,3)]),(6,[(1,1,2),(0,3,5),(1,0,6)]),(6,[(1,0,3),(1,1,2),(0,3,6)]),(1,[(1,0,2),(0,1,3)]),(6,[(1,3,4),(1,1,2),(0,3,6)]),(6,[(1,0,4),(1,1,2),(0,3,6)]),(1,[(1,0,2)]),(6,[(1,1,2),(1,0,3)]),(1,[(2,0,2)]),(6,[(1,1,2),(1,3,4)]),(6,[(1,1,2),(1,3,4),(0,5,6)]),(9,[(3,1,4)]),(6,[(1,1,2),(1,0,4)]),(9,[(0,0,1),(0,3,4),(1,1,6)]),(9,[(0,3,4),(1,1,5)]),(5,[(0,0,3)]),(6,[(1,1,3),(0,1,3),(1,0,6)]),(6,[(1,0,3),(0,1,3),(0,2,3)]),(6,[(0,1,3),(1,0,5)]),(6,[(1,0,3),(0,1,3)]),(5,[(0,0,3),(0,2,4)]),(1,[(0,0,1)]),(5,[]),(6,[(1,3,4),(0,1,3)]),(8,[(0,0,2),(1,3,4)]),(9,[(0,3,4)]),(6,[(0,1,3),(1,4,5)]),(9,[(0,0,1),(0,3,4)]),(6,[(0,1,3)]),(6,[(0,1,3),(1,1,3),(1,0,3)]),(6,[(0,1,3),(1,1,3)]),(0,[(0,0,1)]),(6,[(1,1,3),(0,1,3),(1,0,4)]),(5,[(0,0,2)]),(5,[(0,0,2),(1,3,5)]),(6,[(0,1,3),(0,2,3)]),(5,[(0,0,2),(0,2,4)]),(5,[(0,0,3),(0,0,2)]),(5,[(1,0,2)]),(5,[(1,0,2),(0,4,5)]),(1,[(0,1,2)]),(5,[(0,2,4)]),(5,[(0,2,4),(0,0,5)]),(5,[(0,2,4),(3,0,5)]),(5,[(0,2,4),(3,0,2)]),(8,[(0,0,2),(1,2,3)]),(14,[]),(6,[(0,1,3),(1,0,4)]),(5,[(3,0,2)]),(5,[(1,0,3)]),(5,[(1,0,3),(0,4,5)]),(5,[(1,0,3),(0,2,4),(0,5,6)]),(5,[(1,0,3),(0,2,5)]),(5,[(0,2,4),(1,0,3)]),(6,[(1,1,3),(1,0,3)]),(6,[(1,1,3),(1,3,4),(0,1,6)]),(6,[(1,1,3),(1,3,4)]),(6,[(1,1,3)]),(6,[(1,1,3),(1,0,4)]),(9,[]),(9,[(0,1,3)]),(9,[(0,0,1)]),(6,[(1,1,4),(0,3,5)]),(6,[(1,1,4)]),(6,[]),(6,[(0,2,3),(1,1,5),(1,0,5)]),(6,[(0,2,3),(1,1,5)]),(6,[(0,2,3),(1,1,5),(1,0,3)]),(5,[(0,2,4),(0,0,2),(1,3,6)]),(5,[(0,0,2),(1,3,5),(3,1,2),(2,0,7)]),(5,[(3,1,2),(0,0,2),(1,3,6)]),(6,[(1,3,4),(0,2,3),(1,1,6)]),(6,[(1,0,4),(0,2,3),(1,1,6)]),(8,[(0,1,2)]),(6,[(0,2,3),(1,0,5)]),(8,[(0,1,2),(1,3,4)]),(6,[(0,2,3),(1,4,5)]),(5,[(1,0,2),(0,3,5)]),(6,[(0,2,3),(1,2,3)]),(6,[(2,2,3)]),(6,[(0,2,3),(1,0,3)]),(5,[(0,0,2),(3,1,2),(2,0,6)]),(5,[(0,0,2),(3,1,2)]),(6,[(0,2,3),(1,3,4)]),(6,[(0,2,3),(1,0,4)]),(1,[(2,1,2)]),(6,[(0,2,3),(1,0,4),(2,2,4),(2,3,7)]),(6,[(0,2,3),(2,2,4),(2,3,6)]),(9,[(1,1,3),(0,4,5)]),(9,[(0,0,1),(1,1,3),(0,4,6)]),(6,[(1,3,4),(1,2,3),(0,1,6)]),(9,[(1,1,3)]),(9,[(0,0,1),(1,1,3)]),(6,[(1,2,3),(1,0,3)]),(6,[(1,2,3),(1,3,4)]),(15,[]),(6,[(1,2,3)]),(9,[(1,1,3),(0,0,5)]),(1,[(1,1,2)]),(6,[(1,2,3),(1,0,4)]),(6,[(1,2,4),(0,3,5)]),(6,[(1,2,4)]),(5,[(0,2,4),(0,3,5)]),(5,[(0,2,4),(0,0,5),(1,3,6)]),(6,[(2,2,3),(1,0,3)]),(9,[(0,0,1),(1,3,5),(0,4,6)]),(9,[(0,0,1),(1,3,5)]),(5,[(0,2,4),(3,3,5)]),(5,[(0,2,4),(3,0,5),(3,1,5)]),(5,[(0,2,4),(3,1,5),(2,0,6)]),(5,[(0,2,4),(3,1,5)]),(5,[(2,2,3),(0,2,4)]),(5,[(0,2,4),(3,1,2),(2,0,6)]),(5,[(0,2,4),(3,1,2)]),(8,[(1,2,3),(0,0,4)]),(6,[(1,3,4),(0,2,5)]),(9,[(0,0,1),(2,4,5)]),(9,[(0,0,1),(2,3,5)]),(9,[(3,1,4),(0,0,1)]),(9,[(3,1,3),(0,0,1)]),(6,[(1,0,3)]),(5,[(2,2,3)]),(5,[(3,0,2),(3,1,2)]),(5,[(3,1,2),(2,0,5)]),(5,[(3,1,2)]),(6,[(1,3,4),(0,1,5)]),(6,[(1,3,4)]),(8,[(1,2,3),(0,1,4)]),(9,[(3,1,3)]),(6,[(2,2,4),(1,3,4)]),(6,[(1,0,4)]),(9,[(2,1,3)]),(6,[(2,2,4),(1,0,4)]),(6,[(1,0,4),(2,2,4),(2,3,6)]),(6,[(2,2,4)]),(6,[(2,2,4),(2,3,5)])]
set_option maxRecDepth 16384 in
def Zdt : List ZP := ZyG.map (ZR true Zku)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zdk : ∀ x ∈ Zdt, ZbS true stop_R stop_T x := ZA ZqV (by decide +kernel)
set_option maxRecDepth 16384 in
def ZoI : List Nat := []
set_option maxRecDepth 16384 in
def ZoJ : List Nat := [10244352,10369738,13448256,10377472,10377506,5466498,11444736,12384962,15952258,5335426,13855106,12116480,11757954,13574656,15706818,10254722,1141122,3369346,3236096,1272194,10134016,5263616,7563650,9982208,13444096,5466530,12100096,3369378,10002944,10396160,15706851,5466531,9986304,10410593,11313664,10115681,10148449,13576906,10244362,13444106,12374528,11317760,10244354,13576610,4477184,13444098,9986560,9660802,1049602,15579874,2363648,3187200,15507968,5267712,9986826,12982986,13444618,10244608,10375680,13443584,15573504,10252800,2380032,14903682,2380034,10619266,2097410,13448192,12505600,1090048,5317632,15704576,12362240,15690118,10369414,13448258,13576578,10377602,10377922,12507842,10252544,10248448,1073664,3203584,10369410,10447234,13447680,15182530,9570690,12382720,15577600,12790146,15690114,6666946,5334016,10255042,2364416,6574336,10768640,10885506,15180288,10886338,13052290,2531840,6791680,10953216,10369442,2400768,10447266,15690146,15706850,6332928,13410816,1272226,15706819,13855107,13855110,13576582,10115360,10377504,12507745,10377505,10287810,10287842,10255074,12384994,10410690,10377825,13443328,12245601,9982210,9982218,13448261,12374786,10377474,12116224,7447040,12341504,13377792]
set_option maxRecDepth 16384 in
def Zj : List (List Nat) := [[4,2,1,3,7,1048705,0,15,5087,5077,985,14,4692,600,1048706,29],[1369,4702,984,1305,1048707,1048703,1018,1728,1012,4232,1863,3388,5101,2248,1629,989],[3327,920,4784,1076,2342,3847,1310,925,98,77,3712,1764,3195,1048702,2149,5196],[1048708,21,2810,1403,3707,1343,933,2879,1694,3264,997,1468,58,4794,4475,5],[5109,78,71,11,692,1113,3939,2887,1309,3272,97,3322,18,1957,669,1244],[1318,4716,17,1049,1856,604,4090,4098,1054,207,4552,70,2902,37,3003,1048709],[96,3095,1401,1336,62,1048710,1048711,4167,4697,5085,1822,5111,1630,2979,2971,4717],[664,955,1048717,4700,4483,64,3292,1440,2049,1048700,4155,591,2024,19,761,2934],[532,1048714,677,2350,3834,2345,1470,3454,1048713,3260,3387,728,4540,2409,1435,4903],[1048712,57,3709,3002,4816,5153,52,1048701,1083,4163,5088,5100,16,27,1371,4175],[59,2875,1175,696,625,1048699,4735,4182,2214,3065,527,2874,33,4811,1037,1048704],[4724,79,5118,1062,4219,820,4247,1048715,54,1960,1048727,5119,4560,3385,540,4299],[4698,1965,4808,4548,4703,1048698,5137,769,1110,1529,938,612,1082,73,128,3259],[1825,3416,2967,1048721,2052,271,276,83,1048716,1829,1532,219,134,4738,1437,1048696],[4715,1125,5157,294,12,712,1921,562,950,2929,1048693,122,4734,4111,1048723,704],[4259,3770,1240,75,2772,1337,1017,3762,3705,211,2899,1048728,1048726,3000,5102,1467],[23,3422,2417,1048695,1245,3324,740,76,1048749,35,4229]]
set_option maxHeartbeats 0 in
lemma ZuO : ZcS Zg ZoI = true := by decide +kernel
lemma capStep {D D' : List Zi} (hD : Zc Zg D) (hs : List Nat) (h : ZdL Zg Zdt D ZoJ ZoI D' hs = true) : Zc Zg D' := ZiJ Zjy Zjz Zdk hD ZuO D' hs h
lemma capStepP (CP : List Nat) (hH : ZcS Zg CP = true) {D D' : List Zi} (hD : Zc Zg D) (hs : List Nat) (h : ZdL Zg Zdt D ZoJ CP D' hs = true) : Zc Zg D' := ZiJ Zjy Zjz Zdk hD hH D' hs h
set_option maxRecDepth 16384 in
def Ze : List (List Nat) := [[w1,w0,w2,w3,w5,w4,w6,w7,w8,w10,w9,w11,w13,w12,w15,w19],[w14,w17,w20,w22,w24,w27,w29,w23,w25,w28,w31,w34,w35,w32,w37,w41],[w40,w43,w45,w46,w48,w51,w53,w52,w55,w54,w56,w59,w58,w60,w61,w63],[w62,w65,w68,w67,w72,w74,w70,w66,w71,w73,w21,w69,w77,w76,w80,w81],[w16,w82,w83,w38,w84,w88,w94,w93,w95,w105,w103,w97,w98,w102,w99,w100],[w104,w101,w111,w108,w110,w109,w106,w121,w134,w130,w132,w129,w131,w133,w128,w140],[w141,w138,w139,w142,w168,w169,w165,w167,w175,w160,w161,w164,w171,w172,w170,w173],[w174,w155,w156,w157,w158,w159,w153,w162,w163,w166,w154,w195,w197,w198,w199,w200],[w203,w204,w205,w201,w202,w192,w193,w194,w196,w264,w265,w266,w267,w269,w254,w256],[w257,w258,w259,w260,w262,w263,w268,w261,w250,w255,w251,w252,w253,w248,w249,0x404040f0000000f],[0xfbfbfbf0fffffff0,0xffffbbb0fffffff0,0x11001f0011001f,0x11111313ffffffff,0xeaeae2e2eaeae2e2,0xeeeee2e2eeeee2e2,0xffb0ffb0fff0fff0,0xbbb0bbb0fff0fff0,0xbbbbb0b0fffff0f0,0xfff0ff30fff0fff0,0xfafaf2f2fafafafa,0xffffa2a2ffffaaaa,0xffffb0b0fffff0f0,0xfffff2f2fffffafa,0x3f0000003f,0x30300000f0f],[0x1111131311111313,0x33333030fffff0f0,0xffaaffa0ffaaffa0,0xfff0ffc0fff0ffc0,0xffff8080ffff8080,0xffffffc0ffffffc0]]
def ZuP : List Zi := Zn Ze 256 5 (unB 43 0x408100c3680 1)
def ZuQ : List Nat := [687,2065,660,4019,2734,860,2919,1723,1233,881]
set_option maxHeartbeats 0 in
lemma ZjA : Zc Zg ZuP := capStepP ZuQ (by decide +kernel) (ZdJ Zg) (Zm 173 0 0 (Zb Zj 0 (unW 0 0))) (by decide +kernel)
def ZgZ : List Zi := Zn Ze 256 6 (unB 50 0x143884400c1d8b01020903074062808240c1d0e02660903074500409640c1d0106023515074045c08ac301d0e0102350c074042008d4301d011a02350c07404209c2c301d01082b0b0c07404082594301d01081d0c25074040811640c99 15)
def ZoK : List Nat := [747,15581696,2283,4079,844,15956354,4,487,15694210,2088,841,16]
set_option maxHeartbeats 0 in
lemma ZoL : Zc Zg ZgZ := capStepP ZoK (by decide +kernel) ZjA (Zm 173 1 0 (Zb Zj 21 (unW 0x452df499df63bdf45bdf2f0df95bdfa36df632df0ea01ef0ea01efcaf492df992dfea01ef16ddfcafcaf16ddf733df 6))) (by decide +kernel)
def Zha : List Zi := Zn Ze 256 6 (unB 50 0x418081055290e0102040c4a4042008103129011a02040c4a4500408100e39a2010204030d4068408100c350e028d04030d4040812303035050108210f074142818843c1d050e02210f074045c08ac401d01082b100b0743808848c0c1d 15)
def ZoM : List Nat := [2283,15512064,5267712,1233,487,4014,388,3251,12345600,16,3961,8]
set_option maxHeartbeats 0 in
lemma ZoN : Zc Zg Zha := capStepP ZoM (by decide +kernel) ZjA (Zm 173 1 0 (Zb Zj 40 (unW 0xaf1df2b0df2b0df16edf2b0df0096edfa02df07f1df7f1df47f7f1df16edf45bdf451df263bdf2b0df2b0df16edf01a5dfa60df63bdfa60df63bdf993dfa60df63bdf734df10af1df45bdf993df634dfa36df63bdf 11))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZuR : List Zi := (ZgZ ++ Zha)
set_option maxRecDepth 16384 in
lemma ZD : Zc Zg ZuR := (Za ZoL ZoN)
def Zhb : List Zi := Zn Ze 256 7 (unB 56 0x142804083c1099014c0408100c99016c0408100c992804088c100c99140408d8100c9914280440100c99fc040810240c9914040811680c99040810244c0c9904081024f40c9900140408110c99140408100d0c99040810240c549914040810544899140408100df099 15)
def ZoO : List Nat := [747,648,13580678,3771,4006,2283,844,13448192,422,1361,9990400,2919]
set_option maxHeartbeats 0 in
lemma ZoP : Zc Zg Zhb := capStepP ZoO (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 65 (unW 0x38f44fb4f34236f4cbf2e3b4f3447f36f4cbf2e344f2744fdc01ef44fcc01ef04f47f47f22cc01ef2cc01efb4f34736f4cbf2e3cbfcbf67ddf453dfcbfc95df2b2dfdc01eff22dff12dfc55df67ddfebedf3dc01eff12df453df2b2dfcbfebedfcc01ef 13))) (by decide +kernel)
def Zhc : List Zi := Zn Ze 256 7 (unB 54 0x380408106ca50010802041b29780408100c30a51080204030c29446808100c30a550102360403a344223c08100cf9108022e04033e4420099c100cf910802040b033e442008100c30f911a0204030c3e40500408100d810010802040360441808100c5581 15)
def ZoQ : List Nat := [2731,12511841,3191296,4079,40,16,13448192,4091,1372,2283,2407,2734]
set_option maxHeartbeats 0 in
lemma ZoR : Zc Zg Zhc := capStepP ZoQ (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 61 (unW 0x4e1f436f0e1ff6fdbf96f0e1f436f36f0c4f0a9f4dbf68edfa9fe1f96fdafe1f353dfc95df353df96fc4f353dfe1feb9dfb7ddf173dff56dff7edff3edf068edf0a9f04fc01ef36f454f317edfec01ef354f336f36f54fc4f54f3 12))) (by decide +kernel)
def Zhd : List Zi := Zn Ze 256 7 (unB 57 0x1080209033740008d0104819ba28041808240cdd38020c0412066e8e010209030c374084010481861ba28041808100e91001c02040806d0800108020403684000830102063420039f408100ca5fa0210040806529c01060204032940840102058194a041808100c54a5 15)
def ZoS : List Nat := [2283,15708672,2407,4079,5267712,2367744,16,4091,1233,2731,2088,422]
set_option maxHeartbeats 0 in
lemma ZoT : Zc Zg Zhd := capStepP ZoS (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 108 (unW 0x7eafb4fb4fdafdaf0c4fc4f0eaf004f04f00d01ef070b4fdafc4fc4f0004f0d01ef0717ddfdafdafc4f04f7c4feaf7dbf48fdaf68edf352df48f738f353df411dbf4104f148ff2adf454f54f468edf40004fb4f54f48ff2adf4e7edf6801ef6801ef4353df1b9df714df714df401b9df48f2b2dff2adf077cf7cf780df1dbf04f01eb3df7eaf54f404ff43df004f404f2b2df2b2df 19))) (by decide +kernel)
def Zhe : List Zi := Zn Ze 256 7 (unB 55 0x108021d0325075c020412184a0e8420082430941d083010e861283a50108020f2c074210041206580e842008240d701d00700810201a5a001080204034b40023404080696a8041808100d2de0083010201a5ae010204030c4b4210040806189680380408240cdd 15)
def ZoU : List Nat := [3771,12345600,2088,5470626,4014,13448192,1881,2734,713,81,844,2283]
set_option maxHeartbeats 0 in
lemma ZoV : Zc Zg Zhe := capStepP ZoU (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 84 (unW 0x47f1b2dfb4f6b2df096fe1ff14df1b2df1b9df047ff12df1b2df68edf05174dff12df1b2df674df02d01efebf432df1b2df96f27edfcbf2b2dfcbf7e1f104f1f6f6bf1736fc4f70e1fc4f738f44fdaf76bf44ff12df96fa9f76bf23adf68edfcbf23adf7e1febedf230df0ecaf0dafdafe1f76bf44fa9f02b9dfcaf00e1f1d01ef0 17))) (by decide +kernel)
def Zhf : List Zi := Zn Ze 256 7 (unB 54 0x380408cc0c301d1080233030c07442080240c301de160209030c074420242c0c301d108091d030c0754041808d8481d00501081012075428041840481d50e01021012075404200840481d50147021012077804082430481d10802090c12075404202c30481d 15)
def ZoW : List Nat := [747,12345600,2096,15710914,15694210,8,4079,1168,422,2924,487,2283]
set_option maxHeartbeats 0 in
lemma ZoX : Zc Zg Zhf := capStepP ZoW (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 35 (unW 0xe1f7dbfeb9df04f7cf2dbfe1f35ddf395df1056b2df0e1fb4f0afb4f7f6f0c4f0e07353df7e1f4e0e1f1e0 6))) (by decide +kernel)
def Zhg : List Zi := Zn Ze 256 7 (unB 54 0x420600824301d11a1802090c0754380408e0301d5010802380c0754046808e0301d0010602350c07540420602c301d10627020b0c075404203c2c301d106022b0b0c0778040824b4301d10802092d0c0744680824b4301d501080b2d0c075404081194301d 15)
def ZoY : List Nat := [1787,12345600,81,15694210,72,4079,15581696,487,844,2731,2283,4]
set_option maxHeartbeats 0 in
lemma ZoZ : Zc Zg Zhg := capStepP ZoY (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 41 (unW 0xebf596f2d50502d055f16df5f6f00d01ef0ebf47f053d01ef047f0a6fa2f047f96fc4f96fc4f96f96fc4f03b4b0 6))) (by decide +kernel)
def Zhh : List Zi := Zn Ze 256 7 (unB 54 0x1404202c6c1d50a01060b1b07543804082c6c1d50108020b1b0754045c082c6c1d00e01020939074004200824e41da010602093907780408240d301d1080209034c0754045c083c301de012702040c0744209c0810301d11a2702040c077804600824301d 15)
def Zpa : List Nat := [2731,12345600,12389058,8,4079,13448192,844,16,2734,4027,2283,2148]
set_option maxHeartbeats 0 in
lemma Zpb : Zc Zg Zhh := capStepP Zpa (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 67 (unW 0xb4fb4f706cedf96ff16dfc4f06cedf05d01ef717ddf6cedf353df75d01ef41e07ebedfe80df96f4d01ef0f6ff16dfdbf2b9df96f00d01ef76cedf4d01ef70f16dfc4f6cedf96f00d01ef717ddf6cedf353df96fb9fdbf414df96fb9f54f504503bab02d0b2f 13))) (by decide +kernel)
def Zhi : List Zi := Zn Ze 256 7 (unB 55 0xa0106020943074a020c0426860ea804180825a41d0831381020a83a10618020915074a020c04702a0e84180824b4541da008104818a83a10802090315075c2c0412069a0e842008240d341d0070081048d83a0010802091b0754020c0412360e940418084c6c1d 15)
def Zpc : List Nat := [2283,15581696,1267,15694210,5267712,16,4079,422,2148,2088,2696,2731]
set_option maxHeartbeats 0 in
lemma Zpd : Zc Zg Zhi := capStepP Zpc (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 64 (unW 0x738fdaf04fdaf3d01efc4f738f2d01ef04f47f712df048f47f712dfd4f712df0790df712dfcaf38f17edf352df2352df7cf67ddfb9fe1f35ddf17edfc11dfc11dfb9f352df7e70df0dbf04f004f48f0d01ef7eaf0c4f36f04f04f048f0d01ef717ddfdaf04fdaf3d01efc4f 14))) (by decide +kernel)
def Zhj : List Zi := Zn Ze 256 7 (unB 54 0x420088c2c0c1d108022b0b0307540420402c0c1d50108026a030740040825940c1d106020990030740040825fc0c1d501020b7f030744200825500c1d11a020954030778040825140c1d108020945030745f80825140c1d501080b4503075405f82d140c1d 15)
def Zpe : List Nat := [747,5267712,8,4079,2734,10256640,1233,13859202,2921,2731,16,2283]
set_option maxHeartbeats 0 in
lemma Zpf : Zc Zg Zhj := capStepP Zpe (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 47 (unW 0x96f0fbf96f8cf048f96f96f0f4bdf2fbfc16df0e117edf64f17edffaf1148f117edf2c16df353df426df73f00ec4f48fc4fc4f0b5ddfeb9dfeb9df712df2dbf68edffbf1b9dffbf 9))) (by decide +kernel)
def Zhk : List Zi := Zn Ze 256 7 (unB 56 0x1584a0082c0c1d1438a0082c0c1d143920082c0c1d14a020082c0c1dbc0420082c0c1d14a05c082c0c1d042090082c0c1d04209c082c0c1d140420d02c0c1d001438842c0c1d140420842c0c1d140600842c0c1d142818842c0c1d14a018842c0c1d143808842c0c1d 15)
def Zpg : List Nat := [747,5267712,15708672,8,15956354,3961,2291,2731,4014,2283,2279,422]
set_option maxHeartbeats 0 in
lemma Zph : Zc Zg Zhk := capStepP Zpg (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 37 (unW 0x670df20120e1f22e054f070001ff048fcbf0b70dfe1f670dfe1f1e1670df16d01ef493df670df5670df670df5670df670df2290001ff6d01ef1 8))) (by decide +kernel)
def ZdW : List Zi := Zn Ze 256 7 (unB 55 0x108023a0903074302047412060eb8088410240c1d28a00812d0183aa0106025903074a282c0426060e94a018084c0c1da008104898183a1080209130307680204127a060e84200824f40c1d2808401358183a00e0102350307400210046a060ea8041808d40c1d 15)
def Zkv : List Nat := [747,15581696,5267712,8,4079,15694210,2921,2283,16,487,3251,2696]
set_option maxHeartbeats 0 in
lemma Zkw : Zc Zg ZdW := capStepP Zkv (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 72 (unW 0x1b2df352df48f0a9f01b2dfe1f48feaf7cf126d01ef21d01ef47f29b38f9d01ef04fcaf17ddf244f8d01ef7d01ef38f38f0e248f248f5d01ef850dfe1f1b4f1dbf5196f04f104fcaf48f0d01ef1850dfb4fb4f850dfc5f096f36f04fcaf48f0d01ef0850df38fd4f04fcaf 14))) (by decide +kernel)
def ZdX : List Zi := Zn Ze 256 7 (unB 56 0x4200884240c1d06000884240c1d28180884240c1da0180884240c1d04180998240c1d041808d8240c1d04180a08240c1d00042040240c1d28041840240c1d38040840240c1d04200840240c1d051c0840240c1d000420e8240c1d280418e8240c1d380408e8240c1d 15)
def Zkx : List Nat := [2731,15581696,12389090,2088,4079,12345600,16,4091,3412,2283,1006,1428]
set_option maxHeartbeats 0 in
lemma Zky : Zc Zg ZdX := capStepP Zkx (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 89 (unW 0x590df17fdf0b4f4d01effbf590df17ddfeaf7b4f4d01effbf590df17fdffbf590df17ddfeaf7b4fbd01effbfc7f17ddfeaf02b4f4d01effbf2e1fc4f2e1fc4f754fb4fb4f54fc4fc4f0eaf096f36f54f00738fa9f7e1f22a9f10e0a9f0754fb4fb4f54fc4fc4f0eaf0ad01ef36f54f00738fa9f7e1f22a9f1 16))) (by decide +kernel)
def ZdY : List Zi := Zn Ze 256 7 (unB 58 0x29201808240c1d94010602090307538041808240c1d8301060209030764c041808240c1d920106020903074041a4408240c1d0e015702090307404215c08240c1d0108022e090307404200974240c1d010802340903074058808d0240c1d000e0221090307438580884240c1d 15)
def Zkz : List Nat := [2731,5339522,15581696,2283,5267712,3929,4079,747,1940,16,3476,2734]
set_option maxHeartbeats 0 in
lemma ZkA : Zc Zg ZdY := capStepP Zkz (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 34 (unW 0x717ddfb9fc11df2e1fe1f2e1fe1f20eb9f2414dfb9f6eebf590df7cf590df590df122b9dfdbfdd01ef121d01efcd01ef97ddf2 7))) (by decide +kernel)
def ZdZ : List Zi := Zn Ze 256 7 (unB 57 0x143f01020903074a278081048183b8c700408240c1dc250020412060e8a16080209030740140401048183b3c042008240c1d4402100412060ed50108020903074e008401048183aa0042008240c1d9002100412060e9c011a020903074e0b0301048183a28a01808240c1d 15)
def ZkB : List Nat := [3771,5339522,15581696,3929,40,15710914,2283,2734,3476,4079,747,3758]
set_option maxHeartbeats 0 in
lemma ZkC : Zc Zg ZdZ := capStepP ZkB (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 30 (unW 0x64f0270e0afb4f0afc4ff6ff6f0af36ff46dffd01efed01eff6f254f254f227b9f72027 5))) (by decide +kernel)
def Zea : List Zi := Zn Ze 256 7 (unB 55 0x51601081003074a14028e20060e94285818400c1d2808410080183a50e16021003074a020c4220060e8420088db00c1da2d8081020183a58b01020403074a03140408060e94380998100c1da050b01048183a0612802090307401c500412060e80392008240c1d 15)
def ZkD : List Nat := [3771,422,15581696,1881,2283,4014,8,15956354,13580674,1787,860,16]
set_option maxHeartbeats 0 in
lemma ZkE : Zc Zg Zea := capStepP ZkD (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 91 (unW 0x7eaf44fb5ddfe1f7422dfe1fcaf07f4ddfeb9df0caf23adf747f6da9f135ddfe1f5dfc8df07a9f1b9dffbfe1f432dff6f023adf23adfc5f448f5c9f48f54f54e7edfc9f48f47fe1f21d01efe1f27daf44f7590df276bf44f02f46df1d01ef007590df2f6f6bf44fdd01ef2756df1d01efb9f07c7f20e01ef6bf44f04f204f1d01ef 17))) (by decide +kernel)
def Zeb : List Zi := Zn Ze 256 7 (unB 55 0x50108023603074a032a046c060e80380408cc0c1d0008401198183a0011a0233030754020c0466060ef0041808cc0c1d0008b81158183a5010602a503074a1c0204bc060e94042009780c1d2808b812f0183a5140a011003074a14021020060e95380420400c1d 15)
def ZkF : List Nat := [648,12389090,2283,4079,12345600,15710914,1881,8,16,422,4,844]
set_option maxHeartbeats 0 in
lemma ZkG : Zc Zg Zeb := capStepP ZkF (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 71 (unW 0x5d01ef071b4f17cff6fdbf36f36f17cf0d01ef754fb4fb4feafc4feaf36f36feaf0d01ef70b4f7cfc4f36f04f7cf0d01ef738f36f736f10b4fb4f43cdff16dff6f55f136f6cedf1e01ef1b9f1b9f21355dfb9f00b9f138ff45df7422df36f7422df36f 13))) (by decide +kernel)
def Zec : List Zi := Zn Ze 256 7 (unB 55 0x501080f100b07420c045620160e8420083c242c1d0840118048e83a50e0221190307401c2c0446060ed02804088c0c1d5008401118183b6010802230307542c0c0446060e842080088c0c1d0830110918183aa0106029603074a020c054c060e94500408d80c1d 15)
def ZkH : List Nat := [747,15708672,8,15710914,3961,4079,422,1233,2161,13580674,2283,844]
set_option maxHeartbeats 0 in
lemma ZkI : Zc Zg Zec := capStepP ZkH (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 50 (unW 0x47f13adfab3be1f2e01ef13adf2e01ef6b2df2e01ef5ab6d1b9df494df4b0747fb4f1e1ff6fdbfdd01ef756dfcd01ef7422df7eafb4f07eb9df352dfcaff80001ffeaf074d01ef354dff56df70afb9fe1f27 11))) (by decide +kernel)
def Zed : List Zi := Zn Ze 256 7 (unB 54 0x1428045c083c1d50a1606020f0754042080083c1d5010602210f0740045c083cac1d50117020f1007403804083c241d00108020f090740045c083c241da0106020f090740380408c0241d001080230090740055808c0241da0106023009074420083cac2c1d 15)
def ZkJ : List Nat := [2283,15581696,1267,5267712,3961,2368512,3566,3251,487,2088,2084,2926]
set_option maxHeartbeats 0 in
lemma ZkK : Zc Zg Zed := capStepP ZkJ (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 108 (unW 0xdaf70f38f44f0b60df544fb5ddfeb9df452dfabab9b0070ffbf454df110714df47f36f68edf1105a9f0960df0e11b9df12e01ef12e01ef1b9df2e01ef1960df54f068edf036f2e01ef68edf2e01ef010714df68edf136f2e01ef68edf2e01ef1960df38f44fdafc80df0e11b9df104f104f1b9df2e01ef1c80df54f068edf036f04f68edf2e01ef010714dfdafdaf1b4df1b4df68edf104f04f68edf2e01ef1c80df38f44fdaf090001ff2e01ef 22))) (by decide +kernel)
def Zee : List Zi := Zn Ze 256 7 (unB 54 0x42100100c3035e310204030c0d4420102c0c3035108041d030c0d7804081030483510802040c120d7804081030943510802040c250d442008100cb0351080204035c0d40143858083c1d5140a01020f0754280420083c1d5220108020f0754580420083c1d 15)
def ZkL : List Nat := [3771,2088,15708672,3502,12389090,3191296,844,2283,1369,2734,3515,1267]
set_option maxHeartbeats 0 in
lemma ZkM : Zc Zg Zee := capStepP ZkL (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 62 (unW 0xd7f00afcaf96f10f26bf0e1f11e0f14df00f12df00f14df00171dff12df00173dfcbfcbfebfebf96f10b60dfe1f1b9df1b9df2d1f6f44f44f0e1f101495dfebf38f44f70f422df44f70f54f54fb60df490001ff0af44f 11))) (by decide +kernel)
def Zef : List Zi := Zn Ze 256 7 (unB 54 0x28041808106c3500e010204390d4004200810e435a01060204390d780408100d9035108020403640d44180a100d9035e011802040c0d4420600810303511a1802040c0d780408114030351080204500c0d44680811403035e01021e030c0d442008780c3035 15)
def ZkN : List Nat := [2283,15512064,5470626,3251,4014,3191296,487,2734,40,1916,16,4027]
set_option maxHeartbeats 0 in
lemma ZkO : Zc Zg Zef := capStepP ZkN (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 62 (unW 0x717ddf6cedf44f7e1febedfe80df04f0e1ff6f6bff6f2b9df00e1f48f76cedf36f0eb9dff6f6cedf03e01ef048f717ddf6cedf44fb9f6bf414df493dfc11dfb9f54f493df54f414df493dfc11dfb9f414dfe1f493df171df96f44fa9f0e0590001ff0e076bfcbf 13))) (by decide +kernel)
def Zeg : List Zi := Zn Ze 256 7 (unB 55 0x10802046f030d42340408de061ab8040811b80c350840102370186a1a702046e030d54020c0408861aa804180811a4350830c01020a86a106020450150d68020408062a1a842008100c5435718810201b686a1080204036d0d401c020408361a80042008106c35 15)
def ZkP : List Nat := [2731,5470626,2088,15512064,4079,3929,2368512,2283,2734,1916,680,487]
set_option maxHeartbeats 0 in
lemma ZkQ : Zc Zg Zeg := capStepP ZkP (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 46 (unW 0xeb9dfeb9df2dbf738f738fa9fc95df790dfc55df17edfc95df2c95dfd20df67ddf493df17edfb9f493df7e1febedfe70df04f0e1ff6fdbf2b9df00e1f48f76cedf36f0c4f6cedf0b4f048f 10))) (by decide +kernel)
def Zeh : List Zi := Zn Ze 256 7 (unB 55 0x147021004030d4002107408061aa80418e8100c35700811d020186a108023a04030d4302047408061ab8092410240c35a008102098186a108020413030d680204087a061a84200810f40c350842001420186a00102048c030d420c040952061a80040812a00c35 15)
def ZkR : List Nat := [2283,15512064,3251,3191296,4014,2921,12345600,2088,3444,2734,81,1265]
set_option maxHeartbeats 0 in
lemma ZkS : Zc Zg Zeh := capStepP ZkR (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 74 (unW 0xa9f07426df044f44f00b4f00738f426dfebedfe1fc16df7e1f220a9f12e0a9f0125e01ef21d01ef2ebedf26cedf2ebedf26cedfeb9df173dfc16df116bf16bf3b04f6bff6fc5f1f6f14e01ef1cbf2c16df44f426dfcbf0cfcbf0f6f4e01efb4f 13))) (by decide +kernel)
def Zei : List Zi := Zn Ze 256 7 (unB 57 0x108023404030d40b1011a020186a00380924100c351c62049208061a8108024904030d40d50124820186a28180924100c35a20c049208061a8106028d04030d4083011b020186a04180a08100c350002102008061a8a01061004030d47008108020186a04200840100c35 15)
def ZkT : List Nat := [3771,40,3191296,15512064,4079,2368512,2283,3412,3929,2734,2696,487]
set_option maxHeartbeats 0 in
lemma ZkU : Zc Zg Zei := capStepP ZkT (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 94 (unW 0xf56dff56df290df7cf290df290df04f12f6f2b9dfdbf493df290df171df5e01ef12a90df21d01ef6e01ef97ddf20bf44f1235ddf290df17fdf0b51df173df2290df17ddf7b51df171df2290df17fdf175df2290df17ddf7171dfa90df1cf17ddf02b51dff56df171df22e1fc95df44f2e1fc95df44f736f36f044fc4f0493df0b4f48f00738febedfe1f44f7e1f22044fa9f10e0 19))) (by decide +kernel)
def Zej : List Zi := Zn Ze 256 7 (unB 58 0x1c0042008100c351c011a0204030d470c41808100c350a51060204030d429c01808100c35ae01060204030d538041808100c358301060204030d6b4041808100c35ac01060204030d4041aac08100c350e01850204030d404221408100c350108022e04030d404200974100c35 15)
def ZkV : List Nat := [2731,15512064,3191296,2088,4079,3929,12345600,3964,2937,2283,1428,105]
set_option maxHeartbeats 0 in
lemma ZkW : Zc Zg Zej := capStepP ZkV (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 29 (unW 0x7eaffbf2e1f02e1f7cf10fb5ddf717ddffbf0717ddffbf2e1f2e1f27cfe1f0af20e0af 5))) (by decide +kernel)
def Zek : List Zi := Zn Ze 256 7 (unB 58 0x5028c408100c350097510204030d400394408100c35000e700204030d450fc0408100c351471010204030d58c700408100c359751010204030d428c42008100c350051080204030d5c4042008100c352201080204030d554042008100c351c01080204030d544042008100c35 15)
def ZkX : List Nat := [3771,15512064,3191296,2088,1369,4014,2283,5470626,2734,2731,860,3758]
set_option maxHeartbeats 0 in
lemma ZkY : Zc Zg Zek := capStepP ZkX (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 66 (unW 0x7277cf290df7276bf493df025e01ef1d01ef0077cf290df04f2f6f6bf493df025e01ef1d01efb9f07e1f1cf04f20e01ef6bf493df96f296f1d01efec02270e0af36fc11dfc4f493df0afb4f7e01effd01efec254f254f2cbf27 12))) (by decide +kernel)
def Zel : List Zi := Zn Ze 256 7 (unB 55 0xe01020f040d400210041e081a80045c083c10355008301078206a00e010230040d4002100460081a80055808c010355008301180206a108020f040b0d42100460083a1a80380408780c3500084010f0186a0011a021e030d54020c043c061af0041808780c35 15)
def ZkZ : List Nat := [3771,15512064,3191296,2088,4014,4091,12345600,16,2084,2372,2283,1265]
set_option maxHeartbeats 0 in
lemma Zla : Zc Zg Zel := capStepP ZkZ (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 86 (unW 0x960df3e1960df54fc4f054fb4f54f0101960df38f44fc80df1104f0e1c80df54fc4f054fb4f54f0101c80df38f44f7230df04f076bf44f0e0fbf1d01ef4e01ef07eaf0c11df44fc4f0eaf0b4f0fbffd01ef4e01ef070c11df44fc4f0096ffbf8e01ef4e01ef0717ddf44ffbf76bf44f44ffbf 15))) (by decide +kernel)
def Zem : List Zi := Zn Ze 256 7 (unB 54 0x4200810d4320011a0204350c8004209c102c32001082b040b0c8004201074309600e010204034a40042008100d29a01060204034a400418081031295010602041552543804081031495010802040c5254046808103149a01060204038e54500408100e61 15)
def Zlb : List Nat := [2283,15512064,4014,1884,3191296,487,4,8,12511841,81,4027,1265]
set_option maxHeartbeats 0 in
lemma Zlc : Zc Zg Zem := capStepP Zlb (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 86 (unW 0x3e01efb60001ff1cf672df0be01efb60001ff1cf03e01ef5672df63adf03e01ef3b672df63adf03e01ef560001ffbe01ef01b2dfe75df6b2df414df414df850dfc16df104f12b9dff6f6bff6f414df5112b9df11850df426df54f6cedf54ff6f850df54f2d00b4f54f6cedf00850df38f426df0e5cbff6f5f6f0e0ae01ef0426dfc55df0672df00990001ff38f426df9e01ef54f54f453df 19))) (by decide +kernel)
def Zen : List Zi := Zn Ze 256 7 (unB 56 0x38c50008100dc404210008100d28c4190008100d145821c808100d0050040811640e0004180810f5a6000418081164560004180810d456015404180810e60004180810f4e6003804081074e6000420081074e6000558081074e600045c08ac10320038040810d432 15)
def Zld : List Nat := [3771,2088,1948,4014,942,13448192,713,9990400,1884,2084,1369,12389090]
set_option maxHeartbeats 0 in
lemma Zle : Zc Zg Zen := capStepP Zld (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 76 (unW 0x6b9dfeb1df190df6b9df221190df171df15e01ef6b9df04fcaf148f35ddf18d01ef1b9ff6f44f6b9df190df2eb1df173df0afcafb5ddf0af5e01ef190dfeb1df2175dfcafb5ddf0afebf6b9dfeb9dfeb9df54f670001ff170001ff090001ff54fde01ef9e01ef9e01efc60001ff590001ffc55df1b2dfde01ef6b2dfde01ef6b2df6b2df1b2df0af1b2df6b2df1b4dfce01ef568edf1b2df13cdfb60001ffc90001ffe7edf01b2df 21))) (by decide +kernel)
def Zeo : List Zi := Zn Ze 256 7 (unB 53 0x117022b10048008415880205d438588008640d 3)
def Zlf : List Nat := [16,1787,4014,13448192,73,422,1753,10256640,2367744,2919,1940,985]
set_option maxHeartbeats 0 in
lemma Zlg : Zc Zg Zeo := capStepP Zlf (by decide +kernel) ZD (Zm 173 30 0 (Zb Zj 10 (unW 0xfe01ef50712dfee01ef090001ff63adfe39df4b54f 3))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZuS : List Zi := ((((Zhb ++ (Zhc ++ Zhd)) ++ ((Zhe ++ Zhf) ++ (Zhg ++ Zhh))) ++ ((Zhi ++ (Zhj ++ Zhk)) ++ ((ZdW ++ ZdX) ++ (ZdY ++ ZdZ)))) ++ (((Zea ++ (Zeb ++ Zec)) ++ ((Zed ++ Zee) ++ (Zef ++ Zeg))) ++ (((Zeh ++ Zei) ++ (Zej ++ Zek)) ++ ((Zel ++ Zem) ++ (Zen ++ Zeo)))))
set_option maxRecDepth 16384 in
lemma Zp : Zc Zg ZuS := (Za (Za (Za (Za ZoP (Za ZoR ZoT)) (Za (Za ZoV ZoX) (Za ZoZ Zpb))) (Za (Za Zpd (Za Zpf Zph)) (Za (Za Zkw Zky) (Za ZkA ZkC)))) (Za (Za (Za ZkE (Za ZkG ZkI)) (Za (Za ZkK ZkM) (Za ZkO ZkQ))) (Za (Za (Za ZkS ZkU) (Za ZkW ZkY)) (Za (Za Zla Zlc) (Za Zle Zlg)))))
def Zhl : List Zi := Zn Ze 256 8 (unB 62 0x2804180810240d6150106020413035854041808100c55610052201020403af4015080408100c990053f01020403265428040864100c9900a01020409032640140408104c0c9950a01020413032654280408102c0c9900501020403152654280408100c549950a010204030c2654280408100c4899 15)
def Zpi : List Nat := [747,2731,13580678,10381600,3559,648,1364,2283,422,1233,1881,13448192]
set_option maxHeartbeats 0 in
lemma Zpj : Zc Zg Zhl := capStepP Zpi (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 206 (unW 0x7c1f1bf7ba1f58fd721efc1f1bfbcfa1f03aca1f98fd721efc1fbcfa1f7bd5fb1f37ba1fd721efc721ef21fb122b2b11acf121114f31b1f0e32b36c2d4f33fb3432f77b7b47b3538cfb1f7b3321e325d33fb3432f53e3f47b2cf6c6cb1facac3321e353529bd0f32fac9cf27527b7c5ffb2a2fe3fb1f3e2fbececacfa2fb721efeca721ef2ec322ec240fb1fd0facacc9f270001ff1eec5521ef5521efececa721ef2ac5521efbd8e6df2d9f5521effb10f10f32f510f7b10f9721efb1f45d5f2d5f10f3b1f2b1f216f7ab2e10f6521ef6521ef10f9721efd5fb1f6521efac7001efd5fb1f32f5521ef7b56c9cf347fb1fc2f 31))) (by decide +kernel)
def Zhm : List Zi := Zn Ze 256 8 (unB 62 0x4200810240e6500516080204033240bc042008100cc950108720204033254042008b8100cc95160602210403324004200810240cc95010802040b033254042008100c30c95011a0204030c324028041808100d810000106020403606804180810240ec10051401020403584014042008100d61 15)
def Zpk : List Nat := [3771,2088,12389090,1688,15708672,4014,324,2734,2283,1881,12511841,2291]
set_option maxHeartbeats 0 in
lemma Zpl : Zc Zg Zhm := capStepP Zpk (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 238 (unW 0x27b7b20d7bfbaf7df5821ef2f49dffb0fbacd0ffb0061fcc7b2fb2a1fa1ffb40fdf0bcf4821ef20d14fbb5cace9f209fcc47fcc3821ef74ffb2fb240fdf2bcf1821ef20d14fbbace9f2361fcc2a1fbcf14f14fd42df2afa1fbcf14f14fe7fa1f94f22bcf14f5c122bcf1821ef20d14ffb2fbace9fbb061fcc22a1fbcf8e8df0a1fbcfbb2bff3f0a1fbcfbb53ff3f03b1e3b1fbd0821ef4321f341f41f17b7b40e7bc2f35c5cabf3fb6fd0f133bb5cfdf32f1af3131090001ff32b017b7b09f137b17b013130e0d0f0109f0e1bb313132f1137bd41f7b7b5ca1fa1f3fb3432f71bf7b7b47bbb3f3fe9f31b1e3fb3a1fa1ffb332f07b7b00d7bbbace9f331b0e3 32))) (by decide +kernel)
def Zhn : List Zi := Zn Ze 256 8 (unB 61 0x50e0102041b1f402808401020d8fb4380408100c307da0210040806183ed011a0204030c1f4028081020981cd34280408104c0e6905402100408067c82f01080204033e40000840102019f20041a3c08100cf90020c045c08067c80106026704033e40083010205819f20041808100c30f9 15)
def Zpm : List Nat := [3251,12345600,16,4079,2283,3508,844,1267,713,8,2921,2734]
set_option maxHeartbeats 0 in
lemma Zpn : Zc Zg Zhn := capStepP Zpm (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 307 (unW 0xbbbb0bbbb047dc2f47b7b00e7b005f1bf0bb6cc1f66f32f58f58f06721eff821eff821ef0041f6721ef0d721efd721ef0bbbb4bb046f7b7b07b1bf7bf1bf0bb46f32fe821efe821ef00921ef041f2af0d821efd821ef0bb7b7b05fbb5c07fd5f4c1f32f58ff821efd721efc721ef7b7bfbb2bfd5f32fe821efd821efd821ef7b05fbb07fd5f32fe821efd821efd821efbbbb2b21facf1c821ef05fa821efc2f2ad1ad12c2f2c2f1bb2b41fc9f1ec61f2bb821efec6cadbbbbbda821efc2fad2c2f21f5c61f0e2c0f3568fc0fbcf9821ef20d0d30b1fe9f230dbb2e23568f220d308821ef61f0721ef57f0e268f2e20d2051e20e3f001e247f3220bb311c0f2c0f2021f52b240fdf40fdf0e102b1af2dfe621ef1bb10821ef52b10e20e1212be7fe7f00e12bb121f52b10e20e1212b8cfdf8cfdf00e157f121f52b0d0d05f7821ef110e2112b41f01015cfdf40fdf12bba3fb6f52b2b5c5c53f06821ef030e2290001ff1e012b0bb13 46))) (by decide +kernel)
def Zho : List Zi := Zn Ze 256 8 (unB 62 0x1470041808100c7d00e01240204031f4004209008100c7d00e01020409031f4004200810240c7da0106020409031f54041808104c0c7d0050e01040b031f40140420102c0c7d0050117040b031f54280418102c0c7d50e0102040b031f54042008102c0c7d5011702040b031f54041808100c547d 15)
def Zpo : List Nat := [2731,422,15581696,10248450,4079,2283,15694210,1267,8,16,1364,3961]
set_option maxHeartbeats 0 in
lemma Zpp : Zc Zg Zho := capStepP Zpo (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 168 (unW 0x47d7d14f58f040e7d410e5df14f032f016cc1f32f1b058f58f02b1b100401f014f32f00ac32f1be821efe821ef0cc1b0e070e7d180df0e5df14f01016cc1f01b01b1058f58f00701f14f00ac01b1b008621ef8621ef00794fad58fad41ac58f18fadf10e4df8e6df0e10e7d16cc1ffbddf102b0098f98f007fbbdf08e8df001facfbbdf002921ef02af2af0018fadf18e6df0e4df101ffbddf102b02af2af00ad794f98f7144058f98f0e821ef2af008621ef1921ef432f58f 24))) (by decide +kernel)
def Zhp : List Zi := Zn Ze 256 8 (unB 62 0x4190008100ca50010602040b03294000041808106ca5001060204030c294038040810240dcd0010802040903736804180810240dcd0050e010204871f4014042008121c7d0050e010286031f401404200a180c7d0050e012004031f4014042080100c7d0050e9b0204031f5488041808100c7d 15)
def Zpq : List Nat := [3771,2088,4014,12389090,908,324,15581696,2734,2283,81,10381600,2407]
set_option maxHeartbeats 0 in
lemma Zpr : Zc Zg Zhp := capStepP Zpq (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 363 (unW 0x11c0f1c0f1021f2b3af3af42b0d8521ef8521ef1141f41f2b103af2b0e121f2b3af3af3b2b0d41f41f0d05f7821ef0e1ccf0113af2bd0f41f01012b141f8521ef11500c2f44502b00d2e041f41f2b0c0f1e066f5e02b3e05b6fa8f2b0d41f41f2b5cac53f06821ef0f3fb2ff3f1ccf0990001ff0012b01077dc2ff80df7b0d041f41f1bb001e5f66fd0fbb0141f00746f0d0d41f41f0070ac46fd0fbb041f00794f46f41f41f5ca1fa1fbbfb0047dc2f4014f005f1bf0bb0e5f66f8921ef8921ef0e0c95dfc721ef00fba1fa1ffb4046f014f1bf7bf1bf0bbacac046fe821efe821ef07921efc93dfd821ef00a1fa1fbbfb0047dc2f40014f005f1bf0bbe5f66facfacf0e0cd5df98f5921ef0fba1fa1ffb4046f014f01bf1bf07bf1bf0bbac46facfacf00dcd3df2af3921ef0a1fa1fbbfb117dc2f1114f105f6921ef1bbe5f66f02b3af21f21f0cd5df98f5921ef3af3af0fba1fa1ffb4046fc0f0014f4921ef7bf4921ef0bbac46f0cc68fcd3df2af3921efcccc0bbfb0e047dc2f4014f005f1bf0bbe5f66f1621ef1621ef00d97df40e0a1f4c2f194f46f14f14f1bf8e3df05f05f 53))) (by decide +kernel)
def Zhq : List Zi := Zn Ze 256 8 (unB 61 0x501080204030c3740083010481861bb428041808100ec5000020c040806d08050e01020403744028084010201ba20140418081031d10001c0204080652800010802040329405008301020194a1f4041808100ca501c022204080652801081102040329407009201020194a004209008100ca5 15)
def Zps : List Nat := [2407,15512064,2283,4079,2404,1168,4091,8,2368512,10381600,3251,942]
set_option maxHeartbeats 0 in
lemma Zpt : Zc Zg Zhq := capStepP Zps (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 386 (unW 0xadab2a21ef2bf1a21efd5f1a21ef50a21ef2b20ddf20ddf2d2bfb7dadad2b5c5c53f06821ef02d11fa2f011f0e02b7db3f58fd2f00ad7adbde9ff921efe9f5c5c5e6df0921ef50142b1502b01141f0102b1e7f01c3f0e02b55f2b0e01e102b10116c10bbfb0ad1ad40e66f4001d5f6cc3fe7fc1f07f4e921ef0e010fbfb4f34df0ad400d5f6ce7f42bf4d921ef1e0fbbb407fad0ad7001ef07ff021eff021ef407f041f07f0d5f6ce7fc3fc3f6006c921efc921ef0ccf42b442b2b1af10111af102b10ccf0c1f102b970001ff01109b112b10116c10ccf0e4cc404070cc42f040ccf001f970001ff009b040cc40e06c00ccf4404b1fbd0821ef4421f041f41f1441f21f05c5ce3fb1fc3fb6f10480df21f6c1051017d7d780df480df2b5d2b0e141f2b10c3f2b1fb2b12bb921ef6c0401af1040e7d40e5df14f005f7821ef1c1f05007d7b0017b6c4040401f14fa921ef7bf9921ef00c90001ff0001f7b007b6c0111af1170e2b102b2b1e12bc1f06c6c12b12b6c70407cc0cccc280df00cc06c6c001fcc6c 49))) (by decide +kernel)
def Zhr : List Zi := Zn Ze 256 8 (unB 62 0x42008240c1d11a01060209030744540418084c0c1d1150e01020b030744540420082c0c1d1150117020b0307444000041808100d2d001060204030c4b4014380408100cdd0050108020403374014046808100cdd50a0106020403375470041808100cdd00001060209033754380408100c30dd 15)
def Zpu : List Nat := [2283,15708672,3251,4014,12389090,2367744,2407,4091,81,8,422,1948]
set_option maxHeartbeats 0 in
lemma Zpv : Zc Zg Zhr := capStepP Zpu (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 261 (unW 0x7ccfbfbcc5c5c001f00dccd2f814df4a21ef0d9f231f231f0cc970001ffcc0c20df007bd5c814dfab0150001ff31f21fe20df83f5cc15dfec31fed0001ffcc6b6d0c15dfec31fd20001ff5cc0ccc15dfd7f31fcc05cc0c15dfec31f191df9b012d15d001101041f106c1c3f006c0e06c1e1010116c105b6f20ddf20ddf2d7d41f5c5c00f3f2df3f142f011f0017d010fb07330df5003cddf6b03a21ef07e5f5c085f01a21ef01b01b6b6c1b0fbfb7001f5006b7fbbdf2a21ef005c5c001f85f01a21ef061fcc1b06b6c1b0fb705006b1a21ef2a21ef65c5c02cbdf61a21ef01b1b6b0a3df1b0794f53a21ef7cfdf5c85f21f6cfb7e5fe3f1a21efbbfdf5c5c1a21efe7f9b002d230df5d00fb4e05c05c8e07b0e0d2f0d0fd0f0e001f8a0001ff1a21ef7e5f1a21ef1b1b 38))) (by decide +kernel)
def Zhs : List Zi := Zn Ze 256 8 (unB 62 0x380408240c1ced00108020903073b68041808240c1ced50106021303073b401438042c0c1ced00501080b03073b4014045c2c0c1ced50a01060b03073b543804082c0c1ced50108020b03073b54045c082c0c1ced00e010204030d7540042008100c35d5a01060204030d7540380408240c1d11 15)
def Zpw : List Nat := [3771,2088,4014,422,15708672,4091,324,1267,3961,2283,81,15956354]
set_option maxHeartbeats 0 in
lemma Zpx : Zc Zg Zhs := capStepP Zpw (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 250 (unW 0x70e7dc90df01e5f7d00cd5df7a21ef1d0f2200b2fc90df020e0701f0ac01f0dcd3df6a21ef0d0f42f5d020e0794fad5c4e7df5a0001ff2ad198fec64feca1f0e10e7d1e5f110198fd0f02b02b02b12ba1f7001fac000d2afd0f0cc0cc40f0a1f1101f110d2afd0f02b02b02b12bad794f5c710bf098fec40f3b02afd7f3b002afecd31df40f70e2b990df41f7b0d7b7b07b41f7e5f5c02bd0f7b17b043fbf3df5a21ef131f231f0f7f990df02faf0d0f0d0f7b27b7cc0d7b7b0d7b41f5cac001fd0f7b07b61f43fbf3df5a21ef0d9f231f231f0970001ff0d0f0d0f7b27b7bd7b41f7b5c7bbf3dfab0012df31fd0f7b70e2bb90df07e5f5c02b17b07b814df4a21ef131f231f0f7fb90df02861df0130df00 35))) (by decide +kernel)
def Zht : List Zi := Zn Ze 256 8 (unB 62 0x42008240c941da0106020903250740041808740c941d0010602090c250740140418083cb01d501080204032c0740041808240cb01d50108020b032c0740041808240d701da01060204030db268041808240c1e2150106021303078840380408100c35d9001080204030d7668041808100c35d9 15)
def Zpy : List Nat := [2088,5267712,15708672,4014,2731,12389090,3961,2283,81,388,2734,1233]
set_option maxHeartbeats 0 in
lemma Zpz : Zc Zg Zht := capStepP Zpy (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 260 (unW 0xb80dfd521efbbbbb80dfbb3bb80df5d19f03621efc0f0c0f22b80df46f046fa8fd2f01b1b0b80dfbdbb1bbbb11f0a21ef19f01f3fc2f1b12b9b2bd521efbb206df206df1bbc3f2b2d2b19f13621efbbfbfbc0ffb1011bb18efdf1bd2f11b1b150a21ef52bd521efbb206dfbbbb2b52bf3fc3fc3f11f19f03621efbbacacc0fac07f08a21ef0e02bd2f1b01b1b0fba1fa1fbb12b2b52b109f2b11bffdf1f3f170f00e185f07f32f1b1a1f47ff3f1b1ab2bfbbbbbf3f1f3f0e21121d2f1b1b1a1f3bf3f1b12e0df2bfbbbbbf3f1f3f0e211d2f1b1b17bd41f112df2c2f41f7bd5a0001ff2c2fd2fa1fbd083fc2facecb41dfecc2f6b77dc2fa90df01e5f66f00af2dfe621ef143fad2200b2fa90df020200746f0ac46ffbaf4df0721ef043fad42f5d020200794f46f41fe621ef112df2 38))) (by decide +kernel)
def Zhu : List Zi := Zn Ze 256 8 (unB 62 0x4180824740c301d106020954030c07401438040864481d005010802191207542804180864481d00501060210120740380408240c481d00108020903120768041808240c481d50108020b031207543804081030481d5010802040c1207400418082430481d50106020b0c120740380408240c941d 15)
def ZpA : List Nat := [2283,15581696,422,4014,5267712,15694210,1267,8,4,3771,16,4079]
set_option maxHeartbeats 0 in
lemma ZpB : Zc Zg Zhu := capStepP ZpA (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 223 (unW 0x73fb521ef65f53fb30001ff067fb521ef01b3f1b1bd5f0cb0001ffd5f63f1b4a21ef1712cf112d115c085f85f185f185f6b17cccc2cf079be3f005cac085f85f05e6df85f85fcc6b0ad7bd3b55cab3df21fadab87adfab9b052cfc3fc3f505cac3e085f85f00d85f085f6b0810df1151211201217b17bb3f1bd2f11810dfcccc810dfb2f0022810df0a8f200d7b7bccb3f1bd2f00810dfbdad11f017bb3f2d00cc06bb3fcc7b571f8b3df001b52d8b3df001b1b55adc3fc3f11fd5f0d5f5cac2e07b7bb3f1bd2f1b003b83f8b3df0a3df1e0b3f7bb80df1206dfd521ef11ab0001ff19f13621ef2112017b17bb3f1bd2f11b1b1 31))) (by decide +kernel)
def Zep : List Zi := Zn Ze 256 8 (unB 63 0x1c01060209030c076c020c041206180e84188008240c301d700810204818603a108020409030c07423404081206180e940418084c0c301d002808405818603a50a01060b030c074a1c02041606180e940420082c0c301d2808b8105818603a5011a020b030c074a0210081606180e841808242c0c301d 15)
def Zlh : List Nat := [1787,10256640,8,2368512,4079,15694210,2731,422,3248,487,2283,4]
set_option maxHeartbeats 0 in
lemma Zli : Zc Zg Zep := capStepP Zlh (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 114 (unW 0x65fac9a21efef0001ff0d300001ff7dac111fcf0001ff28d7df427df10dc0f64f053f150dfcd5df63fa3f4af2c1f01f821ef1bd4fb2f0560001ff1b11f011f1bad83facec4b6bb3ffba40dfd7f01fd7facacd40001ffdbbdfcc68fcc0b8b0001ff0bccd7f6b970001ffcc0a40df94f53fbd68f4b41fa40df6b71f53f0b40fc1f0b6bfaf0b0b6bd7f53f0cf40f17f83fd7f83f53f0b0b6b64f670001ff0cc01b6c0001ff65f53f029f0141f 22))) (by decide +kernel)
def Zer : List Zi := Zn Ze 256 8 (unB 62 0x140418083c2c301d50e0102042d0c075404200810b4301d5011a02042d0c074004180824b4301d50106020b2d0c0754380408780c301d50108021e030c0740041808cc0c301d501082004030c0754385808100c301d00e010209030c0740042008240c301d0011a0209030c0768041808240c301d 15)
def Zlj : List Nat := [1787,8,10256640,15694210,2368512,4079,2731,487,2283,2084,422,1753]
set_option maxHeartbeats 0 in
lemma Zlk : Zc Zg Zer := capStepP Zlj (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 179 (unW 0x5270001ff53ff80001ff70f01b3f5d4bc5f6b0a3df6c06c1baa21ef3babac6b06c1b2dac6b00a3df1b55acb1facac0e0e7f6cc3fc3f56c06c63f1bd2f6c03b83fac6b0a3df06c1b571f6b7c1f63ff821efab0b6b63f56f0dfacac002d1891df011f00132f32fd2f010c0f5d7f6b0cc1b7dd60001ff71f0621ef2c1f00621ef1621efaa21ef1f821ef65fa3fa3f65facc1f0a0001ff370001ff2265f65fa3fc1f2c1f014af63f1bd2f64f1065f01ffbc60001ffacac0a0001ff6e0df571df20d60001ff0da8f63f1bd2f050001ff6a0001ff065f830dfacac310001ff11f8f0001ff2011f63f1bd2f050001ffdf0001ff065f94fadacb1f241f63f 32))) (by decide +kernel)
def Zes : List Zi := Zn Ze 256 8 (unB 61 0x10602091b07402808301058d83a00004180824e41da1c02040806980ed01080204034c0740083010481a603a4188008240d301da020c041606980ed0e011802040c07680840c01020603b40468600810301d0020c4e0408180e801061802090c074028083011c0603b4041860082c301d 15)
def Zll : List Nat := [2283,12389058,15708672,4014,3251,2367744,1884,81,73,4027,2734,1428]
set_option maxHeartbeats 0 in
lemma Zlm : Zc Zg Zes := capStepP Zll (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 251 (unW 0x3b00c2fabe70df42f00fb0e0bb0e0c0f06c0e066f0e0bb4e0d2f01b00fbbbab87adfab9b056b06b483f83f56bbbc0f6c1e06b00d1b01b6b1b3b00c2fabe80df3b00d521ef0e0bb0e0c0f06c0e066f0e0bb4e0d2f01b0056dbba1f6be5f06b1b1babccbb6bcc06bcc1b1b521f220001fffbbb5c5ca1f0bb1bb0e0001ff221e01d2fc15df1b11b1b10c0fcc1bbcd5df63f1b1bcc83fbb006bc15df1b9ba1f5c9b4a6f01b9b09f9b9b4af01b1b9b09f9b4af01b555f6b483f6b6b3b006b8cff3f6c56c2cf0e06b0e1b01b1b055c5c09f5ca1f42ffbbbe3f00f3f6c56c00d2f1b0fbbb53bab005c5c6b2cff3f6c9b6c1e00d1b1b6b1b0ab09f3d0001ff83f0c15df 32))) (by decide +kernel)
def Zet : List Zi := Zn Ze 256 8 (unB 63 0x5140102040315074a02100408062a0ea8041808240c541d000830104818a83a1060204090315074a020c0426062a0e940418082c0c541d2870b010201a683a501080204034d076c020c0412069a0e80041808240d341d28083010581a683a0050e0102041b07400a02100408360e9428041808106c1d 15)
def Zln : List Nat := [1787,15581696,15694210,2283,2368512,422,4014,8,2731,1881,1884,4079]
set_option maxHeartbeats 0 in
lemma Zlo : Zc Zg Zet := capStepP Zln (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 182 (unW 0xbd510f6b76b1bab6b206b1b5bdad2621ef263fa3f2be3f2621ef11f3b11ff30df0e211f020017b7b63f1bd2f9b1011f2011bad83fba21efec4b6bb3f83f4b40f2b4b6bb3f7b7d56dffedf0621ef00621ef1621efab6b31f06b8621ef57d2621ef31f4eedfb90df2b130001ff2621ef0010231f231f0550001ff11f027b7bb3f58fd2f12083f031f2bbf0001ff6bb3f7b02b70e2bd70df6ba2f006b76bd70df406b2ba6f2b6c06b1b1b01b02b1b2bfb7001f6b9b006b46b76b9ba6f0ac06b1b1b061f1b1b0ad794f56b3b47e0001ff1b1b 27))) (by decide +kernel)
def Zeu : List Zi := Zn Ze 256 8 (unB 61 0x5010204650307680830102480183a014040811fc0c1da02100408a8060ed011a0204540307400830104aa0183b438040811140c1da021004088a060ed017e0204450307400830104a28183a01404182d140c1da020c04168a060ed0a010602044307680830c01020a83b404180810b4541d 15)
def Zlp : List Nat := [487,5267712,2283,4079,15694210,12345600,16,3251,1267,8,1881,942]
set_option maxHeartbeats 0 in
lemma Zlq : Zc Zg Zeu := capStepP Zlp (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 190 (unW 0x12b2b16bb20001ff116b4b116b11b1f481df6b6b2cfb1fa40001ff0b106b1aa21efaa21ef1d721ef57f57f1bd54bb1f26b6b5c5c0921ef6721ef5ccc6b5006bc9f6b720001ffad0001ff06b6b06b0ea21ef1921ef61f4a21ef5c0f6babc0f6b0a3df0a3df12b3b1c0f2c0f201021c3f101da21efd2f4a21ef7d54b12c1f6b6bf821ef6721ef3bab6b6b2af3be3f6b6b1921ef57dd30001ff14c0001ff0e23b001c3f000d141fd2f141f41f041f117d187adf2bab2b6b16bc3f12b10dca21ef41f41f141f3b83f40f6b041f41fad7bd56b3b45c0921ef0921ef555c50a3df05c57f1f0001ff5c790df6b0a3df04a21ef 30))) (by decide +kernel)
def Zev : List Zi := Zn Ze 256 8 (unB 62 0x380408242c0c1d0010802090b030740045c08242c0c1da010602090b030744200810242c0c1d00e0102091d03074004200824740c1d0015602091d03076804180824740c1d1080204091d03074014041809a80c1d00e0102092d03074004200824b40c1da010602092d0307540420082cb40c1d 15)
def Zlr : List Nat := [2283,5267712,15581696,12389058,4079,841,3251,8,16,3961,422,2734]
set_option maxHeartbeats 0 in
lemma Zls : Zc Zg Zev := capStepP Zlr (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 273 (unW 0x29f2b1fb11220e122121c1f2bdb0001ff1011b11b1b3f1b17b1b129ffbfb0771df2267f3f0df64f9a1df03e0df0d1b0b3f1bd7f7b1b150df129f2bfbfb11221c3f2b51010d1b1b3f1b10e3df1b129fbd225c5b3f7b001b1b67f2b11fb11220e1221c1f2b1ab0001ff1017b17b1b3f1b11b1b167ffbfb0671df264f8e0dfb2f8a1df02e0df0d7b0b3f1bd7f1b1bd80df167f2bfbfb112c3f2b151017b7b1b3f1b11b1b167fbd225cdf0001ffb3f1b001b1bfb152b6b16b283f83f16bc3f2126bacfacf17b7b14f1b6b490df2b1fb12a2f490df11c1f2c1f1dcf21c1ff40001ff11b11b63f1bd2f1490dffbfb0b1f2b1f242f490df00dcf20490dfd40001ff0e9f1b63f1bd2f0490dfbd1090001ffb1f26f0a21ef270001ff0a21ef63fb1fa2fdcf6b6bcc0001ff01b32f 38))) (by decide +kernel)
def Zew : List Zi := Zn Ze 256 8 (unB 61 0x5010820020b0307680832b81058183b4041808d02c0c1d00a020c4216060ed010602210b030768700810c858183b4042008642c0c1da022e043216060e8010602230b0307687008107858183b40420083c2c0c1da022e041e16060e80106022b0b030768083012f058183b4041808402c0c1d 15)
def Zlt : List Nat := [747,8,12120576,2368512,3961,15710914,4079,422,2283,1364,4,1233]
set_option maxHeartbeats 0 in
lemma Zlu : Zc Zg Zew := capStepP Zlt (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 141 (unW 0xc0fef0001ff1b31f83f0b3f5d5f40f83f6b10b3f1b48adf48adffb5d1670dfc70df2d9b7d194ffa21ef17d20ddf20ddf17d6b6b17d07f166f7dacfacf1c0f11ca21effb2d2d100001ff0040f6b83f27b1dfb3f0e174b01b3b2d01b101b15fb11220df01e101011b3f1b1e170f4bc1f1b3f53b0001ffa90001ff230001ffb3f11b3f1d10001fffb11591df01e16cc3fdf0df1010111b1b0e131f0e0001ff10b3fc15df131df40f17f53f10b3f 22))) (by decide +kernel)
def Zex : List Zi := Zn Ze 256 8 (unB 61 0x5410117020b03076850b0301058183a014a018082c0c1d05e020c0416060ed1c0106020b0307694008301058183b5200418082c0c1da1c02220416060ed010811020b03076808b8881058183a0041890082c0c1da1c02300416060ed010818020b03076808b8c01058183a004189c082c0c1d 15)
def Zlv : List Nat := [487,15581696,2283,5267712,4079,1881,15956354,16,1267,2731,8,4]
set_option maxHeartbeats 0 in
lemma Zlw : Zc Zg Zex := capStepP Zlv (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 140 (unW 0xbb174f0b3f0770df631df27f0001ff4eedfad73f5cbdf670001ff3bbd00bfabbb1e0acfacf00d98f098fad15cfdfc5f121bb01040fdf40fdf10d1b11bbb40f171f4bb3f40f51bd20bf0b3f31fdcf274f0b3f11714750001ff01b1baa0001ff501b2af10550001ff01b2af1ad51e1bb0100db3f1b11b11b113af453f0b3fbb0001ff540001ff0b3f153f0b3f1adcb0001ffdbddf0e1c3f2cfbb2d0001ff0100d1b1b11b11b1 21))) (by decide +kernel)
def Zey : List Zi := Zn Ze 256 8 (unB 61 0x50108023803076850083011c0183a000041808d40c1d00a1c022216060e8050108110b0307402808b88858183b4280418442c0c1d00a1c2c0416060ed140a01020b0307685008401058183b4a80420082c0c1da4402100416060ed410108020b030768b008401058183b428045c082c0c1d 15)
def Zlx : List Nat := [747,5267712,15708672,8,15956354,3961,4079,2283,16,2731,422,4]
set_option maxHeartbeats 0 in
lemma Zly : Zc Zg Zey := capStepP Zlx (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 185 (unW 0xfbfb950dfcccc1c0001ff002950df46f40f2cf950df2bf040001ff7c0b0e00d1b46f1b1b0950dfbd4a0001ff12a50001ff7001ef4b3b01ab13c0001ff00110166f0101c3f0e0c60001ff0e01e17b07b166f01b1d0f100fb2e10e7d1c1f007f166f105f111bfbddffbfb7cccc0cc7001fac5002bf046f0a921ef01bfbbdffbfb0e101f02bf146f105f11bfbddf721f1bd94fb50001ff7001effb1e60df770df42f1431df0e1221c1f5101770df0e1d17dfbd2540fda3df2ff0001ff200001ffccccc0f040fcccceccb1df64f74f4af74fac0fbfb770df831df2540fbd2ab1df 28))) (by decide +kernel)
def Zez : List Zi := Zn Ze 256 8 (unB 62 0x15080418084c0c1d53f01060213030754041844084c0c1d50106180213030754041808644c0c1d50106029c13030754500408104c0c1d50108020413030768041808244c0c1d0010602091303076804180824f40c1d0010602093d03074014042009dc0c1d0050106026b03074014380408e00c1d 15)
def Zlz : List Nat := [2283,15708672,5267712,12389090,4079,2921,3251,8,16,4091,4,422]
set_option maxHeartbeats 0 in
lemma ZlA : Zc Zg Zez := capStepP Zlz (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 162 (unW 0x1bd083f21f73f21f174f83f183f1c40001ff1b183f6b153f0d0f175cd0f1c9fba21efd0f5ec2ab25bd2221f5c21f15fb10e2112121c3f011b1b11d0f5bd2221f5c7b1f7f1b21ef110e21121c3f1017b7b11d0ffbfba10dfcc6b06b26ba10df6ba60001ff01f26b061f7b6b1bfb156b16b283f83f16b6b1c3f26b17b7b6bd0ffb1950df16b1c0001ff116b16b2216b12cfc1f7d0001ff0b106b11b11b7b1b6b1b1 21))) (by decide +kernel)
def ZeA : List Zi := Zn Ze 256 8 (unB 63 0x140a010204090307540210040812060ed804200810240c1d50b030102048183bc01060204090307421040040812060e8418088410240c1d2850083012d0183a0051401021303074a2814020426060e80140420084c0c1d285008401098183a0050178021303074a1402f00426060e94285818084c0c1d 15)
def ZlB : List Nat := [3771,12389090,15581696,8,5267712,4079,1881,2283,16,4091,3758,2728]
set_option maxHeartbeats 0 in
lemma ZlC : Zc Zg ZeA := capStepP ZlB (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 140 (unW 0x7525c1b20a8f25c1b701f20fbfb5cb921ef07025cb921ef22b2b01a3f5c1bc0f29f02af1b501f02c0f7d102fb098f258f556b122621efecfbecccec6bec6b22ec6b40fbbecb1f0a21efc9f6becec51b6b25cfbfbeccc6bec6b26b6becec6b40fbbac7c06bec61f1b6bec26b5cfb112bec2b83f183f283f1bb2bc9f83f11b1b83fec25cabc41df20621ef5cb921ef 18))) (by decide +kernel)
def ZeB : List Zi := Zn Ze 256 8 (unB 63 0x106570209030740020c045c12060e8004180974240c1d00083011a048183b60106022109030740020c044212060e8038040864240c1d00084010c848183aa01060219090307401c02048c12060e8004200918240c1d500830123048183a00106021009030740020c047412060e8038580810240c1d 15)
def ZlD : List Nat := [2283,15708672,3251,12389090,4014,2367744,16,2088,1916,2734,1428,1267]
set_option maxHeartbeats 0 in
lemma ZlE : Zc Zg ZeB := capStepP ZlD (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 355 (unW 0xa8fb2f231f231f021f3af3af501074f6c00bb100d2f1b10821ef3af3af510e20e12174f6c01bb112d2fd0f10821ef3af3af510e20e1d521efd521ef2174f6c01d521ef112d2fd0fe5fa3f3421ef94f0a21eff3f5f3ff30dff3f0e23b0c0f0174f5c20bbc0f10d2fd0fab0a21ef0a21ef02d521ef5c5dc90df590df94f0a21ef2d9b7d002d0e255f0c0f1d521efd521ef0274f6c66f011fbbc0f120d2fd0f721fecf27022002dbb07e5f5c0bb1bb1b01b00d0fd0f1768f022709ba6f0cc74f5c5ccc0ccbb0bbe9fcc1bcc00d0fd0f07bd68f09b221fa2f5c21fbb21fd0f721fecf27022002dd5f07e5f5c019f13621ef7b0200d0fd0f1768f022709b8cf0cc74f5c5ccc0cc19f03621ef0dcc200d0fd0f07bd68f0b2f221fe3f5c21f19fd0fabab9b0960001ff0cf0e29b0e0174f5c5c2e0bb0bb0d1b01b100d0fd0f0abab9b0560001ffc90001ff0e250e0174f5c5c2e019f03621ef01b1b100d0fd0f007f41df210e201bb26ce5f5c01bb012aa21ef 46))) (by decide +kernel)
def ZeC : List Zi := Zn Ze 256 8 (unB 62 0x70041808240c1d0280106020903074120041808240c1d00e0111020903074004204408240c1da01061102090307403804f008240c1d001083c02090307680418f008240c1d00e0118020903074004206008240c1da010618020903074038048008240c1d0010820020903076804188008240c1d 15)
def ZlF : List Nat := [2283,5267712,12120576,487,4079,15694210,2088,2731,1787,1428,16,2921]
set_option maxHeartbeats 0 in
lemma ZlG : Zc Zg ZeC := capStepP ZlF (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 332 (unW 0x2b2f20a3ff3f22b2b02b2ba3f5d0bbbb1a3f2b211f9a21efbb10670001ff2b63f1bd2fd0f2a6f20090001ffc90df0027d7dc90dfe3f7d7dc90dffaf020021f1e0bb20e021fb3f58fd2fd0f31f31f2089fb90df074f290001ff2b2bd60001ffe3f74fad0001ff02074f2074f4b21efbb2074f0b3f58fd2fe9f27022070e7d180df01c1f0500bb7b00163f1bd2f1b702280f01ffb0ac0500bba921ef0063f1bd2f1b702294fadb2f63f27022070e7df80df206dfd521ef0f36dfb521ef1c1f0500bb7b020163f1bd2fd0f702280f01fd521ef7f34df3b21ef0ac0500bb0d20063f1bd2fd0f702294fb521ef748df940001ff63f2a50df0220a50df66fecf00eb0001ff01c1f340001ff0bb7b01063f1bd2fd0f0a50df02280ffb0eb0001ff00a50df340001ff0bb0d0063f1bd2fd0f0a50df022bdad3a0001ff3bf63f2150df1221150df2b21f11211c1f1510001ff2bbb7b1163f1bd2f1b150dfce0001ffc0f2c0f280f68ffb267f0ac0f7f8c0001ffbb2b21ef063f1bd2f1b150df122bd68fad63f 49))) (by decide +kernel)
def ZeD : List Zi := Zn Ze 256 8 (unB 65 0x140a01020903074005008401048183a00a8042008240c1d00be02100412060e8041010802090307400b008401048183a0028581808240c1d0000500c0412060e804f0106020903076105008301048183be428041808240c1d7e14020c0412060ecf0a0106020903074011008301048183a0154041808240c1d 15)
def ZlH : List Nat := [3251,15708672,2283,5339522,3929,5267712,4079,2088,747,2734,2731,81]
set_option maxHeartbeats 0 in
lemma ZlI : Zc Zg ZeD := capStepP ZlH (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 258 (unW 0xbd0821ef227a40001ff2c2f21e0001ff020001ffb1f0a21ef2a6f7bb0001ff7bc2fd2fd0f3e2da3df5b21ef20ba0001ff2fb46f0420001ffb1f7c2d0490001ff0d7b46fd2fd0f0e2c0f0cccc5c0f2fb00b1f200d14fd2fe9f0e2c0f0cccc5c0f2fbfb00b1ffb2200d7bd2fd0f0e20c60001ff00fb4b21ef000d7bd2fd0f22690df220cf660001ff0e0001ff220fb0a20001ff09f20d14fd2fe9f0e60001ff0690df4a0001ff2b1f94f0a21ef460001ff970001ffbd02c2f09fb1f0a21ef00d8d7dfc2f7621efe9f89f003bf460001ff50bd5e009f7e00d08d7df007621ef0d0f002012b4d0001ff2b21c2f111f09f2b7b7bc2fd2fe9f7bd3b7bdb521ef420001ff1b0001ffbd050001ff2621efa2fbd21211b1f22b2b12b2b152b211c2f01b1f2b1210d14fc2fd2fd0f21211b1f22b2b12b2b1671df2b211c2f01b1f2b1217b7bc2fd2fd0f 41))) (by decide +kernel)
def ZeE : List Zi := Zn Ze 256 8 (unB 62 0x1404200884100c1d5018002210403075428180884100c1d5280602210403075404180998100c1d00e010223040307400420088c100c1da0106022304030754041808d8100c1d0050108100403075428041840100c1d50e0102100403075404200840100c1d5014702100403074000385808240c1d 15)
def ZlJ : List Nat := [3771,422,15708672,2283,4014,5267712,1881,8,2368512,2734,1267,4]
set_option maxHeartbeats 0 in
lemma ZlK : Zc Zg ZeE := capStepP ZlJ (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 211 (unW 0xa0dfaf01ef208a0001ffc0f950001ff6b22af20a0df94f278a0001ffc0f950001ff6b298f20a0dfaf01ef8a0001ffc0f94f950001ff298f20a0df94f078a0001ffc0f230001ff3821ef0bf98f5a0df7a0001ff94f2629a0001ffc0f6b227110114b11011212e5f011b11b21b70b20df070850001ff0202ac0061f1b21b7bdad014bc2f25cad2ae0001ffc2f615c810001ff1b708a0001ff0e0820df0701c0001ff05cac00810001ff0e061f0e1b07bd9e0001ff04bc2f810001ff1b7229e0001ff4b00153f1810001ff57f1b5a0001ff04c0001ff040f00810001ff2af57f1b09e0001ff0040f53f0a00001ff57f1b280f690df690df2690df156c0001ff210e2012690dfe5f15c7a0001ff07c0001ff0126621ef00e7df105621ef2d17df10 36))) (by decide +kernel)
def ZeF : List Zi := Zn Ze 256 8 (unB 62 0x1648041808100c1d00e0124020403074004209008100c1da010624020403074038049c08100c1d0010827020403076804189c08100c1d5010691020403075438055c08100c1d50108570204030754042008b8100c1d50108023404030754058808d0100c1d0050e02210403075438580884100c1d 15)
def ZlL : List Nat := [487,5267712,15708672,2283,4079,841,13859202,3251,8,1267,16,3579]
set_option maxHeartbeats 0 in
lemma ZlM : Zc Zg ZeF := capStepP ZlL (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 192 (unW 0xbb31f2bea0001ff174f5c172b111af112121c1fbb2b01b121b1b7472028cfbb01f061f21b1b7adbd14221f5c21f1750df2b114b11bb0001ff0e1c1f2cfbb2b640001ff2b0b101b11b1b11b1b1750df4750dfd4f002b0001ff750df2cfbb2bf640001ff7c0b0061f1b1b01b1b0750dfadbd142a0001ff21f830001ff7001ef4b1b21fad31f510e5c1b31f25411b31f540f2af3b40f1baa0001ff64fd40001ff1b1b01f52b6d2b1b7d120ddf20ddf0a0df7daa0df10a0df0a0df3bfaa0df1cf0a0df7d42fd00001ff120bf2bb66f7dc1f6c0001ffaa0df0a0df98f98f17d25a0df2d721ef01f20fdf22161df0bf125c12 30))) (by decide +kernel)
def ZeG : List Zi := Zn Ze 256 8 (unB 65 0x54f0108020403074017808401020183a1488042008100c1d0a3802100408060e852801080204030742a4008401020183a1470046808100c1d0a382c0c0408060e850a2806020403074285240301020183a1650041808100c1da614020c0408060edb0a01060204030742a7008301020183a164c041808100c1d 15)
def ZlN : List Nat := [3771,422,15581696,1881,15956354,2088,4014,2283,2368512,1267,2731,2734]
set_option maxHeartbeats 0 in
lemma ZlO : Zc Zg ZeG := capStepP ZlN (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 101 (unW 0xadab0001ffec1b3e2740001ff6cac6c06c1b1b261f1b6cad2cccc3becec1b2f3ffa0001ff250001ff10f1b27520bf8621ef31f7528621ef2f3f56d6d1b62571fb921efad794f5a0001ffc50001ff258f6794f5258fad31f860001ff11bad7bd2141bad9b0001ffbd060001ff142621ef1bad22b2b3b14b1b2e5fb61df14b1b 16))) (by decide +kernel)
def ZeH : List Zi := Zn Ze 256 8 (unB 61 0x50a0106021003076a7008301080183b458041808400c1da020c400420060e8010602236c030768a050b01020183a01584a008100c1d00a1c500408060e8050e480204030768a1f8081020183b4513c0408100c1dac638020408060ed612801020403076850b0401020183a014a02008100c1d 15)
def ZlP : List Nat := [3251,12389090,8,15708672,4014,5267712,1881,2283,2734,81,2731,2407]
set_option maxHeartbeats 0 in
lemma ZlQ : Zc Zg ZeH := capStepP ZlP (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 208 (unW 0x17f4b5283fbb4b4b17f4b2b2b42f4b83fbb53f4bfbfb52bc5f2d9b6b6d6b83fbb53f12b14f427dfc0f9b83fbb053f198f7b12b42f2bfbfb6b21ef11220df0112b10102e1794f6b0001ff3821efb40001ff2c2fbbfb077d0a0df3821effb0001ff003821ef73821ef20bf23821ef240001ffbb7e5f03821ef00298fd721efbbfb10077d0a0df0621effb0001ff000621ef70621ef20bf20621efe30001ffbbe5f00621ef00298fd721efbbfb1072b5d6bfb0001ff006b76b26d26ba30001ffbbe5f06b057f257f4a21ef55fcc0b0001ff6b150001ff4c2fcc5ec4c2ffb56b6df3f6dfbfb56b26b0bf02af01ef53821ef246ffbfb73821efab0001ff003821ef0bf3821ef73821eff31dfbb03821ef061f2af1921ef 35))) (by decide +kernel)
def ZeI : List Zi := Zn Ze 256 8 (unB 61 0x50e01021e03074028084010f0183a014046808780c1da14020c043c060ed1c0106021e0307400008301198183a014045c083c0c1da44020c041e060e8050106025e03076808310012f0183a000140420400c1d00a14020c20060e8050e0102100307402808401080183a014051c08400c1d 15)
def ZlR : List Nat := [487,15581696,2283,4079,2367744,15710914,8,16,2407,4091,1267,942]
set_option maxHeartbeats 0 in
lemma ZlS : Zc Zg ZeI := capStepP ZlR (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 338 (unW 0x7330df6b5106b76b2206b0b07c1f006b06b006b07001f6b5006b26b0b6b0b0b00ac001f06b06b061f06b0706b5006b283f6b6b0b6ac066b66b057f6b0ad794f56b4b24b6b7e3f6b71f71f6b9b012d15d001101010106c06c0e06c1e1010d2f116c1070f083f591df1083f283f70f83f17f0101070f0b01dfacfacf00dbbddf83f83f10ad70f16b1101b1fb3f587adf21f3af3af5d6b16b231f83f31f6b6b01ac1e06b07b21ef6b6b1c0fcc31f11d16df7b0720df0717f717f0cc720df5cc820df0720df000b0ac0b0b001f0b720df009b070d0cca8f00b0087adfad4b17f5d74bb1f21fbd0821ef4b521f920dfb1fac4bfa21ef920df03b21f4b4b87adf17f717f4b4b6b16b6b17f17f6b224ba20df17fc1f0e0b06ba20dfa8f06b6b0b17f0720df42f820df6b720df6b2720dfac0b0b00e0b06b720df0d2d06b6b0b17f87adfc81df0e0b83f620df83f2620dfac0e0b083f620df0d083f83f0b 44))) (by decide +kernel)
def ZeJ : List Zi := Zn Ze 256 8 (unB 61 0x5160108021903076850b03010c8183b53c041808640c1da44020c0432060ed0e0120021903076808410010c8183b404180884640c1d0001c020446060e800010802230307405008301118183a0580418088c0c1d0020c400446060ed0a0106028903074028083011b0183b428041808d80c1d 15)
def ZlT : List Nat := [747,8,15710914,15956354,15581696,3961,4014,2283,2096,4,2407,422]
set_option maxHeartbeats 0 in
lemma ZlU : Zc Zg ZeJ := capStepP ZlT (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 226 (unW 0xfb701f1cfd20dfb60001ffcb21ef0794ff7f030dfd60001ffcb21ef1c7f70e11b4b11391df1152dfd16dfc0ff80001ff55f360001ff0d14dfb2f94f01f0070cf260001ff6d07f0bb21efd16df4b220df7220df4b4b10114b10106c0be5f016c00b06c1103b0e17d0116c10220df7220dfd90001ffccb20df0b20df0fb70cc460001ff74f00b0ac0b6c001f0b06c03b070d0e3f01f0e06c00220df5704bb1fbd0821ef4b3b21f014b21f011ff3f6c6c20f6c10e3fc2f6c10a2f1017d7d2dab3b115cadf1074f0e6c9b21ef0d14f7d8b21ef6c11c0f1c0f103b1174f0e6c106c6c14f0e5dfcd5df7a21ef7b21ef7b6c7b7bd9b4b24bfb09f4b5122d0f20dff3fac4b0f20dfc2f4bd91dfbd24b 34))) (by decide +kernel)
def ZeK : List Zi := Zn Ze 256 8 (unB 61 0x50a0106020f0407400008301078483a000041808c0241d00a1c02041e160e8050108020f0b07402808b81078583b4280418083c2c1d0020c041e56160ed0106020f100b07680840107820583a00418083c242c1d0020c0460123a0e8050e160219030768a0500810c8183b428042008640c1d 15)
def ZlV : List Nat := [2283,15581696,12389090,4014,3251,1881,16,12345600,844,8,2084,1267]
set_option maxHeartbeats 0 in
lemma ZlW : Zc Zg ZeK := capStepP ZlV (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 189 (unW 0x70fbd5cc5f014b7001ef9b012d19b0e011e0110107f01001e10107f010019b012d19b0e011e0110107f01001e10107f01001bb170f116c0e170f70f0e14b3e170fdbbdfcc5f60001ff0860df5dc9f860df0d02d170f5e170fbd5c4be80001ff13be7f6c470001ffdbddf11c7f05e15faf53f70fd9f47f018cf1e164f05e1a8f1e1b2f02e1bb0077d7d50621efd90001ff100621ef7030df030df00621ef981dfbb1bb7e5f5c0db21efdb21ef00152df7d0621ef1bd55f6b73f2c60001ffbb5c7da3df55f6b73f2f81dfbb5c 26))) (by decide +kernel)
def ZeL : List Zi := Zn Ze 256 8 (unB 62 0x42008100c9435a0106020403250d4004180810309435001060204032c0d40041808100d7035000050e01020f074000140420083c1d000050117020f074014280418083c1d005220106020f074014580418083c1d005010620020f0740143804083c101d0050108020f04074014045c083c101d 15)
def ZlX : List Nat := [2283,15708672,5267712,12389090,4079,2084,1881,8,16,2731,1233,4091]
set_option maxHeartbeats 0 in
lemma ZlY : Zc Zg ZeL := capStepP ZlX (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 362 (unW 0xb80dfcc0e7bb80df01f3b01f07b022b80df0c5f61fbb43f1b01b0b80dfbd41f7b11fb6f01b1f5b6f20ddf20ddf57b41f7b7b7dc3fc3f11f0e0acac07f0eb21ef0e0bbbb7d43f1b01b0157b41f7b7b7d7b10e211bb7d43f12157b41f7b7b7d7b10e211bb7d43f10bb1fb14b1010e70f4b4b100b100b00b100bd60df0e185f03b1185f1010fb0c9f0fb1e70f0860df3bccc9f00b000b0ac0b00b0b860df009b070f085f2d0e0fb110fb170f70f1015d10b70f70f05101070f08cf660df2e10abddf101001fb4bbb70f570f04bb1fbd0821ef4b5d21f4b00e4bc60df10c5f85f11fb1bb70f170f11b1f4b11c5f103e15affb1fb148adf48adffbbb1055f10107f07f2d2d9b11074f19b21ef1fbbb1e1c0f1c0f105d11085f85f15af185f2cddf85fdd5df98f7b21ef85f57fbbfb170f1e15110114b11010115af15af5affbfb70fcc0ac0050e0c9f070f070f0e061f5af5affbfb10112b1df1e101010110e5af 44))) (by decide +kernel)
def ZeM : List Zi := Zn Ze 256 8 (unB 64 0x28041808100c303570041808100c3035c4041808100c303504190008100c303538040810240c303504200810240c303504680810240c3035041808102c0c303504180810740c303504180811bc0c303500380408100c483500042008100c483528041808100c4835000418081030483500380408100c9435 15)
def ZlZ : List Nat := [2283,15512064,4079,3191296,2734,2088,12345600,2731,16,844,2052,4091]
set_option maxHeartbeats 0 in
lemma Zma : Zc Zg ZeM := capStepP ZlZ (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 181 (unW 0x65f94f1c21efac7001efb1f2290001ff65fb6f0dac53f0c21eff60001ffcd0001ff630001ffb6f10fbcfac4a2df53f111f9c0001ff204eedf1c0fa2f840df053f050df0af2dfbba3f53fc5f2c1f0015d2bf3b00970001ff53f11f0011f565f53f029f001060001ff65f53f067f001c0f43f53f01a0001ff05a21ef810df17b0d16ce7fc1f59cf1fb21ef211c1f2c1f01143f112810df0d0dcce7f810df9b9cf0fb21ef022810df0e3ffbcc43f002810dfbd11fb6f9cf01b1f21f5b6f50d7be7f11f6c0e0acac07f0eb21ef0e043f00b80df17b0d16ce7fc1f3c1df9cf1d0f211c1f2c1f01143f11 29))) (by decide +kernel)
def ZeN : List Zi := Zn Ze 256 8 (unB 64 0x28041808100c543500041808100c543504180810240c5435c4041808100db43500041808100db4350000041808106c35000004180810e43500041808100d903504190008100d90350004186008103035000418081140303500041808780c303500380408100c303500042008100c303500046808100c3035 15)
def Zmb : List Nat := [2283,15512064,5470626,16,2367744,4079,2731,2088,713,2734,487,3412]
set_option maxHeartbeats 0 in
lemma Zmc : Zc Zg ZeN := capStepP Zmb (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 266 (unW 0x5bd68f2c21ef21fb1f221fb6fe9fa3f21fc5f2c21ef11f511ff30df0e211f021f221f0e9f0e9f11b9b107b11f221fe9f011b5bdd20df2c21ef74f74f31fc1f990df2021ef21f21fb1f150001ffb1f74f2c21ef74f00174f074f231f231f00b0001ff11f02b1fbbbb58f1203b00c2fabe70df3b0e07b041f0e041f2e066f8e01b0e03b00c2fabe80df3b9e066f8e01b0e0521f840001ffacac019b0001ff231f231f1e011b110c0fcc5131faf2dfbb5acac7001eff021eff021ef541f41f007f6cc3fc3f51e007f1b05b6f5acb1facac0e06cc3fc3f50e01b05b6f620001ffacac002d11f5d0001ff011f058f0e065fb6fa3f7ba3f65facc1fd9fd10001ff2265f65fa3fc1f2c1fdd0001ff09b1a8f1bb2f1065f1c21ef0d8cfacac2bfd9f1c21efe20001fff60001ff2dd0001ff0d4f4affbe3f1b660001ff0cf065fb6f830dfacacc30001ff11fd60001ff2ad0001ff011f11fbb1b660001ff6e1df0 44))) (by decide +kernel)
def ZeO : List Zi := Zn Ze 256 8 (unB 62 0x380408102c0c350010802040b030d40045c08102c0c35a010602040b030d44200810242c0c3500e0102041d030d4004200810740c350015602041d030d6804180810740c351080204091d030d4038040811400c3500108020450030d6804180811400c350010602046f030d4004180811b80c35 15)
def Zmd : List Nat := [2283,5267712,12345600,4079,3251,3191296,16,3929,2088,1267,1265,2734]
set_option maxHeartbeats 0 in
lemma Zme : Zc Zg ZeO := capStepP Zmd (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 226 (unW 0x29f0e2b1e1220e1221c1f2ba90001ff102e12bb29fcc01d0001ff2610001ffb2f9e0001ff0110001ff0d7f050df2bb12b29f2b112c3f2b5101e12bb29fbd225c5ad0267f00721ef67f0e2b17b11220e1221c1f2bf7f102e157f67fcc01d0001ff2910001ff5d9e0001ff0410001ff0d7f050df57f12b67f2b112c3f2b5101e157f67fbd225c1c0001ffad000721ef090df2b17b1242f090df11c1f2c1f1f7f43f143fc1f660001ff1143fbf3df5a21ef1090df0b1f2b1f25d090df00f7f43f043f090df460001ff043fbf3df5a21ef0090dfbd164fb1f26fb6f43f4afb6fadbf3df13b2b1c0f2c0f201043f143fc3f101c921ef43f5a21ef5b6f850001ff7d19a0001ff0e23e1df001c3feb21ef00143f105a21ef 35))) (by decide +kernel)
def ZeP : List Zi := Zn Ze 256 8 (unB 64 0x4180840100c3500041808e8100c350038c40810240c355028040810240c352804200810240c35c404200810240c3528c4180810240c357004180810240c350421000810240c350418092410240c3528041808104c0c3500041808104c0c352804180810f40c350004180810f40c35000419000a100c35 15)
def Zmf : List Nat := [3251,2283,15708672,3191296,4014,3929,2368512,844,2088,2084,4091,487]
set_option maxHeartbeats 0 in
lemma Zmg : Zc Zg ZeP := capStepP Zmf (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 204 (unW 0xabab9b0960001ff0cf0e29b00d0d1e015c5c53f06821ef1e0d0f0010e0abab9b0560001ffc90001ff0e2500d7b1e015c5c53f06821ef1e0d0f0011e077d7d9b7b1e210e2016ce5f5cd0f010124c21efbd7525c2da3df0e3f25c701f2bcf205c0794f2022e5f0d0d01f3fa3f5c8a3dfe7fe7fc0f570df67f00721ef1b594f01f02bcfc0f7d102e621ef25bd225c153c21ef110e21121d0f00e125bd225c150d7b10e21121d0f011b1b11ad11c0f1c0f10990001ff0d17b112d1df9cf1d0f1206dfaf2dfe621ef163f1b43fbb 26))) (by decide +kernel)
def ZeQ : List Zi := Zn Ze 256 8 (unB 64 0x38050008100c350004210008100c352804190008100c3500041a1408100c3500041808b8100c350004180974100c3500041808d0100c35c404180924100c350004180924100c350038040864100c350004200864100c352804180864100c350038040918100c350004200918100c352804180918100c35 15)
def Zmh : List Nat := [2283,3251,15708672,3191296,4014,2921,40,2368512,3964,487,1265,2734]
set_option maxHeartbeats 0 in
lemma Zmi : Zc Zg ZeQ := capStepP Zmh (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 328 (unW 0x2050df1221050df2b21f17b1970df0e16ce5f6c1400001ff2b206df7b0001ff11af2dfe621ef163f1b43fbb050dfea0001ffc0f2c0f280f68f570df0cf570df06c064f9c1df5050dfaf4df0721ef063f1b43fbb050df122bd68f870df5ce621ef5c0001ffe621ef63fa8fb2f231f231f021f521f0106c006821ef10043f10821ef52b10e20e114f14f216c2b00e1243f10821ef52b10e20e114f14f216c2b01fb1b11b1243fade5fa3f3421ef94fb6ff3f52bf3ff30dff3f0e23b0c0f2b14f14f015c6821ef20c0f2b1043fabb6fb6f020bf5c125da90df290df94fb6f2d9b7d002d0e255f0c0f1026c66f011fc0ffbaf2dfe621ef12a90df2043fad72b21fecf27022002b2d2b7d0fd0f007e5f5c09cf1fb21ef0e01768f022709ba6f0d0fd0f05c5c09cf0fb21effb0e07bd68f09b221fa2fd0fd0fc2f5c21f9cf72b21fecf27022002b2d2b7b0027e5f5c010e01768f022709b8cf0025c5c00fb0e07bd68f0b2f221f4f1df5c21f 46))) (by decide +kernel)
def ZeR : List Zi := Zn Ze 256 8 (unB 65 0x710a01060204030d4011008301020186a0154041808100c350038020c0408061a805101060204030d4038008301020186a0038044408100c35000210220408061a8a0106110204030d4007009e01020186a000420f008100c3514020c780408061a800e01180204030d4000840c01020186a2804186008100c35 15)
def Zmj : List Nat := [2283,15512064,5267712,3191296,2731,4079,4091,40,1265,2084,422,16]
set_option maxHeartbeats 0 in
lemma Zmk : Zc Zg ZeR := capStepP Zmj (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 311 (unW 0xa2fbd890df63f21211b1f211521101b1f121b3f1b43f21211b1f211a8f21101b1f121fb1bb3f1b43f2b2f20a3ff3f20a3f5d01a3f211f0c21ef10670001ff63f1b43f2a6f20090001ffa90df0027d7da90dfe3f7d7da90dffaf21f020021f1e07d20e0fbaf2dfe621ef21fb3f58f43f31f31f2089f990df074f290001ffd60001ffe3f74fab0001ff02074f2074f4b21ef2074f0b3f58f43f27022070e7d180df7b14f01c1f05007d0058f58f0163f1b43f702280f01f14fa921ef0ac050001f0fb8621ef8621ef0063f1b43f702294f558f63f27022070e7df80df7b0021c1f05007d00163f1b43f702280f01f020ac050001f61f0063f1b43f702294f5d63f2a50df0220a50df66f3af3afecf7b0013afc1f53f56821ef00103af63f1b43f0a50df02280fcc00cca50df2bf070001ff1c21ef0fb00cc63f1b43f0a50df022bd0e1df7001ef63f 41))) (by decide +kernel)
def ZeS : List Zi := Zn Ze 256 8 (unB 65 0x1060230041d0d40000083010f0186a000038c408100c35002814020408061a800a01080204030d4015008401020186a017c042008100c35008202100408061a803101080204030d4005188301020186a0001441808100c3500e2020c0408061ac20a01060204030d7c85008301020186afc28041808100c35 15)
def Zml : List Nat := [3771,2088,15708672,3191296,3929,4014,2283,5267712,2734,1265,81,1267]
set_option maxHeartbeats 0 in
lemma Zmm : Zc Zg ZeS := capStepP Zml (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 283 (unW 0x12bc5f2b09f2b0e15d0115af1119f5af19b00c2f2d230df4a0001ff02b3e02b005c00ac053f066f6e063f63f2b0043f1e0280f390df390df22b390df156a0001ff27b11e2012390dfe5f15c490001ff08c1df012390df01e0001ff10f621ef210bd0821ef227050001ff2c2f21c0001ff5c5c040001fff3fb6f2a6f75b0001ffbbc2f43f3e2da3df5b21ef2089f246f05c5c440001fff3fac1c21ef2d0490001ffbb46f43f0e2c0f0cccc5c0fbcf9821ef214f14f00c0fac0d20bb43f0e2c0f0cccc5c0f0e200c0fac201b43f22f3f2f3f0c60001fff3f00c0f4b21efac00c0fbb43f22390df220cf660001ff0c0001ff0e2005c5cc00001ff09fac2eb0001ff43f0e60001ff0390df4a0001ff2b1f94fb6f460001ffd40001ffbd00e2c2f5c5c09ff3f5cb6f0ca0001ffc2f5c21ef89f003bf460001ff50bd5e05c8e0e621ef005c21ef0e02012b7b0001ff2b890df11c2f15c5c11f2bbbc2f43f7bd55c7bd240001ff5cf12dfbd2c21ef 46))) (by decide +kernel)
def ZeT : List Zi := Zn Ze 256 8 (unB 61 0x1080204090c258008301020e8612c014500408100df200a0210041e085900108020409032c8008401020481ae4000041808100d2900a1c02040806a48050108020403526850083010201a92014041808103149a14020c040807308000106020f040d400008301180206a00418083c102c35 15)
def Zmn : List Nat := [2283,15512064,4079,2404,16,422,3191296,1881,8,12511841,3771,2084]
set_option maxHeartbeats 0 in
lemma Zmo : Zc Zg ZeT := capStepP Zmn (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 256 (unW 0x61f6e0df500001ff57f7bf7bfd32df019f2bf01b5e0df57fd32df05faf5df0a3df019fff5df00940001ff6b57fcc0e7b01f9cfd5fb1fc2f61f56c41f7bf19f61f3e0df1c1df7bd5f61f2e0df400001ff7b3b01ab13b000d1107b166f01e7f01c3f0e03b09cf0d0f01e10166f001100adfb1ad950df1acf110d166fd5f6cc3fe7fc1f59cf1fb21ef11b166f78f1fbfb950dfdbbdfadccacf00d0d46fd5f6ce7f950df2bf2dd921ef9cf0fb21ef061f46f78f0ad950dfbd57001ef9cffbad52b2bad7001eff021eff021ef5acf00d0d07fd5f6ce7fc3fc3f3b1e0ac07f7c21ef0ad5bd6c21ef9b012d19b0e011e00d1100d107f01d0f01e10107f010019b012d19b0e011e00d1107b107f01d0f01e119f0107f010011a8f0d0d1d0f11032df03e1 36))) (by decide +kernel)
def ZeU : List Zi := Zn Ze 256 8 (unB 54 0x14042040104a50a01061004129438040840104a501080210041294051c0840104a51401020415129450280410304a50a0108040c12a804181024304ae010204090c128420081024304a50108040b0c1284200810740c96a010604090c25b8040810243096 15)
def Zmp : List Nat := [4014,942,8,648,3771,9990400,2734,1884,13448192,4091,747,10381601]
set_option maxHeartbeats 0 in
lemma Zmq : Zc Zg ZeU := capStepP Zmp (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 104 (unW 0x50fb09f87adffb709f09f85f00d09fcd0d85f0c0f5ccdac06721ef576c05f2b572b6c05f85f00509f09f7bf85f00eb0001ff2b009f05f85f00340001ff6b8b3df5e6dfcdffedf39c21ef6721effa21ef6721ef6b6721efb6fb6fbe0df5c1df0d5f07f0ae0df4c1df0d5f2bf058b3df002bf08e0df09f7bd32df9cf19ffbf34df06721efb6fb6f2b7e0df3c1df2b019f07f0 19))) (by decide +kernel)
def ZeV : List Zi := Zn Ze 256 8 (unB 55 0xa01063304030c9c020466080619042008cc100c32500830f0481864e01021e09030c8210043c12061950280410240c3250084020481864a011a0409030c8a280208260619140420104c0c32280840f058186410804090b030c821008123a061914041808d8104a 15)
def Zmr : List Nat := [4014,747,648,8,11321921,3771,2734,4091,422,13580706,13448192,4079]
set_option maxHeartbeats 0 in
lemma Zms : Zc Zg ZeV := capStepP Zmr (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 55 (unW 0x1b560001ffc90001ff53f7d5f32f560001ff1a0001ff2bfd5f32f1b5d0dfbc1df53f763f4d0dfac1df2bf63f9c21ef1c21ef1c21ef9c21ef27f7c27f2a21ef32ffb3df32f3f0df7c1df2bf0d5f02f0df900001ffd32df2bf0f34df0ac21ef4c0001ff5af2b09f0a3df2b5e6df6c 14))) (by decide +kernel)
def ZeW : List Zi := Zn Ze 256 8 (unB 57 0x5011a0204380c80008301021a86414042060102c32020c4e040816190501080f040b0c80830115820586414880420100c32a614020c0806190a01062404030c978084010201864bc046808100c321c0248040806190108240204030c808d12010201864140420b8100c32 15)
def Zmt : List Nat := [1787,1688,8,11321921,4014,487,3771,16,2734,4027,4079,13448192]
set_option maxHeartbeats 0 in
lemma Zmu : Zc Zg ZeW := capStepP Zmt (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 112 (unW 0x27f201dffaf042df00101df08cf052b52b7bcd7b7b2bcd2be7f6cc3fc3f042df6c0e06c06c27f001dff32dffbbdf0dc21efff0dff32df05f40a3df006c27fef0dfe32dffbbdf0cc21efdf0dfa6f05f342df0a3df006c27f6bad7bf8e3dfbb68ffbbdfb6ffa21ef2b2b7bbb68f32fb6f0a21ef2b2b7bbb68f32f56bbb08cf6bbb01b56b7bbb432f56bbb32f990001ff6bbb32f27f6bbb3fbbdf 20))) (by decide +kernel)
def ZeX : List Zi := Zn Ze 256 8 (unB 55 0xe010204093980021004081273280418081024e60008301020e9cc00e012702040c8002104e0408190004689c081032e0083138102064001067a02040c8a022e041e0819380460081024320840c01020486411a180204090c8a1c02040870191404200810e032 15)
def Zmv : List Nat := [3771,1688,2088,4014,1007,11321921,1884,388,68,16,4027,9990400]
set_option maxHeartbeats 0 in
lemma Zmw : Zc Zg ZeX := capStepP Zmv (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 210 (unW 0x11df0110001ff020ddf20ddf7c2fe80dfcd07dcdbb007d642dfcd6ce5f6c66f0bb61f61fa9f0110001ff0746f01fcd0d01f00cd701ff34df542df0c0f6ccdac46f01f0bbe01dfe00001ff794f46f41f5748df5cb521efb521ef5748dff36dff36dfc5fcdf36df5d442dfbbc0f6ccd6cf36df00bbdc21efdc21ef6ba01dfdbadfbb0e4cd432f242df46ce5f6c2cf85f032f61f61fdc21efdc21ef6b901df4dbadf707df4240dfcd0d32f3bf32dff3f6c2cf85f032fdc21efdc21ef6b801df4dbadfbb4cd32f042dff3f0a3df0cbdf32f032fdc21ef6b4e5fbb8a3df32f540001ff06b04cdbb4cd32f0f3f6c46c2cf85f032f27f61fb01dfa1f2b342dfbbbffdf0abddf701dff00001ff5c242df061f601dff00001ff142dfff3df0501dff00001ff042df027f401dffafa1f41f242df5c0027f61f301dffafa1fff3df142df00 40))) (by decide +kernel)
def ZeY : List Zi := Zn Ze 256 8 (unB 55 0x1062402040315a802040812062b04200810240c56291008301020dc00e012402041b800210480408370038040810246e000840102048dca01060204091b8a020c0408263700140420102c6e285008302058dc50e0102040b1b8a02100408163714045c08102c6e 15)
def Zmx : List Nat := [2731,422,4079,648,2088,4091,9990400,1267,13448192,16,1884,4]
set_option maxHeartbeats 0 in
lemma Zmy : Zc Zg ZeY := capStepP Zmx (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 148 (unW 0xc90001ff6bad4e9f210001ffd11dfed1dfbdb1f01fe9fc11dfdd1df201fe9f27f6721ef6bad40d506b0cd044cd7b0d032f07bcd6cc1f32f030001ff06b04cd01f00dcd0d32f07b0cdac01f32f911df0ad1df07e70dfcd7b0d07bcd0cd6cc1f0811df09d1df0701f0dcd0d7b0cd0cdac01f06721ef711df8d1df794f7badad27f56721efad4ac27f27f507fbbdf00dcd0d001fcdacfbbdf001f27f6721ef5705f94f27f5705f44027f57bf027f4e0001ff005f0 23))) (by decide +kernel)
def ZeZ : List Zi := Zn Ze 256 8 (unB 57 0x1563c02041d0382808401023501c0014500408110e000a02100408870a010602040943828083010209a1c14500408100d0e14020c040812d3005b01060204158000831381020acfc041808102456020c300408122b05010602045a1582808301021c0ad4c041808100c56 15)
def Zmz : List Nat := [1267,648,2153,4091,4079,2731,11321921,16,1884,942,10381601,1233]
set_option maxHeartbeats 0 in
lemma ZmA : Zc Zg ZeZ := capStepP Zmz (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 160 (unW 0x61ffc21efec21efadf34df7b6c442dfa36df27f61fff0001ff7bd5fa1f2d00001ff36b757f57fa1fa1f3321f01f01f432f7cd347b21fcd3b1f01f61f61f6b057f57fa1f368f01f32f0cd7b68fcdac01f421df2e1df57f7bdad3f0001ff57fad32bac27fe00001ff6b57fa1fbda1fb1f01fcdb1f01f221df610001ff57f7bd52621ef2621efa1f32b2b32b32fa42dfcd7b2b2cf6c36cacac2bac6b121df4a1f2b42b2bcd32fab7b2b6c46c2cf2b02b02c21ef2c21efa1f53fa42df4a2df53f021df710001ffa1fab53f6c21ef6c21efa42df0eacf11dff60001ff942df2b5e6df0f80001ff1b6ba1f32b 30))) (by decide +kernel)
def Zfa : List Zi := Zn Ze 256 8 (unB 56 0x14042008782c0e14045c08782c0e14046808782c0ebc042008102c0e04209008102c0e04209c08102c0e140420d0102c0e0420088c102c0e042008ac102c0e14042040102c0e38044408242c0e04204408242c0e045c4408242c0e3804f00810740e0420f00810740e 15)
def ZmB : List Nat := [4079,747,8,2731,648,11321921,942,16,3963,1364,13448192,12511841]
set_option maxHeartbeats 0 in
lemma ZmC : Zc Zg Zfa := capStepP ZmB (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 57 (unW 0x2a21ef85f2d21efabddf2a21ef32f2cbdf300001ff2f0001ff0010001ff50b31dff32df9cf0b2fdb3df3cc050231dfe32df9cf0131dfcc01bf1bf7821ef7bf05f0e3df7b01bf9921ef01bf7821ef7bf01b1d21efb521eff34dff36df519f95f3b21ef542df19f 13))) (by decide +kernel)
def Zfb : List Zi := Zn Ze 256 8 (unB 57 0x5010602891303828083010f0981d08041808244c0e020c22041226071401020409130380840102048981de404180810f40e020c7804087a0714010204093d0380840102049e81c1404200811ac0e001c0204086a070001080204350385008301021a81c14380408782c0e 15)
def ZmD : List Nat := [4079,2088,844,747,713,11321921,4091,3771,422,16,10381600,2921]
set_option maxHeartbeats 0 in
lemma ZmE : Zc Zg Zfb := capStepP ZmD (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 119 (unW 0xf921efd27df2b41f5e6df3a21efbbddf2b41f85f1bf7821ef05fbcf0e3df05f41f1bf7821ef0e3df05f41f3b0dfa41dffe1df261f941df320001ff21d21efb521efbdaf5dff36df5d1d21efb521efaf5dff36df742df2b0df841dfde1df261f741dfce1df261f5a1fd5f2541df1a8f1850df2b1cd7b0d17bcdfb131f6ce7fc1f2b242df2b17b161f61f441df0a8f0850df0dcd0d7bfbcdfbe7f31f850df2bf142df007b0341df170001ff850dfbd7b942df7001ef3a21effbbdf2b05fbbddf32f5c53f41f85f 25))) (by decide +kernel)
def Zfc : List Zi := Zn Ze 256 8 (unB 54 0x58808d010240e106023604090384180a0810240e0010810040903a804184010240ee0102100409038420084010240e1470210040903800420e810240ea01063a040903b80408e810240e108023a040903860408e810240e5140102045a03a804180811640e 15)
def ZmF : List Nat := [3771,4014,2088,648,747,11321921,4091,16,942,13448192,1265,487]
set_option maxHeartbeats 0 in
lemma ZmG : Zc Zg Zfc := capStepP ZmF (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 142 (unW 0x361df402dff3f94f01ff3f05f14ffb53fe7fb51dfcf1df22b5ca51dfbf1df22b5c19f951df0af1df07cccd0ccfbcdfbcc74f5c31fac001f00851df9f1df7bd2b1b751df8f1df72b2205f053f1651df7f1df7bf0e0551df6f1df005f053f0451df05f1df07cccd0ccfbcdfbcc74f5c31fac001f019f00351df4f1df7bd2b19f1b251df3f1df72b2205f053f119f151df2f1df7bf0e019f051df1f1df005f053f019f27f4b0dfe41df760001ffa1fccc42dfcd2cc6cd41df860001ff3bbda42df 24))) (by decide +kernel)
def Zfd : List Zi := Zn Ze 256 8 (unB 58 0x4200878240e00011a021e090382804180878240e1c0106021e0903850fc040810240e631c010204090388804200810240e5501080204090387004200810240e1c011a0204090393804180810240e830106020409038042008b810240e0108025d0409038042008d010240e 15)
def ZmH : List Nat := [3771,2088,1948,942,11321921,4079,713,4091,747,2731,16,13448192]
set_option maxHeartbeats 0 in
lemma ZmI : Zc Zg Zfd := capStepP ZmH (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 116 (unW 0x9d0df0722df0701fcd0d0fbcdfb031fac001f008d0df0622df072b02bcd7b2bfbcdbb2b31fac02b007d0df522df794f6d0df422df72b2b63f5b0dfe71df350001ff31fcc41fc42df6c57fc71dfd12df2b2bd5f771df812df2cccc671df712df2ccccfb6c571df612df201fda3dfd5f271df312df22b2bd5fd61dfe02df22b2bc61dfd02df22b2bd5f19f661df702df6ce7f561df602dff34df26ce7f6c461df502dfd5fe7fe7f 21))) (by decide +kernel)
def Zfe : List Zi := Zn Ze 256 8 (unB 55 0x51401023604038a0210046c080714065408d8100e0070081198201c00108023304038002340466080728041808cc100ee008301198201c00117022b04038a2814022008071428042040100e2a70084080201c50a014710040382100446d808070038040878240e 15)
def ZmJ : List Nat := [2927,4079,2088,2731,942,648,11321921,1881,4,16,1267,1916]
set_option maxHeartbeats 0 in
lemma ZmK : Zc Zg Zfe := capStepP ZmJ (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 174 (unW 0x27f7b0df5a1fbdad27ac27f61fc91dfad20ac27f5c0dfb91dfa1fadac1b1b1e0df1a91df171cdbb17dcd7b0d17d231f6cc1f61f61f0e0df0991df07cccd01f0dcd0d01f231fac01f57f57ffd0df0891df070cd7d0dcd7b7d231fac1bed0df791df7bdad1bdd0df5761f61f5721ef5721ef591df110dbadfdbddf0dcd0d46f16c31f6c342df1127f6b0df5a1fadbdac27f61f5ad7da3dfac27f61f3bad7da3dfac27f4d21ef42f7da3df53f61f3d21ef781dfaddb3df01b1bad0df0822df020ddf20ddf7c2f230dfcd7b0d07b7b7dcd63f07d31f7acc1f53f066fd0f00 28))) (by decide +kernel)
def Zff : List Zi := Zn Ze 256 8 (unB 61 0x5501063c02040380e008312010201c0003805e808100e0000210f4040807031010640020403402870b10010201b45804208008100da142c0c40040806805160672020403417808401170201c0bc0420099c100e00a0210053a08070140a0102230403805008401118201c02804180a58100e 15)
def ZmL : List Nat := [2088,1884,1787,1753,9990400,2731,422,1428,13448192,841,4079,16]
set_option maxHeartbeats 0 in
lemma ZmM : Zc Zg Zff := capStepP ZmL (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 205 (unW 0x6721ef1d21efd521efaf5dfadadf36dff36dff34df7b7b842dfa6f6b421f2b2b68f7b7b516b1cd142b21f166fcd0e7b132f166f31f0e6cc1f2cf2b42b11d0df06b04cdfb68f46f7bcd0d32f046f6c31f42cf2bf400206dfcd3b1190df221743df8821ef1cdaf2df1e621ef21f21fab2d2b63f11b17bcd4eedf1b921ef1d5f74f31f6c2bcd1621efcdf90dfcd22187adff90df2b98f198f0001ef1cd2e131f6caa21ef2b5da1fcdf90df20921ef2afda3df98ff90df0921ef298fda3df0e7dfbda1fcd48adfc0f2c0f0921efcd87adfc0f1c0fd42df2b40fdf14821efcd0921ef131f6c74f2b56b64f6bf34df8001ef8cfdf27f6ba1fd5f8b0df6721ef3d21ef5bdad41f7b6721ef3d21ef4a1df7da3dfad41f7b6721efebff91df7bd68fad41f7b 37))) (by decide +kernel)
def Zfg : List Zi := Zn Ze 256 8 (unB 61 0x15602300409805008301180204c014380444083c2e00a021022041e17005011711020f0b800840107958205c01404203c40102e0020c045620081700108020f04090b80084011802048ed45804188008640d00a44020c043c070001453010204038000a2d80810201c0014c042008100e 15)
def ZmN : List Nat := [1787,8,1753,844,4079,11321921,16,422,3771,4091,648,841]
set_option maxHeartbeats 0 in
lemma ZmO : Zc Zg Zfg := capStepP ZmN (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 148 (unW 0x61f61f200001ff1ff0001ff1102b31f6c2bcd7b7badcdfba36df15af200001ffff0001ffc80dfbd5cadad7821ef6d21ef6d21ef7bf05fabddf85f9921ef7d21ef6d21ef7821efa821ef6d21ef7bf61f7721efca1df252df7bfac21ef61fba1df252dffbbdf5af5d21efaa1dfab05f0352df61f9a1dfa22df7bf61f8a1df850001ff7bf34dfcd152df4bd19dfe9fd16dfbd14f7b74f31f0d2b5c27f1b6badbbddf2b2b85f5ce3f342f36b7cd334cd332f247b31f3b1f01f9b0df33d21ef3d21ef6b681dfdbadf334cd332fc42df47b31f3b1fc9f090001ff361f61f6b0cdfb332f2cd0d7b31fac01f 29))) (by decide +kernel)
def Zfh : List Zi := Zn Ze 256 8 (unB 54 0x1488041844083e5140a01020f0494280420083c125220108020f049428045c083c1200117020f2b0494045c083c401200e01020f0409800420083c102600117020f0409a80418083c102600e010230040980042008c01026 13)
def ZmP : List Nat := [1364,487,1233,8,11321921,4079,2731,4091,648,1267,16,2052]
set_option maxHeartbeats 0 in
lemma ZmQ : Zc Zg Zfh := capStepP ZmP (by decide +kernel) Zp (Zm 173 423 0 (Zb Zj 150 (unW 0x7821ef6d21ef6d21efadadabddf05f05fac21efbb0df5adbdac21ef61f5ad70fda3dfac21ef61f3bad70fccccac21ef61f5dad70fbd61f61f8721ef8721ef6b1df1106cc3fc3f31f352dfdbadfcdabddf1abddf1ac21ef61f5b1df0352df53f005fabddf5af5af200001ff1ff0001ff1960df131f6c1cd110cd1161f61f200001ff0ff0001ff0960dfcc31fac0cd0cccdcc061f61f200001ff1ff0001ff11031fcd0cd15af200001ffff0001ff960dfbdadad5af5af200001ff1ff0001ff1c80df131f6c1cd7b17bcd1161f61f200001ff0d22df0c80dfcc31fac0cd7bcccdcc0 29))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZuT : List Zi := (((((Zhl ++ (Zhm ++ Zhn)) ++ (Zho ++ (Zhp ++ Zhq))) ++ ((Zhr ++ (Zhs ++ Zht)) ++ ((Zhu ++ Zep) ++ (Zer ++ Zes)))) ++ (((Zet ++ (Zeu ++ Zev)) ++ ((Zew ++ Zex) ++ (Zey ++ Zez))) ++ ((ZeA ++ (ZeB ++ ZeC)) ++ ((ZeD ++ ZeE) ++ (ZeF ++ ZeG))))) ++ ((((ZeH ++ (ZeI ++ ZeJ)) ++ (ZeK ++ (ZeL ++ ZeM))) ++ ((ZeN ++ (ZeO ++ ZeP)) ++ ((ZeQ ++ ZeR) ++ (ZeS ++ ZeT)))) ++ (((ZeU ++ (ZeV ++ ZeW)) ++ ((ZeX ++ ZeY) ++ (ZeZ ++ Zfa))) ++ ((Zfb ++ (Zfc ++ Zfd)) ++ ((Zfe ++ Zff) ++ (Zfg ++ Zfh))))))
set_option maxRecDepth 16384 in
lemma Zt : Zc Zg ZuT := (Za (Za (Za (Za (Za Zpj (Za Zpl Zpn)) (Za Zpp (Za Zpr Zpt))) (Za (Za Zpv (Za Zpx Zpz)) (Za (Za ZpB Zli) (Za Zlk Zlm)))) (Za (Za (Za Zlo (Za Zlq Zls)) (Za (Za Zlu Zlw) (Za Zly ZlA))) (Za (Za ZlC (Za ZlE ZlG)) (Za (Za ZlI ZlK) (Za ZlM ZlO))))) (Za (Za (Za (Za ZlQ (Za ZlS ZlU)) (Za ZlW (Za ZlY Zma))) (Za (Za Zmc (Za Zme Zmg)) (Za (Za Zmi Zmk) (Za Zmm Zmo)))) (Za (Za (Za Zmq (Za Zms Zmu)) (Za (Za Zmw Zmy) (Za ZmA ZmC))) (Za (Za ZmE (Za ZmG ZmI)) (Za (Za ZmK ZmM) (Za ZmO ZmQ))))))
def Zhv : List Zi := Zn Ze 256 9 (unB 61 0x2f01060204033e40000830102019f2004180810240e6500a021004080664d2a0108020403324028b030102019920bc041808100cc9a020ce404080664d0106022e04033240083010204819934041808102c0cc9a020c04080618648050106020403586850083010201ac2014280408100c99 15)
def ZpC : List Nat := [3771,2088,12345600,1688,12389090,4014,324,2734,15708672,2283,841,2291]
set_option maxHeartbeats 0 in
lemma ZpD : Zc Zg Zhv := capStepP ZpC (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 759 (unW 0x1fdfd1e201dc2203e3f19c3252a0fcffcf010115b5bfd225b15b0103013220e0dd01fd1223132fcf213dc229cdc25d2a005b5bfd225b05b0502200e3fdd00fddc22042f02fcf200dc229cdc2a2f2a015b5b0225b15b012c1b79df6041ef020dadf22c1002c10220e0dd012c0010120105b1e2102c1e24c4c2c3e284f22fcf25226af2041ef0e23d225f0528d1e2eb20970001ffd6f000e23b221c2ab3220323b232c24c4c2c0e23584ffcf06af2041ef23d25f8d30ebd6f231c22c20124c4c8d223211e3f9c0df2a0fcf2016af5041ef0e23d125f0128d11fc020e0d6f010212fd30b3df134041ef287f132c10228d1dc22319c3252a0fcf10116af2041ef0223d125f0138d13220e0d6f012201231322132c14c4c8d1211220e6f17c0dfafcf16af2041ef13d25f25f2125f25f18d10ad6f10b3df11f5ff5f1150f2c14c4c8d1e6f13ba2110e211fcf16af2041ef13d25f25f125f25f218daa4fa4f01d6f2e1dc229cdc252a016af2041ef0223d125f012c10228d1010220e0d6f0108d10120101e2102c14c4c8d1e6f9c5afcf16af2041ef13d968df012110e2118dad6f0100e19c112c04c4c8d92faa5f5afcf06af2041ef03d25fa8d08dfceb81f07041efd6f02115f315f0e242f1e0100a00132c30334c4c8d339f0e39c09c34ab39c00c30035b5b0035b05b09c038d030309c00d6f0e03300e31e077f77f000e32c34c4c8d3b1e330f6411ef9c51f9541ef4e2bdfe2bdf39c0c5308f08f55b5b40e5bf1f9c8d3fcfc42f15f9ca5fd6f2e377f77f38d28d2cb2cb22c28d28d26411ef6411ef8d29c9ccb251f9541ef220c0c8d2c5f25d33c3c5525b5b225b5bf1f49ca6f00f28d2a2f3fcfc5515f229c4a441ef970001ffdd55f47f228d0e21c1c7e2 80))) (by decide +kernel)
def Zhw : List Zi := Zn Ze 256 9 (unB 61 0x501062004031f40287008102018fa014042008100c7da14020c0408063ed9b01060204031f68700888102018fb404204408100c7d0020c480408063ed0106200204031f40083010204818fa0140418102c0c7da020c040816063e805010602041b1f68083010201860fa0a8041808100cf9 15)
def ZpE : List Nat := [3771,2088,12389090,4014,10248450,15708672,324,2283,2734,81,1267,4028]
set_option maxHeartbeats 0 in
lemma ZpF : Zc Zg Zhw := capStepP ZpE (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 673 (unW 0x1104c1b2f01101f1f1e0f111d0100e1010108d10100e4f100c01e6fe6f00a19c0a1f2f0a0d57dff5f6141ef0f2ff2f00a004c4c8d7039f40880df880df8bf41d4f1f439f405d007039f405da2f08d008bf88f04e4f0d60001ff0c00880df004902d40a92d42d077f77fd9f0e0404c78bf440280df280df18f4405d0040705da2f08d0040eb8bf18f0b60001ff0c00280df0040490bc92d42d0e041efe041efd9f0e0380df44c8bf440430ff1f380df97fa5f40d31ef0d31ef4f1f505d4f1f5d8d0fcfc070001ff15ff1fa5f0c440499c94477f77f40050cdf4c009b400f1ff1f44f1ff1f441d2e08d00fde4f0c001c9c400f241eff241ef04c4c8d00e80001ff0e04039f40041df1f40e08d88f0370001ff00e4f0c090990077f77f04c40e80001ff0e0404018f008deb0170001ff0018f0c00e900e041efe041ef053e0f1f44a6f01d01fe08d0e4f000c2e090e0a91e077f77f0e04c4004e0f4e0f0e0141a2f041e018d1e00c9141ef9141ef0949df31ef9f5ff5f0df31efdf31ef093b00f1fab180df9b01d025f00167dfde0e4f3e08d1e090a93e077f77f0e01104c13b0197cdf101968df11166df01101f1f113b01d108d1010004fdf0149f0e4f01001010a0e0f5ff5f00f2ff2f0e04cab012d15d0370001ff0b541ef00a541ef0e0e80001ff48bf03b08d004241ef2e09a910f5ff5f077f77f1e04c052e0f1f44501d9e08d0e0f1e0e4f000c5e090a91e077f77f004c50a5fe60001ff1d008d08dfceb49f09241ef0c0e015f3bf15f48bf0b2f00c00c009a90077f77f0df31efdf31ef02201dc2e0f203aae3f19c3e0f25a0001ff2a06afa041ef0223d103d3da10301e0f3220f2f00d6f012201223a133d2213 78))) (by decide +kernel)
def Zhx : List Zi := Zn Ze 256 9 (unB 69 0x1060204030d75402870081020183a22014042008100c1d11a14020c0408060e8880001060209030744402808301058183a2200014041808100cdd00a020c040806186e8000501060204037440000008301020194a00004184408100ca5000020c4804080652800010602040903734000280830102438fa0001404180a180c7d 15)
def ZpG : List Nat := [2283,2368512,15708672,3251,4014,422,4091,2367744,8,388,1787,844]
set_option maxHeartbeats 0 in
lemma ZpH : Zc Zg Zhx := capStepP ZpG (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 672 (unW 0x3b00ab990df811df003d003c0e03c00fc0fc2e0dd6e03cf0c75df6241ef0073f020d1f2d1f0e04d2df0e0dd0dd02007030df85d00878030df6d08211df1788ffc00818050f050f7af7af12201d1f2d1f0e90001ff030df02a22df00b002c7bcbc85d008d20df878bc111dfbc0fcfc09d080801cbc50fbc7af7af022003bf2d1f2d1f0bc922dfbc00b00cb751f58311df030df9cfc89c7af2ab6832dfd1f9c4b3b00abb90df511df6e0fc0fcbe0ad31ef0995df7af0073f020d1f2d1f0e06f1df0e0f10df0e05e6f9cf2ff2f58086de2fe2f011df81fcfc1e0803d50f050f8d96df7af122f00164f1d1f0d1f0aa1df0752dfe91df2e09b1e02d330df5d000c050e0800c044fdf00c00c04241ef0e060fc6fc060060c0f4f02241ef63e0909008690065e6fa5f38edf38edf50ce3f0080c44fdf0e0c1d4241ef6fcfc00c2241ef62241ef00f000f615f2d15f6d4f0660c00c2241ef62241ef0991d8990992e052e04e4f450e4f00c0e03d003c0e03c3c0028f06a4f0608b6049f5f141ef613f00c0600900900909663c090e063bccf0ab1af55fccf03d01af3c0e03c3b01af0e04afdd0042f0e0e3f000c0e051e01af2e041d442f01d025f00167df00a0f8041ef5e0e3f1e01d00c9e00c0e0501011af10e01480df142f1e0580df13d113c010c0c010103c1012e0100dd01e19091010c19103b00ab1df80df3b01d03d003c0e03c3c2e0387df0e00c7df2541ef4e01d0dd0000f2e0909003c1e003f03f4e052e041d4501d00c0e025f00167df0e0a0f08f7e01d00c009141ef9141ef0077f0f241ef077f077f08141ef0d17dfdf31ef00d96df77f3e052e041d40c0001ff01d00c0e025f0e0167df0e0a0f08f6e01d00c5e03d0d57dff5f6141ef0dddd0e0 80))) (by decide +kernel)
def Zhy : List Zi := Zn Ze 256 9 (unB 69 0x50a0106020403120740000830104818903a0140418082c0c481d00a020c040818240e8000106020903250740280830102019603a0140418082c0cb01da14020c0408060f1080001060204030d764028700810201839da014042008100c1ceda14020c0408060e768000106020903073b4000280830581839da0140418082c0c1ced 15)
def ZpI : List Nat := [2088,1267,5267712,4079,15708672,15956354,16,2731,3961,2283,942,2734]
set_option maxHeartbeats 0 in
lemma ZpJ : Zc Zg Zhy := capStepP ZpI (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 525 (unW 0xcb5cf51fe3f19af6a5f3b0630ff1f93b01ab142f0a01101010159f0e0d4f0e0101212001e4f0e4f0470001ff10101e15b05b1019100dd9014c1aa5da0e128f59fac5fa0101e101001101e13d91991dd914c5aa5f5a50071fa5a28f28f00f59f59f60066ebeb49f09241ef06609a9a969903b01ab13b0a011010510159f0e042f04cf04e31ef001212001e4f0e4f0c5f1e15b05b101dd10099014c1a5a51e1600f200f616226612e914c1aac5fa0e1aa2f1000f100f0e102f40f0e13d919dd991cb751f5821df5a0df2932df2f1f3b00f1faba90df8af01d03d05b03c05b05b03c3c3e0e4f00dd05b2e0b74dffe31ef003cf0e0d4f2e2df002060f21e05b05b03c23c2e04c4c8d0171df1f5a0df5d0075a0df0bf05dc11df193fe4f1e0f5ff5f177f22012200942df5a0df020e04c7018f5d000bf75db11df0eb18f001c3041ef3041ef02141ef220042fd32df020e0cb797f18f55d5a0dfd11dff5f2932df23b00f1fabc90df321df01d9e0e4f4e03d0d57df8241ef0e0dd00d4f402df002060f27e01104c13b01100e13b0101010049f0e4f0102e13d0f5f1dd10e0a100a100a022f00a04cab012d15d05000bfa11df3e03df5ff5f1f5fdd22f0019b5b1df0102f2e0 57))) (by decide +kernel)
def Zhz : List Zi := Zn Ze 256 9 (unB 69 0x50e010204030c0740280840102018603a014046808100c301da14020c040806180ed1c01060204030c0768b00830102018603b404188008100c301d000020c041206180e80106020409030c0740280830105818603b4041808102c0c301da020c0408a806180e8000501060219120740287008102018903a014042008100c481d 15)
def ZpK : List Nat := [487,2283,15581696,4079,2367744,15956354,16,8,2731,942,2734,1267]
set_option maxHeartbeats 0 in
lemma ZpL : Zc Zg Zhz := capStepP ZpK (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 459 (unW 0x92fb5fa5f92fb2f450dfa2fb5f92f71f92f160001ff450dfb5feb93ffa0001ff0b831df2122b5fb5f92f93f293ff52df05d199450df98cf9c7f9910b5f830df1341efb2f830df9b10fb5f9b9be50001ff830dfebeb0911effa0001ff1341ef0b731df2830df060001ff2e52df0ba0001ff750001ff99830df1c99970001ff450001ff997b0001ff0b5fa5fb5fb2f730dfb2f6d060001ff6ebeb561df6626e50001ff6d52df06699730df50f9450001ff997b0001ff6cbb5f97f1341efb2f3b92f941dfeb8811ef30f2a1f0e9b5fa5f151df6d6deba241ef060001ffb52df99a2fa5f051df71feb524df16a32df20c141ef1e0f55fa8f840df0550df09f5f9950f9b65f0a5f2da3f290001ff65f00a3f0e0f50001ffeb011f0eb03b0001ff00031df0502df2d211f60f28a0001ff65f1e0b50001ff11f5005b05b370001ff090450001ff00997c0001ff370001ff005a5f64f0a3f0e073febeb00631df0e03e1df260f2f90001ff1e0560001ff111f011e9009910abe6fab9ba40df5840df71f560001ff840dfebeb50ba20001ff0011f0001ff102f40f820001ff00b2c0001ff0b175f75f840df3d909f7f99105e80001ff0b5f470001ff002f01060e9830001ffe0f09c0001ff0997af11013b01019cab13b0e08b8b0108b10e050106eb160eb649f0e4f06f4ff4f02e1668df0f4f1060115cf9c15d0e19af0e128f8b59f8ba4f8b8b93f8b4af42f102121193f293fe4f0e4f19919198b115cfbc84f3b00a10df5cfbc3bbc28f8ba4f8b8b5cf8b8bbc4af89f00200225cf18f018fe21df9901cbc9bc8b00 73))) (by decide +kernel)
def ZhA : List Zi := Zn Ze 256 9 (unB 69 0x50a010602042d030740000830104968183a0140418082cb40c1d00a020c0408a8060e8050106020445030740280830102018a83b428041808100c541d00a020c0408069a0ed1601060204034d0740002808301020d83a014041808100d301da020c40040806980e80501061802040c0740280830102168603a014041808780c301d 15)
def ZpM : List Nat := [2283,12389090,2096,15694210,12345600,4079,8,2731,1364,4,422,4014]
set_option maxHeartbeats 0 in
lemma ZpN : Zc Zg ZhA := capStepP ZpM (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 578 (unW 0xe90df51f9b814b9c173f26f8e60001ff4bf241eff241ef7af3b01ab1d9f002c11010101212180f1e018a0001ff0210108b159f0e0e40001ff0e01d6f0e101dd0ad31ef1995df7af002cfd1e6f9cf2ff2fc7f8181e2fe2f182e1e60df01157a0001ff181881828f8b59ff2f150001ff01081d6fdddd18d96df7af12cfd13b851181e2f88121122010868081611e241ef7af2cfd511d3b850084be2f885281df121332df0e255f080886808060b8f103f103f03f07af2cfd92f3b852a0df3b871fe2f884af63e31ef6568682692f62266260068682a0dfb8f03f550f150f50f63b51f9b8971df92f9c3e31ef82262df8b8fb8f50f2cfd030df3b850086de2f88371df687f3e31ef87f6068682c22c687f087f6d1f2d1f6b22df6006868bd31efbd31ef050fb8f50fc541ef50f50f03f7af7af150ff241eff241ef250f50f62c3b1d9b6d83e31ef87f82c87fd1f08c141efb8ff241eff241efb8f2c0fd0e03b1e0abd70df3b008050e080d70df0e2f080803b00606060600860e0b8f2e003f0050f62cfd5583b0086de2f88861df6ebeb0686826caf6d1f2d1f6f2f0f2f60068680b8f03f150f150f50f6e0fbc5581f2f8d1ff2f08f5f50f2cfd9b2d00ebeb81f81f9b850084e2f88500881fe3f81f28f8b59f59fa2f0e080b8f003f81f03f50f50f02cfd53b850084be2f882d00eeb0086828f8b59f59f9b0e080f241ef77f7af7af02cfd558851df00871fe2f880b6ebeb06868062d6d52df0660b8f03f5b50f8050f050f50f6 69))) (by decide +kernel)
def ZhB : List Zi := Zn Ze 256 9 (unB 69 0x5010611020b030740280830c01058183a014041880082c0c1d00a020c043216060e8050106020f0b030740287008102058183a014042008102c0c1d00a022e040816060ed0a010602040b030740000830104858183a004180810242c0c1d000020c04123a060e801060204091d030740287008102168183a01404200810b40c1d 15)
def ZpO : List Nat := [2283,12389090,4079,12345600,16,5267712,2921,8,2731,4,422,1688]
set_option maxHeartbeats 0 in
lemma ZpP : Zc Zg ZhB := capStepP ZpO (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 579 (unW 0x2c9b0d60001ff10010e012d13bf0508084e2fe2f3c0001ff80f30001ff4e080d541ef8041ef018041ef8041ef0850f2c9b02d100100f2f9c59c8084e2fe2fcc0001ff828f59f81f630001ff7041ef0e080100802c1e1e0f1e0f109c3c0001ff8181e2fe2f181861df182df10811f5ff5f150f2c59c3b0a2f10010e0d91df00b62df4b020df03b01ebeb1e060d6fdddd050f00150f2c59c3b03b10010e0d91df00ab4b952df00c0001ff001010e01b0001ff310001ff10e0100102c102f9c11650001ff1140f11f0f113bf73f121220e122193f6a1df1082df10110141ef0141ef103f03f1150f2c2c02fbc84fd7f9b570df950001ffa8fec40f02f3bf2b1df02570dff32df2ebf10001ffce0001ff931dfc7f472df0410001ff570dfb8f1c3041ef3041ef0550df50f2c2c19c02f1650001ff1e140f13bf73f121124a1df1e72df1011b8f3041ef3041ef1150f02f51f84f650001ff01f0f3c1df22d72dfb8fb8f03f9b29f19c2d1410001ff29f02c1101001de0001ff12160f27d0001ff29f010122f1010e0341df01d4f372df00510001ff1e1010022f1470df11019c511010012c11260f21e1010101b8f03f03f0e150f9b67f19c2d1010001ff67f02c1102c1001f0001ff12160f23d0001ff67f01010e089f0131df1d4f272df00810001ff1e1010022f1470df11019c3b110100112c2c11260f2110110101b8f03f03f0e150f2c1e90df9c185d118184b111d81d1212a2fe90df1193f293f11d8a0001ff1d81828f93ff40001ff0b1081b241efb241ef11d77f1d7af7af12c2ce90dfbc84f83b008c9f8e90df9d89d9b20030f230f242fe90df009d8a0001ff9d80828fe90df9de51df9d0b0080f241ef8141ef9d2141ef9d7af7af0 80))) (by decide +kernel)
def ZhC : List Zi := Zn Ze 256 9 (unB 69 0x501060213030740285008301098183a014041808104c0c1da14020c040826060e80005010602770307400028083011c0183a000140418442c0c1d0000a1c020416060e800050108020b030740002808b81058183a014280418082c0c1d00a54020c0416060e805220106020b0307402a0808301058183a014580418082c0c1d 15)
def ZpQ : List Nat := [487,5267712,15708672,2283,4481280,4079,3771,1787,8,16,3961,4091]
set_option maxHeartbeats 0 in
lemma ZpR : Zc Zg ZhC := capStepP ZpQ (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 724 (unW 0x11ec1f0fec1ec1f0f13bec4a0df81cb890dfcb18121e2fe2fa2fec818f0f22f1ec8d1f0f1ec4a0df5d1dfab41df03d1df81890df2e194a0df91e80001ff81dd1311dfeccb1cbf0f53bec4a0dff0f30ff0f3b8cb890dfcb822f0fe2fe2f9b88f0f8ded0001fffcfc1d0001ff30fa5f4b8890df1821df55f998dd13b1970001ff1e1ec13b12cb1cb10e211218da3b10619919cb3b4afd9ff0fcb22fc11019af01019af1ab0001ff00818d08d18121e2f08180840001ff108d1010e0a0208102e15b05b108191011013b0101ab13b00815e0001ff0018121e2f0818022f128f08d10159f0e0ac10001ffa00b0e08102e13d09105b981910011013b01001010010111d1590001ff01d108d1010e0a0a0e01d102e1a0f0e05b98104fdf1040f11f0f1ec102f40f02ff0ff0f181970df18802f40f02f18122f0f1ec8d140f02ff0f93f17e0001ffa841df73fa72df0b060001ff81970df0e1902f2c1df11915d64f5b981dd1211dfd7fec40f2c02f02f40f02fd7fbc570df3bbcec8d7f570df570df852ecd7f8d570dff80001ffec40feb02f4e0001ff9b741df73f972df0b5f0001ff8c21df570dfd7f570df89fec40f3d02f9ba1df5db11df5b98d90001ffdddf0001ff111df1140f2c102f40f1ec15102f40f02fe2f1f60df1e2f121ec8d173f140f02f7e0001ffa641df73ff90001ff952df0a1dfe2f1f60df2e13d02f915d64f165df9e2f1dd1011df0cb1cbf0f02f540f0f0f30ff0f42f8870df822f0fe2fe2f3c0001ff88d0fcfcfa0001ff30f941df73f772df4b8870df109b1df3d9d11df5b98dd14af0e1011e0f01e0f5818e0f2e0fe2fe2f188d0130fa01080e13d9125f98d6f1cb1cb102f140f1130ff0f11eb1df81f0f11e2fe2f188d0130faba0001ff12b81e13d9125f98dd08d18d87f00f0f87f0aac60001ff87fba0001ff80880850001ff01887f287fe2fe2f4af88d5341efa0e0801087f3d905b98dd1150cdf10a90001ff1770df151e60001ffc5f9c0001ff818812218812e2fe2f188d1fcfc371df87fa282df1081a341ef3d1125f18d6f 95))) (by decide +kernel)
def ZhD : List Zi := Zn Ze 256 9 (unB 63 0x2a01060209030740be020c0412060e8104041808240c1d00b008301048183a00106110209030740020c780412060e8004186008240c1d000831001048183a00106021909030740020c048c12060e8038040810240c1d000840102048183aa010602040903076c020c040812060e8418800810240c1d 15)
def ZpS : List Nat := [2283,3251,15694210,15708672,2368512,1267,844,2088,4079,942,2921,1428]
set_option maxHeartbeats 0 in
lemma ZpT : Zc Zg ZhD := capStepP ZpS (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 649 (unW 0x2201dc2e0f200360001ff1dce0f2e90001ff2010221010e01030f221e01220122010ad31ef2d6f102201dc2e0f200360001ff1dce0f2e90001ff20b79dfed31ef020dadf21ed31ef010e01030f221e0ed31ef11e20122010ad31ef2dd102200dc2200aa360001ff0dc2a6f23e0220e0ae31ef213bdf20a4f0e0a4f3e0220e0ad31ef2dddda4f002200d4fdc690df22b90001ff11d1dab460001ffabdc2f6f201e2012210101fcfcab5a0001ff02200051df01022010ad31ef2d6f103b1e02020e0ab1d180df102dfce0f61dfde0ad31ef09003b1e02020e0ab1df80dfef1df00ed31ef0e08d00c7dfcd31ef5e0d61df2e000f3e023e0ad31ef0dd003b1e02020e0abecf4b0001ff5e04e0001ff2e0a4f0e08b0361dfbe0ad31ef0dd0e0d60001ff150df1590001ff1e0f2e0f121009cab18f1df150dfa011012122f1001010e015a90001ff0af41df0115b1167df10d57df8241ef00c35df9ad31ef19103b00abecf42f1e02022e0ac5fa5e0fc0fc8e0d6f093e0dddd0e03b00abecf9b1e02022e0a760001ffa0000f0cb0000f0e0fc0fc2e04cf04e31ef4e022e0dddd0e060f2a60fdcdc0e260f1dc1dc2dc26e0001ff0ec0001ff128d11dc20128b60f093f20e41df0f1df0c31df1012903b129102291060f22450001ff289f01e260f76e0001ff09b42f022706c0001ff02260f0d41dffe1df0b31df0e09b221c09a6f02290060f520dc30f51f1041efdcb50001ff0cb0001ff0ab050001ff1dcdc2dc226f7e0001ff9cf90001ff9c0cbcb1dc9c0fcfcc00001ff30fee1dfa31df10e3f99c99c2920b2f1011d1dc5fab9b0e2011221012211fcfc00111c12f241ef11e0f2e0f209c2e1dfa110122f11001120e10a0119e541ef9f5ff5f1991950f 80))) (by decide +kernel)
def ZhE : List Zi := Zn Ze 256 9 (unB 69 0x50108200204030768500831001020183a01404195c08100c1d00a020c045c08060e8050106023404030740280830110820183b45804180884100c1d00a1c02043208060e805010802190403076850083010c820183a0000418088c100c1d00a020c042008060e800000e010209030740000008401048183a00028041808240c1d 15)
def ZpU : List Nat := [422,15710914,2088,15708672,4079,841,2368512,2283,1364,1787,2734,3961]
set_option maxHeartbeats 0 in
lemma ZpV : Zc Zg ZhE := capStepP ZpU (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 611 (unW 0x4c4c2c550df2d80df9c0001ffe0f2e0f280f81cfd80df7b0001ff848550df02f47f02f8800c0001ffeb0490001ff751df962df899d80df92b3df99550df3041ef3041ef0950fcb550df12251f7f1df814f0f89f5ff5f1b3dff5f4c370001ff21e80001ff2d1f2d1f03b0001ff9c8cc0001ff0084e2f0e8022f47f1880200001ff067041ef0800e9109094c1e6f1041ef3b0001ffa2110e2118e40001ff1181e2f0e81188222f11a06081991991294c92faa5f5a00f200f192f0e23b0001ff08ac0001ff00871fe2f88af7fa880291df6d17041ef260809a9a9910950cdf4c5d5a0df0a0df197fa5f2d9b1d22ca0df1002d0e21b0001ff08090001ffca0df9b0001ffe0f8e0f0bfe2f8857a1df188020bf2e4f064c0001ff8ca0dfe0f1cf5ff5f125a0df2077f2b0001ffa5fa5f202450001ff0bf8182124c07a4b2a2f102702200a8a0001ffa0ac0001ff0e0704b4b006e0001ff1793f0041df10090909914c4c2c729b0e022709b8a0001ff00ac0001ff0e0b20df0706e0001ff0eb0f31df0e01c90990cb751f503b2ba0001ffa90001ff04d1df4bf1fe31df93b01ab1af0001ff0a0110101014b10e0100b00001ff10180f001012e010e01e1909102119104cabe6faaba9b0360001ffa21e90001ff0e2ca0001ff00dc0001ff0e04b2e0a47fa0e022f0e0001ff10eb81f07041efa0e060d31df0e09a9a0991699060f2a60fdcdc2260fdcdc28e0001ffb10001ff28b60fdc93f2cf1df551dfde1df431df25b60fc90001ffdc25b9f1df310001ffad31ef2ddbf0001ff611df60f223b23bf222c60f8e0001ff600001ff590001ff22eb60fbf1df451dfce1df331dff7f223d60f5b8f1df310001ffad31ef2ddbf0001ff511df60f522026fdc230f251f1041efdc2d4f29c26f0db0001ffcbcbab150001ffdcdc2226ff1f9e0001ffb00001ff0902dfab200001ffdc30f2226faf1dfa5f251dfbe1df231df5d802df0921dff7fdc225b26f5b7f1dff1f310001ffad31ef2ddbf0001ff7e0001ff 92))) (by decide +kernel)
def Zfi : List Zi := Zn Ze 256 9 (unB 69 0x54f0a01060204030740017808301020183a01488041808100c1d00a38020c0408060e80528010602040307402a4008301020183a01438044408100c1d00a0210220408060ed0a0106110204030740000831201020183a01438046008100c1d00a0210300408060ed0a0106180204030740000831381020183a01438048008100c1d 15)
def ZmR : List Nat := [487,5267712,2283,15708672,15694210,4079,8,1881,2731,1787,81,4]
set_option maxHeartbeats 0 in
lemma ZmS : Zc Zg Zfi := capStepP ZmR (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 629 (unW 0xcbcbeb0001ff51f840001fff0f8141221dc2201dc2042df208180f0018122e2f281807b1df108d10fd222e0810e2122909109102cb1cb12121130f2118b0001ff8c10001ff11882f0f118f0f11e2f8818d0630f6a0001ff811210e928d18d92f2b2f2092f15f2092f9b0001ff82a0001fff30df0cf880590001ff6d1892f71f92fe2f886b1df8d26a241ef4b8f30df10670001ff0e921002a6f20090001ff5a0df0021d1d5a0dfe3f1d1d5a0df9b0001ff8fc0001ff0088020bf28805a0df0bf0e2f885b1df8d060e08020e01cf5f77f2164cdfd1fd1f2089f030df00cf760001ffe3f9b0001ff8fc0001ff0088026d28806de2f88300001ff8d265341ef08020050f50f7af02fa0001ff10270220170e1d39f8cb0001ff0087839f403bf1c0001ff18d93f0271df0e08090099192c72fa0001ff0e02280f09d8cb0001ff0084873bf1c0001ff08dfdeb0171df0e0801c09909cb7fa0001ff02297faa0001ff83bf43d0001ff071df93b00e101ab1032df0e01811af1e2f0818180f00180200001ff10fd10e08d11e081e190211910910022b0001ff102650df0220650dfe4ff2ff2f4b82b0001ff008650df84b40880b90001ff0188c0001ff28f8d93f761df0b00809099109902c650df22b0001ff0e0fd2fd280fbc82b0001ff00848650df880b90001ff0088c0001ff28f8dfd650df661df0b00801c9900990cb650df2b0001ff02251f5a0001ff873f488c0001ff081df4b93b00e101ab16e0001ff0e01814b1e2f08181b90001ff001808c0001ff10fd159f0028f08d10461df00b0e081e1909901191091001212550df1221e6f550df189f1df118188a0df1102f1188118d93f1c61dfa62df89919e541ef93b3df119f5ff5f1950f 80))) (by decide +kernel)
def Zfj : List Zi := Zn Ze 256 9 (unB 69 0x50106200219030740000008301118183a00014041808780c1d0000a020c0420060e800050e16020403074028a050081020183a01428042008100c1d00a5402100408060e805410108020403074028b008401020183a01428581808100c1d0000a500c0408060e8054f0106020403076a105008301020183b4fc28041808100c1d 15)
def ZmT : List Nat := [1787,15710914,8,15581696,15956354,3961,422,2283,4079,16,1364,2734]
set_option maxHeartbeats 0 in
lemma ZmU : Zc Zg Zfj := capStepP ZmT (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 551 (unW 0x2d009be0f4be0f00aaa2fad9f1015d4f0ad42dfa1eb01060a0c0c09db3df0c44fdf0ce97dff5f8341ef50f0c0c150f3b0b0ab4ba90001ff0ba004b0e0a860001ff00b0e00b005005b05b5d00c5e09b0e0a0f1f2d330df5d0a00b2f1e021e0a0ba0e06060eb681f0e4f060e060c0c3e00c00c0ca00600604b00ab0b0e6f0a420df5da6fa4b9b0b9b0ba00420df420df2d24b9b0b00420df000b0eb081f0b7041ef0a0e0b000b0c0c420df005003d00c0ca47f000c8a0001ff00b000e29a0df1280f1a0df2a11a0df2a1a0df15f80001ff2dcf9a0df6a0001ff121a0df11e20bc0001ff12128b1a0df193f1a0001ff0651df96f012e31ef2e31ef9a0df2121a0df03b3df101022cb2cb29c51f1041ef2dcf255f275d9f89f0e2f1f1c1df2742dfe71df30fa5faa0001ff9922a6f78b0001ff9f1f2cb2cb22c3e284fe25df6341ef2dcf2d4f05c7f89f1e218f3c0001ff0d71df30feb1341efea0001ff9922d09b1c918f20cf2022c0e2e0fbc0bcbc1cfe0f3d0001ff201e2810001ff08b8b030feb0992201c92287f2c0e287fbc0f7f87f4c0001ff200f80001ff0087f287f2db1df5341efeb09920087f1c92250cdf2c221a0df22bce90001ff060001ff4b0001ffaa0001ff29a0001ff0e20226c0001ff0671df87febe62dfc141efc141ef221c2b3df50cdfcb6a0df0e60001ff01a0dfaa0001ff230f51f97fa5fe50001ff5b0001ff51faa0001ff6a0dfc7f00a0001ff0e2f1f9b1df87f30fa5fd62dfc141efc141ef6a0df01c1b3dff1f1e089f0e051f0990001ffe50001ff5b0001ff051f005d0001ff1e05a0df1e08b1df9e0bd31efbd31ef3e01c0f5f1e02cb1cb201aa5b0001ffa020001ff11f0f0e1f1f116a6b0001ff99199f1fba0001ffcb751f3b0001ff7d0001ff4181df9e60001ffcbeb0001ff51f9a0001ffd4f7d1df49 84))) (by decide +kernel)
def Zfk : List Zi := Zn Ze 256 9 (unB 61 0x10602041d030d4830102048e8186a004180811400c350020c040806181a906020409030c0d400830102018906a0041808100c94350000a020c041e0e8050106020f0407402808301078583b40418083c102c1d00a1c020432060e8050108021903076850083010c8183b458041808640c1d 15)
def ZmV : List Nat := [2283,15708672,2368512,2367744,3251,4079,487,8,844,4091,1233,1787]
set_option maxHeartbeats 0 in
lemma ZmW : Zc Zg Zfk := capStepP ZmV (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 783 (unW 0x9b67f19c2d1f2ff2ff40001ff67f015b13c015b5b0012b0001ff12160f2f90001ff67f01010e0c10001ff05b13bde0001ff00850001ff1e12c0910022f19470df11019cf2ff2f55b3c5b5b0e1010011260f2115b010101991199193b01ab19b0015b13c015b010130f230f12180f1e011dc7f1d03cf03cf1a4f0108b003b0e05b1e1010c35df93cf1c75df6241ef009b65f00041ef2da3f38edf38edfd4f65f005ba3f3c005b5b1d0370001ff0fc11ffc003bf005bb20001ff5b09c0001ff2d211f60f2820001ff65f005d0001ff01cf0070001ff11f50e04af1d03cf0470001ff00a90001ffa6f0050041ef38edf38edf9b5b3c5b5b1d0a3f001d01dd4ffcfc05b05b0940001ff00ca0001ff260f273f1e010e08cf111f991d099099103b01ab13b003d15b13c05b15b03c1a4f0108b0042f013f00441ef00121200100e3f1e10103cf110e01213b01ab13b0015b13c015b01a4f0108b003b0e05b1012120010051e18d08d103cf1910090104b009b0b00760df2d4b5d0b000b000b0e00b760df0050e0f4f50e011019b01012d19b1e01012e013b001014b10e0100760df10e0102e106f006f1006f1011019b70f1e6f019c2d1f2ff2f9b70f0051010e0270001ff01760df12d14b173f70f8cf70f01760df2e1006f10010f4f06f73f11e6f9cf2ff2f511faf1e10100102e1f7f00e106f06f10e06f10704b4b0130df020df7020df0e4b80490001ff130df0b080020df0b80220b0b80260001ff0b08d130df8d00020df0b0fcfc93f0b0b00b130df0070c0b2f4b00ca6f0800b0e0b20df02c7020df7020df0bcc20dfd4fbcb20df8089fc20df0b08020b80020df0b809b460001ff0b0b08dc20df8d00fc0bfc00b0b09d0bc20df0042f0700c0cbc970001ff0800b0e0cbe20dfcb4b020df5704b30f9c51f1041ef4b64f9c85de20df4b8805d9f4b8224be2f885d460001ff4b8de20df8d0fcfc6fcfc30ffc4bb341efe20dfab0e3f0c0c9c84b0050cdf0042f4b05d1d1da6fab64f81cf10030df030df082e2f88e42df8d18d0fcfc6fcfc00a341efdb3df81 95))) (by decide +kernel)
def Zfl : List Zi := Zn Ze 256 9 (unB 64 0x104041808100c3500c4041808100c350004184408100c35000418f008100c350004186008100c350004190008100c350004180864100c350004180918100c350038040810240c350004200810240c352804180810240c35c404180810240c350419000810240c3500041808102c0c3504180810242c0c35 15)
def ZmX : List Nat := [2283,3251,15708672,2368512,3929,3191296,4079,2088,844,2734,1265,487]
set_option maxHeartbeats 0 in
lemma ZmY : Zc Zg Zfl := capStepP ZmX (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 621 (unW 0x2200dc2200360001ff0dc2a6f2a3e0220e0ae31ef213bdf20a4f0e0a4f3e0220e03cf2a4f002200d4fdc390df22b90001ff1ab460001ffabdc27c0001ff2a01e2012210101fcfcabe80001ff02200992df010222c04b3df103cf22c103b1e02020e0f1fab180dfab0001ff01d025f0e05b6e0840001ff0e0e4fbe03cf0e03b1e02020e0f1fabf80df8b0001ff01d00fe0a40001ff0e0e4fae03cf0e03b1e02020e0abf2fecf8b0001ff09c6e0e4f00a4f0e08b081fa40001ff7041efae0e4f03cf1e0d60001ff050df1590001ff1e0f2e0f12100aba1c90001ff050dfa0110122ff7f22f1001010e01564f0a53f014b3df11387df10b74dffe31ef00c35df93cf118d03b00abecf42f0a0e02022e0ac5fa00dd0dd3e0fc0fc2e013f00441efbe03b00abecf9b0a0e02022e0aa60001ffa9e0fc0fc03fe060f2a60fdcdc225b11dc2012260f1dc1dc2dc29a0001ff0d90001ff128b60f093f20c40001ff01eb0001ff0740001ff12903b129102291060f22f80001ff202270640001ff3bf01e260f79a0001ff09ba90001ff02260f0c40001ff00eb0001ff0940001ff09b221c09a6f02290060f520dc30f51f1041efdcc50001ff9c01dcf1f0dcf0ab160001ff1dcdc2dc226ff1faa0001fff1fd4f0fcfcf50001ff30f0041efeb0001ff940001ff10e3f99f1f2920b2f101c5fab9ba0e210e2011221011fcfc00111c129041ef11e0f2e0f20ab2fa22f2e10122f11000e10a0119e541ef9fe31effe31ef1991950f9b29f12da1350001ff29fa0110100ea0001ff12160f23a0001ff29f01010e0ac10001ff013bde0001ff00450001ff1e1010022f1470df121101a5b2dfa0e101000e1260f21101122f11a010101991199129 79))) (by decide +kernel)
def Zfm : List Zi := Zn Ze 256 9 (unB 61 0x50106020f042c8028700810201964014042008100cb200a022e0408065950a01060204032c80083010204819654041844082c0cb2a0210040816065900106020409035c8028083010201a92000380408100c3500002100408061a80a01060204030d415008301020186a17c041808100c35 15)
def ZmZ : List Nat := [2283,4079,2404,422,841,11321921,3771,1168,16,8,908,10381600]
set_option maxHeartbeats 0 in
lemma Zna : Zc Zg Zfm := capStepP ZmZ (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 531 (unW 0xf21df12ccb1e6fcb9cc8fa8b8b1af4f13c3cf4ff4f49fdd4cf100f0e170f01181cb2c1e6fcb40fa9c175f15b11d00f8b93fadd00f200f1220e193f293f1c1c8e21df2c2c40fe3ddfcb84f75f003df9d00f8beb9ddd00f200f600df321c1ce2f12c2c1e6fcb9c40fa75f19d00f8badd00f200f1128cb40fcb51f84f3cfc00f30f2d21df1900001ff119c003dfa1d2ccb1dcbadd00f10e21100f200f108fa0f956dff4f00f41cc21df956dfcbc8f00fb21df1900001ff119c3ba1d2ccb1dcbaddcb10e2112c11cb013b01e6f0cb19cab13b0a075f10113c13c01a0f8041efe4f0100f08b1a4f0159f0e0aa90001ffa013f00441ef010119041ef0e101e4f09441ef1150f0060f2a60f9cdcdc225b60fdcdc21d7a0001fff50001ff260fdc93f2cb0001ffa050001ffdddb0001ffe10001ff260f2c2cc90001ffdc27d2df1d721df3cf2fa2df911df60f2284f5289f2260f9d7a0001ffa40001ff590001ff22eb60fcb0001ff9d050001ffdddb0001ff320001ff2cf7f222c60f6d2df9d8af3cf2ea2df811df60f522026fdc230f251f1041efdc2e2bdfe2bdf55f29c26f0ca0001ff3c3cab060001ffdcdc2226ff1f8a0001ff9cf40001ff0eb0001fffcfcab250001ffdc30f2226f9cdb0001ff0041eff40001ffdddb0001ff520001ff5d6e2df0a21df2c2cf7fdc2226f9c5d2dff1f521df3cf2da2df711df2201dc2e0f29c9c00360001ff19cdce0f2e90001ff2a06afa041ef02d6adf2125f25f1d010e01030f2200a0d6f01222c2c0122011d03cf2102201dc2e0f29c9c00360001ff19cdce0f2fe2df2a00101102211d010e01030f2200a0dd01222c2c0122011d03cf2150f0 77))) (by decide +kernel)
def Zfn : List Zi := Zn Ze 256 9 (unB 62 0x2804180810240c4a5010802040b0312942804180810544a0050a0106040c12801438040810304a005010802040c12942804180810304a001060204090c1294041808102c304a00e0102040903258004200810240c96a010602040903258004180810740c96001060204090c259428041808100df2 15)
def Znb : List Nat := [2088,4014,3964,422,648,9990400,2734,3771,1787,11321921,2283,1428]
set_option maxHeartbeats 0 in
lemma Znc : Zc Zg Zfn := capStepP Znb (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 381 (unW 0xa31df400001ff810df51f84fcb11fb03df13f0115ff1f9c4d1c931df4cfd956dffda8f13f0e0f0bc040f4d8cb551f84f71f668df3fc15ff1f9c34d4da5fa5faacb71f4c3ba71f97f75fb03dfa71f00f8b15f8b6d8bf1ff1f6d6d0fc15ffcebf1f6df1f4d4d8831df4c71fa16fa71f71f75fa03df5b71fa00f8b16f8b88f8bf4f06d6d16f88ffc49f40a00df6d04d4d1c1c8731dffd4c4c2c16ffd410df9bfd75f5fd3de3f00f8b15f8bf4f024f24fe0ffceb0911ef40900df24f04d8cb16f97fc03dff4ffc8811ef4631df0400001ff0abfd3bfd903dfafdafda15f8b11f8b0e000f000fe0ffceb49f3e04d531dfa803dfa0ffd16f2e0431df1800001ff1b80dfa9c15b1a387df11a1a8b88f8bf2f503df13f1dd4cf102188f188f2e4f0e4f11c1c331df0500001ff0b80dffd84ffdfd3dbc0fdb80dfbc9bbc87f8bb80dfbc42f13f0dd4cf00e0f0e0f22b80df18f018fff2df231df500001ffb80df51f84f19c11f603df13f4cf0115ff1f9c131df11fd9caafdf2ff2f5dafd1a1fd387df387df187f8b8bf2fa303dfa13f1dd4cf10e0fcb2c0c7df01a011031df0500001ff0abfd3bfd5afda0fd387dfa5a15f8b11f8b0e04cf00e0ffceb49f2e04d8cb203df51f84ffcfc13f15f2f1f9c 58))) (by decide +kernel)
def Zfo : List Zi := Zn Ze 256 9 (unB 61 0x50a0106040b030ca8700810205818654042008102c0c32a022e04081606195011a02040b030c8830102048581864418081024740c3200a1c0204320825005010802190412a850083010c8209401404180840104aa2814020408062550a0108020403128070081020481894004200810240c4a 15)
def Znd : List Nat := [1787,8,4014,11321921,422,648,3771,4091,844,4,2283,81]
set_option maxHeartbeats 0 in
lemma Zne : Zc Zg Zfo := capStepP Znd (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 316 (unW 0x4d95a40dfa0f97f10f8811ef00f51f84f8411ef4b9c4d9841dfa40dfa0f16f71f81f0b00f40f88fe63df0b14d1c741df956df240001ff0b00f15fd63df0b40f4d1c641dfd7fa0f81fb40001ff00f15f40fc63df17f14d50f541dfd7fa0f0b81f0b00f15fb63df0b69341df492df613dfa0f65f81f015f29f000f019241df392df290001ffa0f065f81f303df015f67f0e01b441efb441ef06f06f041df106f06f17128f18ba4f1113dff4f13f13f113ff4f668df13f13f1f4f13f1188ffc0b441efb441ef1c1cf31df006f06f2c7bcbc28f0a4ffd79b013df0f4f13f13f0668df13f13f668dff4f13f13fbc0e0ffceb0bcb441ef06fe31df06fcb751f3b213df668df668df0e13ffcb441efb441ef06f06fd31df006f06fabe6fab9b0528fa4ff03df8bf4f03d3df4ff4f0f4ff4f60e0ffceb3e04dda0df850fcb51f5b5925dfc7f13f3670001ff15f9c4d1c850fcb16fe25df5b24f925dfc03df13f324f15f84f99c31df1700001ff150f50f810df15b3d15b18ba4fa4f88fa03df13f1012188f188f201211c1cb31df0700001ff050f50f810dfbc3d3d5bbc2cbca4f810df9dd4f9d13f0e0e0f0e0f22810df0bc003dfbc20 55))) (by decide +kernel)
def Zfp : List Zi := Zn Ze 256 9 (unB 63 0x50e01021e04030c8a0210043c08061900041808cc100c3200083010f048186400a01060409030c801c0204081206190004200810240c320008d01020481864a0106020409030cb8020c040812061914280418104c0c3228083010209818645010611020b030c8a020c043c16061900140420102c0c32 15)
def Znf : List Nat := [4079,747,8,713,11321921,2731,2734,16,487,1168,2283,422]
set_option maxHeartbeats 0 in
lemma Zng : Zc Zg Zfp := capStepP Znf (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 320 (unW 0x4d9d20001ffa51df9b71fae13df0ca81f6d6d793f6d4d1cd20001ff951df9b0ba2f713df0911ef0e24f99630001ff0851df0ab3b023dfa2ca5ba0c0ebeb81f1e02d14a3df011f0010c00c199501df0100001ff0ab3b600001ffa5ba2caebeb81f1e02d11fdf0001ff011f0e03e0041ef89faa3f97faa3fa2ca3febeb0eb97feb42fc60001ff9c51f297fe2bdfe2bdfa6f9cf1ff1ff13df9cf1f9c99b2fe41dfb2f792df65faa3fa3f5ba3f5ba2ca3fa65feb93f81fca0001ff042f503df2265f65fa3f93f293fdf0001ff0e13df1011c1cb2fd41dfb2f692df65f42f5b52c2c060001ffebeb0911efca0001ff042f403df4af2df0001ff0d90001ff50ff2df50f50fb2fc41dfb2f592df65f660001ff830dfa5ba2caebeb81f320001ff011f11f4af2993df011f11f011f9251df000001ff65f97f300001ff5beb8811ef30f26c9151dfa92df65fc30dfeb81f11fa8fef0001ff4da5fa5f913dfa0f71f10f81f3ceb51f84ff1ff1f9c4d9b41dfd10001ffa0f16f71fa81f3cebec4e0001ff4b68041ef08f08f956df165df994df0c40c5b4d94241efc20001ffa0fc3fdf81f0cb63df0c64d4d1c1ca2f441df2c2ca40dfdbfb60001ffd7f3a0001ffd7febebb50001ff0911ef1cf0e3ddfbc84fbc04ddf0330001ffbc0b463df0bbc 60))) (by decide +kernel)
def Zfq : List Zi := Zn Ze 256 9 (unB 61 0x50a01061104030ca8a0500810201865428042008100c32a5402100408061951c01080204030ca85008d0102018654a8046808100c3205e020c0408061952201060204030ca870088810201865404204408100c32a0234220408061900106240204030ca808301170201865428041878100c32 15)
def Znh : List Nat := [1787,8,1948,11321921,4079,2731,422,16,2734,713,10381600,487]
set_option maxHeartbeats 0 in
lemma Zni : Zc Zg Zfq := capStepP Znh (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 212 (unW 0xa5fa5fcb923df71f71feda0f5b49f6d97f18f0cc60001ff8cb97feb8811ef30f0c1c8cb16fb721efeb0911ef30f0c2c0df1c842fed323df6af3d24f0911ef324fe0f01c816f10feb0911ef24f0c50f8cb16f97f10feb8811ef30f0c1c0df50f8723dfeda6afa681f36e0f0bc0df080eda3faa3f5afcf0ed5ba0ebd1feb81f0e03130e2e3f1e018cb16f71faab23dfeb81f3630f3cb3df7d0df8623dfed71f5ba0f6d49f493f0c1c6d0df8523dfed956df24f0911ef0c50f5d0df8423dfeda0f649f0c4f0df080c5fed5d523dfaaed5b0c0aebd1feb081f0e07b3df1ccf050010c00c18516f81f0ec060a5fa5fa9ba71fedf13dfa0ced81f6d6d97f18f8411ef 32))) (by decide +kernel)
def Zfr : List Zi := Zn Ze 256 9 (unB 61 0x1060204093980287008c010206401404206008103200a02343004081951c01061802040c80000831381020640140419ec0810320020c300408121900501060204380ca80830c01020586540418083c102c3200a2814020806190050a010804030c80285008d0201865508280418100c32 15)
def Znj : List Nat := [422,1688,2153,4079,11321921,2731,16,2407,4027,3964,1787,10381600]
set_option maxHeartbeats 0 in
lemma Znk : Zc Zg Zfr := capStepP Znj (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 434 (unW 0xd61df04a2df050f50f3b00f1fabae80df38edf38edf3b0a005b0ed05b05b5b1d0a1e0387df387dfed001d0ad33dfa0e0ed08b0e4f0a1e000f008761df4c4a2f540df44c44ceb481f40e81f49bed4333df81f00f8b40e8b93f01c1c8661df4c4c2c4a2f240df40eeb4c240df49bed3d9bf23df00f8b8b050f50f8561df4c4a2f530df40eeb4c81f81f481f9bed5b4af81f00f125df125df084933dfeb4c81f81f5b925dfe441efe441ef8461df5400404c04a4c7f4a00a340df04ed0e03b00afafab8b4a33df48b000f08b340df00440df001df0804c4833df00ebedeb049f449f0ed0000f8b8b68b0361df01a2df050eeb4c81f42f81f5bed5b5b05b81fede3f0081f8ba7f8b0e04cf000f261df0740001ff04c5aa3ba75f03ced3d0aab00ebedeb6a00f8b8b133df8b3e0161dfab4cf23df994df400061df5faf4c81fa0fb90001ff4cf70f001a441efa441efa5fa5f4c4c10f9dcb10fcb10f9bed10f9d3c3cd9f10f10f4c10f4cc9f9d97f270001ff6411ef6411ef00f9c9c51f297ff1f9c1c1c1341ef1341ef9dcb10fcb10f4c4c2c9d10f9d0b10f10f9b9d3c3cd9f10fed3d10f09d30febeb4c270001ffe411efe411ef00f84f84fe25df230f18f84f1ea5fe6faacb6d4c9d10f38edfa6d97f070001ff1d3c3ca6ded5b6d0a97febeb4c6de411efe411ef00f84f84fe25df297f18f84fa5f0341efa23dfcbed9da0f6d4c00f51f84f 65))) (by decide +kernel)
def Zfs : List Zi := Zn Ze 256 9 (unB 61 0x501060204130315a8083010205818ac014042008100e7a0000a1c0204083700005010802041b80285008301020dc01438044408106e00a02102204083700001062402041b80000830102048dc014041844082c6e00a020c040816370050e010204031b80280840102018dd428041808100c6e 15)
def Znl : List Nat := [422,4014,2283,388,3251,9990400,1267,4091,8,16,844,1688]
set_option maxHeartbeats 0 in
lemma Znm : Zc Zg Zfs := capStepP Znl (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 528 (unW 0x4d03f971df03f3cacb10fa524dfa13f3c4bfc15fecac73df3c4b64d03fa2f03f84fa0f10f524df81fa13f4bfc15f40f9cad6f4b64d4d1c1c03f03f80a10dfbcbc75f03dbc28f524df3e0f24f9d24f9d13f0d6f20e0f3e0f2224f0bc24fbcd6f2d6f04d4d03f03f8271df0a00df0a00df40aa00df270df4a44aad70df40c0a2f0070d70df40a343df0e08b6d88f040a6d0c004d4d1c1c03f03f8171df040900df270df440900df900df49d40c09b00403d709b243df00e0f04024f09d24f0c004d4d1e03f8071df0cbf70dfcb4cb270df440430ff70df97f0e4f1f0c503c3c3b4443df0fcfc615f6d0c4d4d9d0df003f03f80e0b43df0e040d70df40040e1d40c0167df25f0a0f408b88f1d0c4d4d1c1c8d0df003f03f8040a43df0e040409d0c025f4956df40e0f9d0c5f0df003f03f8051e0cb004a4a43df0a00a2e00c1e0a0e0f4e0a00c0003f03ff61df074f03b00abae70df843df0a3e0a0e0cb0e0a0e0f2e0a3e08041ef8041ef08f08f03f03f8041ef8041efcb475f03c3d97cdfa0f968dfa0f166df166df4a0f0c25f167df167df4e0f04fdfa0ff4f00c4d4d03f03fe61df003f03fcbabe6faaba9b0670001ffa75f03c3da0f1e0c7f4270df0143df0e0f0a1e064d4d03f03f800a270df0ea6d0c00a0e06d88f088f40a6da13f00c02126d88f388f20a0ba0c00c14d4d1c1c03f03f80270df09d0c03d0e0524df087f4024f09d24f9d13f00c020e0f3e0f220b09d0b9d0c00c04d03f03f8cb270df97f3c0615f6d13f3615f71f0c 70))) (by decide +kernel)
def Zft : List Zi := Zn Ze 256 9 (unB 62 0x1404180811a80e000050106020443801428041808110e50a0106020403438014fc04180810560050106180204158014500408100c565140a01020403158014042008100c5650a010802040315942806cc08100c565420106020403159404184408100c56a010602040903158004180810240c56 15)
def Znn : List Nat := [747,388,3559,8,3961,2731,11321921,1753,422,16,10381600,2283]
set_option maxHeartbeats 0 in
lemma Zno : Zc Zg Zft := capStepP Znn (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 377 (unW 0x291df12c88f14c31efaa3ba75f11d00f200f160e2118ba4f8b8ba8b21268050f50f2c1e393fd70df3831ef0e3a03a4b53df3a00c30030301d0068b6a4f0e68b68b6a668b68181df50f50f332c33b0e393f33831ef9c51f3439c0c533c3c54f1f0e8b36a4f30f8b8b6d8b850f3b93f51f3c3630f6d3630f71f3e31ef3e31ef3b332c524df30801ef30821ef0e81f524df381f0c3b3c3c253df524df49f28f28f00f8ba4f8b8b524df59f59f38b8bebeb81feb8b8081df2c93f43831ef3bc50df43481f81f481f0c3b3c3c153df49f28f28f00f8ba4f8b59f59f68b8b81f681f08b0b0df10f8e71df10f2c10f9c9d9d10f0c0c0001ff10f10f9d10f10f330f49dd9f00f200f10f330f230f29d16f9d7203dffa0df851f3c300f30f10f1c1c8d71df2c2c10f84f9d0cd43df3d9d24f324f49d24f00f200f24f30e224f0b29d0b9d024f1c810fe25df3c300f30f210f50f810f51f3c300f30f6d9b0df8053df93f51f600f30f31dad0df893ff43df9da0f649f00f406f1f1d0cc71dfaa2dfa8f93f51f3c453df30f2c30df00f5a71df58a2df93fa3f3831efaa8fa1d2c1da3f11f353dfa11f11ff30df0e211f02a0a0100f000f1 55))) (by decide +kernel)
def Zfu : List Zi := Zn Ze 256 9 (unB 62 0x143804083c102c0e50108020f040b0394045c083c102c0e00106022b040b039404180840102c0e001061102090b038038040810242c0e001080204090b0380045c0810242c0ea01060204090b03800418f00810740e00e010204091d03800420081024740e001560204091d03a80418081024740e 15)
def Znp : List Nat := [4014,2088,1916,747,11321921,713,81,422,2731,2921,1168,2283]
set_option maxHeartbeats 0 in
lemma Znq : Zc Zg Zfu := capStepP Znp (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 329 (unW 0x4d9511aa0f70f4b4811efa14d1c1a1df4c5fd7b0001ff956dfca0001ffc8f4d1c54c1fdaa0fa199d441efd441eff91df119c440001ffa2caa0f02e15f0001ff01e18b8bac23dfa1101014d9d91df540fa0f017f81f101e08f8041ef8041ef5968dfa0f166df166df5a0f2c0a0f25f5b167df167df163df5b05b8b00a0f0e05b99c91df19b2df129fa9c0e1a0f610001ff12c11220e1221218b88fadc3df1011c1c9b891df9b5b2df29f84f956dfe40001ff02c2c0ef0001ff2267feb613df73ffb3df0003df1c1ca91df17b2df119c29faa0f610001ff12c2c112218babc3df1019991df6b2df29f51f84f968df22ae0001ff992541ef2541efcd31efcd31ef52c2c8c9df0e0c7df720001ff8c9df5b15b5b0c7df1ad0001ff387df387df1a0001ff8bd33df000c7df04cf000f99791df190f167fa9c15b15b5b112c10c7df710001ff1220e12218b88fa19c3df1011c1c9b391df9b0b2df67f84f5b5b02c2c0c5dfc40001ff0ef0001ff2ebe80001ff703df64feb3df0ff2df1c1c591df12b2df119c67fa5b5b12c2c0c7df710001ff1128ba17c3df1019491df1b2df67f51f84f5b2c8c9df226c3df 54))) (by decide +kernel)
def Zfv : List Zi := Zn Ze 256 9 (unB 61 0x2f010602040b03a8e008301020581d438044408102c0ea02102204081607501171102040b03800831201020581d438046008102c0ea02103004081607501171802040b03800831381020581d4041808d0102c0ea1c020432081607501080219040b03a808b810c820581c00418088c102c0e 15)
def Znr : List Nat := [422,4079,2283,11321921,2731,16,1267,1364,1233,2088,1881,10381600]
set_option maxHeartbeats 0 in
lemma Zns : Zc Zg Zfv := capStepP Znr (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 217 (unW 0xcc0df17b1df1cb16411efaa63dfafcf13c3ca0f012110e211a3c01016b1df40faa3c3ca0f3171f34bdd0df3b1df11710a0001ff0e4343df01ccd0df2b1dfb2f0a0001ff243df01c0af1b1df100a0001ff143df06f0df10b1df11cba963dfa13c3c11a0f00e1ccf01e1a3c0101511f2fdd3c04fdf448b81f01cea1df9b0001ff3c04ddff23df01c513c04fdf81f0d441efd441efca1df11cbaab0001ffae3fdf3c3c11a0f00e1750df01e18b59f28fae23dfa13c01019a1df763df00f40fa0f010f0105a11add04fdf74b13f01c5a1df3b463df04ddf13f01c51a04fdf13f0d441efd441ef3a1df11a663dfacbe3fdf3c3ca0f02e1220df01e1a3c0101 32))) (by decide +kernel)
def Zfw : List Zi := Zn Ze 256 9 (unB 61 0x5011711020b03a91008308810581c004184490082c0e00a020c043c16070050e0111040b03802808408820581c014045c44102c0ea14020c220816075140a0102040b03a85008401020581d4a8042008102c0ea44021004081607541010802040b03a85008b81020581d504045c08102c0e 15)
def Znt : List Nat := [422,3771,8,4014,11321921,648,1787,2923,81,1881,1692,10381600]
set_option maxHeartbeats 0 in
lemma Znu : Zc Zg Zfw := capStepP Znt (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 293 (unW 0xb041efb041ef08f08fdfbdf2c475f43ded3d4a0fc3fdf165df7cf165df8b8bd1f8bdd48bb3fdff60001ffc3fdf165df08fcb43d965df7cf8b6e0001ff08f08f8041ef8041ef43ded3ded4a0f25f5b167df167df45b0c5b8bd1f8bdd08b8bf4f00c5b4241ef4241efdfbdf5a8411ef130001ffa75f03ded3d0a0c00d0001ff0c44fdf44fdfc63df0c0fcd1feb0add0f4f00c61e0df06c1df1dfbdf1e6f1ed0ea11eda0f11d138edf38edf11df1f1d1d18bd1f8b88f8ba0a8b49f1e4f1d1c1c0e0df05c1df0dfbdf2c7e3ddf0bced70ed79d018f9d8b8bd1feb543df008b0911ef018f9df541eff541effd0df04c1df1dfbdf2c1e6f1aeda1eda0f9d118f9d8b8bd1f8ba0a8b0911ef118f9ded0df3c1dfcb7151f497f18ffc443df8811ef1b0df1c1dfcb51f3d2fc3d3df1c0c1dfcb40fe25df3d2fc2d3df3c0df1cfb1dfa63dfedbcbc3d6afd68dfe0f8b8b01ceb1dfcb40fbcbc3dec8b1d3df1cdb1dfd1f15f64fdd6a4df3d53df15f524df01cbb1dfcb40f51f3d2fc0d3df1cab1dfd1f15fadd6a4df3115f524df0 50))) (by decide +kernel)
def Zfx : List Zi := Zn Ze 256 9 (unB 62 0x1404186008104c0e5010602190413039404180a70104c0ea010602040913038004180810244c0ea01060204093d03800418081024f40e005010802047703801404180811ac0e0050e0102043803801404200810e00e50a010602043803800004180810d40e0050e0111020b038014042044082c0e 15)
def Znv : List Nat := [4079,2088,844,747,648,11321921,4091,16,3251,422,4,2283]
set_option maxHeartbeats 0 in
lemma Znw : Zc Zg Zfx := capStepP Znv (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 385 (unW 0x4d951dd401f2f81fdd04d951dd713ffc4d99b1ddc9f190d1dfeb2df2d51fa73df229cfc99fc1df1db2df112d11973df2c10e2112121dd019ec1dfcb2df2d51f5b673df229cfc99dc1df1bb2df112d3d5b5b11573df10e21121dd1014d4d1c1ccc1df050f50f2c4c4c2ca10dfbcbc75f03a10df5bbc20322a10df0bcd53dfbc9d0204d4d99bc1df12c4c1273df75f115b5b00f200f160e21121dd264d4d99ac1df1c00001ff14c2c1950df175f113d102eb0001ff112112210128f8ba4f93f333df13f100b1014d4d1c1c9c1df0c00001ff02c4c4c2c950dfbcbc75f03d3d0bc2eb0001ff00322950df0bc40fbc28fa4f950df0911ef233df013f000b0e04d98c1dfc00001ff950df51f3de90001ff3129c153df8811ef13f4b997c1df0d00001ff03b01ab10c0001ff003d1105b15b012c110101a4f0108b00033df013f0dd010018041ef8041ef1e08f4c2c475f443d497cdfa0f166df166df4a0f968dfa0fa0f40c5b167df167df45b25f5b5b48b93fdd404fdfa0ff4f50c5ba141efa141efbf31efbf31ef08f08f2c4c4c2c475f43d3d04ddf956df96adf956df0c5b25f5bdd404ddf956dff4f4c3df0c5b 54))) (by decide +kernel)
def Zfy : List Zi := Zn Ze 256 9 (unB 62 0x280418091810240e00106021004090380041808e810240e50a010602045a038015080418084c0e0050106110213038014500408104c0e5140a01020413038014042008104c0e50a010802041303801405e008104c0e50a0178020413039508041808104c0e53f0106020413039404184408104c0e 15)
def Znx : List Nat := [3251,4014,2153,422,648,11321921,4091,747,81,324,10381600,1881]
set_option maxHeartbeats 0 in
lemma Zny : Zc Zg Zfy := capStepP Znx (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 332 (unW 0xbe1df9c2df751f0b2f24c283df5bdd00ffc4cfae1df0aaf0ababa9b0fafad9f0e2483df03ded3da0f00a0e012ced0a01fcfc4c81f00a1e0dd009e1df07c2df0ababa9b0170001ffa090001ff0e2f73df03ded0e5b0a0e012ced0e00f0a00f00f01fcfc4c81f00a1e0dd04cf000e1df34f551f3ba0001ff312ed253df08f08f75f32c6af4ced336afa0fa0f6af3a0f0c5b3d5b5b6af167df167df35b5b3ddd36a4df59f4ca0fd6f5b08f08f2c4c475f43ed4a0fa0f4a0f0c5b25f5b167df167df45b5ba0f0a0f59f4cdd4a0f0c5b3b0dfec73f2d1df4c4cec2cecbcbcec75ffd0001ffedec3ec42ec322ec240f4cec4c15ff7fddc9f203df2b0df54c51f324cfc1c1cd9f1d1df2c4c4c2cecbc75ffd0001ff3edec42ec30e2ecec240f4c813dfdd024f1ccd1df4cece25df322fc4d0dfecbd1df12c4c4c11aeca75f11ed142112214caddc9f1ebfad1df4cec51f32fcab0df8d1df1ed51f1a0001ff6afed03953df7d1df14cdd32e0df6d1df1ed3b0001ffeda0f41643df 47))) (by decide +kernel)
def Zfz : List Zi := Zn Ze 256 9 (unB 62 0x280418440810240e00e013c02040903800420f00810240ea01063c02040903803804600810240e001081802040903a80418600810240e00106022e040903800418097410240e001060234040903803804086410240e001080219040903a80418086410240e00e010246040903800420091810240e 15)
def Znz : List Nat := [2056,4079,713,2731,11321921,1007,1460,2921,2283,3412,16,1267]
set_option maxHeartbeats 0 in
lemma ZnA : Zc Zg Zfz := capStepP Znz (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 426 (unW 0x93e0df002dfed2df702297f18f2b0001ff5b968dfcb743df993f0df0ff1df0dd2df027022038edf38edf71df1f1d1df80df5b0021d18d000c7df0a0001ff18b93f0043df00e4f1d8d1c1c2f0df0ef1df0cd2df0702280f18f9d3d029d0070c5df0a0001ff0eb0f33df0018f9d8d91f0dfdf1dfbd2df702297f18f7b0001ff8c9dfe33df99cf1df0ad2df02a50df0220a50dfe4f9cecf5b003c3c1e4f8d00bb0001ff01e4f0e8b93f81f633df0e08d1c1cbf1df09d2df0a50df02280f84f3d03c3c018f0bb0001ff0018f8ba50df0911ef533df0e08d9af1df05fa50df02251f84f3ccbc90001ff353df8b8811ef995f1df13d2df0e1e83dfa10e20e121121a018d994f1df12d2df0e1d83dfa10e20e121cbcb0c7df012121a011993f1df01d2df0a3fa3fa38edf38edf5af30df0e2b83df01da011da010a208d990f1df0ec2df07a9cecf2702200a683dfa7d6f01d01d8d01d7eb93f0a13f108d18d1c1cfe1df0dc2df0784f022709b583df0d6fd6f9d09d9debeb09d13f008d08d9ee1dfcc2df751f84f09b29c783dfd6ff1fcbeb9c13f8d99de1df0bc2df07a9cecf2702200a183dfa5b01d0200f01d7eb93f0a14cf101c1cce1df0ac2df0784f022709b083df03d9d029debeb09d04cf00 58))) (by decide +kernel)
def ZfA : List Zi := Zn Ze 256 9 (unB 65 0x10602236c040380000083010f0481c005028040810240e0014021004081207002a010802040903802f808401020481c010404200810240e8414020c04081207790a0106020409039f85008301020481c008804180810240e00aa020c04081207001c0106020409038007008881020481c000420440810240e 15)
def ZnB : List Nat := [3251,2153,1980,1787,4091,11321921,844,4079,713,422,2084,2283]
set_option maxHeartbeats 0 in
lemma ZnC : Zc Zg ZfA := capStepP ZnB (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 448 (unW 0x99d441efd441efc42df11fd9cfdf2ff2fc93dfcbcbfd2c2c4ce37df011fd1fd220df011fd5b10c10c0c11fd4cf2f1010199801df04f2df09b0fd02dfd230dfa93df0e0fd005b1e0fd3e0fcfcfd0fc04c7e04b0df2dcf7e1dfdcf5c2df51f0e275d29c27cbcbe50001ff29c4c24c8c0001fffcfc2b0001ff30fc13df1c1cdcf6e1dfdcf4c2df3e2e25df2205d23d84f0cbcb6a0001ff22c84f0fcfc2b0001ff30f4cb13df4c0df01c1c212df00f2df00e2e0f0bcbce83dfbcbce0f6af220e3dbc22cbc0030f4c9dd6fac0df01c1c112df0fe2df00e2e0f0bcbcd83dfbcbce0f0e23dbcb79df222c0bc0030f4c9d01c1c012df0ee2df024c4c2287f09d9dc83dfbcbc87f05b5b087f3dbc0087f2cbc524df22a4f4ca4f9da4fa4fbb0df9b02df9e2df751f0a0001ff5b3dcba53dffceb0df9a02df8e2df751ff90001ff753dffc9902df7e2df4c990001ff51f3c9a0001ffcb453df99702df15e2df12121130f211493df2113d2cbcb110130f4c99602df1bcf12121130f211b50001ff2115b2cbcb1cbcb12c8b3df0130f4c1992a0001ff3e1df2a0001ff1c2df29b20a3f15f20a3f293df01a3f5b01a3f2fcfc11ffcfc11f13bdf4c0ea4f995e0df0202df00e2df027022070e1d180df0e5b0a0fa90001ff1018b8b4c93f0943df001d01c1c4e0df0102df0fd2df07e0f0fd2fd280f9d9dfd5b5bfd7956dfa90001ff0fd2c0fd4c0843df009d0 65))) (by decide +kernel)
def ZfB : List Zi := Zn Ze 256 9 (unB 61 0x50e01021e04038028084010f0201c01404680878100ea14020c043c080751c0106021e0403800008301198201c014045c083c100ea44020c041e0807000050108100403802850083080201c01438040840100e00a021004200807005014702100403a85008301080201d53804180840100e 15)
def ZnD : List Nat := [422,4079,2731,2088,2927,11321921,4,1168,4091,1267,16,10381600]
set_option maxHeartbeats 0 in
lemma ZnE : Zc Zg ZfB := capStepP ZnD (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 458 (unW 0xd01df0f52df04c07330df2c7f10ed2ed7322000bdcf00ed0c00e63df0d1f7eb93f00a00df00f4f001c1cc01df0e52df04c709d2c7f0032ed2ed0b00b0b0dcf0e0ed704ddfd63df00ebd1feb09d0900df00f4f0050f50fb01df0d52df000f4c702c7f0032ed2ed0b00bea0001ff0e0ed7b63df6ebd1feb01e634ddf66a01dfa1fcb797fc7f34b2ed4bd90001ffb73df8411efeb4f4f901dfb52df7c7f371f71fed793df6deb66a9f0a52df09b012d1bd0011cbcbed0100e1ed0101121a4f01d1f08b08b0e08b108b11c1c952df04c70f02ae0001ff1032d1f2d1f70f017f0ed010101d1f0d1f70f0733df019bcb70f1311d1f3c3cd54dfdd0130fd1fdd1c1cbb0001ffa12df0720df0717f717f0bc720df1cfbc820df04a0001ff00820dfed070bc1d0001ff0720df0eb00bd1f0eb0b0b09d0b0313df0bb0001ff912dfe6fcb4bcb4c17f9b74b30f9c51f24b1cf9c5f0001ff03c4bed9c920dfebeb0eb30fd1feb4b71f213dfbb0001ff812df4c4be6f17f717f4b4b212217f17f3224b5f0001ffed0c4b001a20dfd1f17feb93f81f0b00b0b00b113df1c1cbb0001ff712df4c17f0720dfa90001ff820df2720df321a0001ffed04d0001ff040f720dfebd1feb0b0b00e0b00b013df1c1cbb0001ff612df4c17fe6f990001ff0e0b2620df325f0001ffed0040f620dfebd1feb81f0b00b0b00bf03df052dfcb17f4bf93df223ceb4b4b04fcb17f4be93df4b33ceb81f4b 67))) (by decide +kernel)
def ZfC : List Zi := Zn Ze 256 9 (unB 61 0x501b4022e0403817808301170201c0bc0418099c100e00a0210046808070050162023404038028083014e8201d45028040864100ea14021004320807522010602190403800070081118201c0000420088c100e014020c0446080750a0106028904038028083011b0201d428041808d8100e 15)
def ZnF : List Nat := [1787,1233,8,2731,4079,11321921,422,16,1364,1948,4091,4]
set_option maxHeartbeats 0 in
lemma ZnG : Zc Zg ZfC := capStepP ZnF (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 453 (unW 0x4d4d1c1c81dfbdf2c1e6f1f2ff2fec211275f13ced121d1f8bf2f01ec0df19981ed0e1f2ff2ffa3df2110e211fcf13ced121d1ff2f01dc0df19981cbed2c10c7df109cf2ff2fea3df10e211fcf15bed19811ef9811ef211d1ff2f9411ef9411ef014d4d1c1c8722dfdfbdf2c10f9d10f39d00f200f10f320c5a0001ff5bed9d64f0d53dfd1feb09d20b4d4d50f50f8622dfdfbdf6de6f338edf38edf0b00f200f6d320ce50001ff5bed1d06dd1feb020b4d4d9981dfbdf1e6f1f2ff2fda3df00f200f160e21175f15bed1d21d1ff2f264d5b0df072dfcb51f9bd1f3d4f20a3dfdd0ceb13f4d1cf62dfcb7e25df9b3d4f2d1ff93dfdddde94dfeb13f4d95dcb71311d1fdddde94dfeb13f99d441efd441ef9c0001ff830001ff220df7220df4b4b1e3cdf0114b101ed05b115b5b4b1010c121d1f08b0b093f100b01011c1c4541ef4541ef9c0001ffd12df220df7220dff80001ffbcb20df0b20dfe3cdf02c70bc6b0001ff05bb20dfed070bc663df0c02000bd1f0eb0b09d0b1e099d441efd441ef9c0001ff38f220df5704b30f51f14bba3df9c0cbcb14be3cdf9c03c3c15b5b4bed9c0c2011f30fd1f4b4d9401df262dfcb751fea0001ff34b2ed4bc73df0cea8dfeb3668df4d4d996c0001ffb12dfdfbdf4b52cb1cb30e2d90001ff0200c6f0001ff0e3ced0c63c3c1f20dfebd1feb4bebeb063c413df3c4d9062dfcb9a3df51fcb224b3c3cd54df3cebeb3c 66))) (by decide +kernel)
def ZfD : List Zi := Zn Ze 256 9 (unB 61 0xe0124020403800008412010201c02804189008100e01c022248040807001081124020403a9100830c010201c00038049c08100e00002104e04080700a0106270204038028700bd810201c0140421ec08100e000020cf4040807516010620020403402808401170201d4a8042008b8100e 15)
def ZnH : List Nat := [422,3444,1428,2088,4014,11321921,1267,713,2283,4091,81,2731]
set_option maxHeartbeats 0 in
lemma ZnI : Zc Zg ZfD := capStepP ZnH (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 598 (unW 0x99a2f9f0df8132df0111af1ccf4a44aa1af10a105b111af10c1210a108bccf88f0108b10a623df011c1ca2f8f0df8032dfccf4404074bc40bc280df0403d70c0200bc4c0001ff040ebccf08b009d523df0099df0df480df8f22dfccf440430f0cbcb14cb51f1449c9c0140c29c06a0001ff15f8b923df99c60001ff0bf0df0800401af10040e1d410e5b00c0a0f418b88f0b43df008b1d0c1c1cc60001ff0af0df080404049d05b40c0956df40eb0a43df008b9d0c4d98cb41311f2ff2f3c8b81f99d441efd441ef8e22df0114b1750df4a44aa4b10a105b114b10c15b0001ff10a108b0b88f08b108b10ac33dfa0b0b011c1c4541ef4541ef8d22df750df44040750df4bc40bcb50df0403d750df0c055f00bcdcf08b40750df0b08b000911efb33df0e0b0099d441efd441ef8c22df750df440430f0cbcb14cb51f1449c9c0140ca90001ff9c0553df44b15f8b59f8b8811ef44b4b4d4d99201df0804c02daf10243220140ee4f40c00e5b003c3c13c3c18b8b88f8b0a00df0049f4013f00c4d4d1c1c101df0804c425b3df003224040c05b3d03c3c03c3c08b8b40900df000911ef4013f00c99301df080500e1cb014a1df0001ff0a00a0e1010c1010a108b159f0e08b10a500001ffa0e019950cdfcb4ce541ef93b1f90dfc141ef0eb8f92210eb8f1b8f1ce6f0eaf5ff5f1f5f9c9cabaf2ff2ffafa9811ef15b1911eaf3d1b8f1a1a8b950ffdf241efb8ff2fadb3df4d4d1c1c8822df4cece3ddfbc3bc2ec3275fbe0001ff3d0bc240f8bebbc323df024f4d6c0df1c8fa3df3bce0f6afbc3d8b 73))) (by decide +kernel)
def ZfE : List Zi := Zn Ze 256 9 (unB 61 0x5420108020403815178084010201c000bc042008100e00a4402100408070051c0108020403802cf8084010201c01488045c08100e00a380234040807000530106020403829850083010201c16c28041808100e00a9c020c040807005b50106020403a91008308810201d47004184408100e 15)
def ZnJ : List Nat := [3964,422,2088,1753,4091,11321921,4079,2731,1267,388,2283,4]
set_option maxHeartbeats 0 in
lemma ZnK : Zc Zg ZfE := capStepP ZnJ (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 530 (unW 0x4d4dcb0df31c1c802ed0001ff0e34c233e0f84f9d9de0f0c003d84f8b3b53df3030feb9d670001ff32d0df31c1c801e2e0f3bcbcfa3df0ebce0ffcf26af223d25fbc38b8b08b30feb9d3dab1d0df1c1c8042df2fd2e2fd23bc4c0001ff2bcbcfd2fcf1e2fd223d20bc2c0001ff38b02fd22eb209d823df004d4d1c1c8f32df2cb3cb34c2320e3bc2bcbcecbcbcec75f9e0001ff23c3cec3c3cec3d25fbc8b324f30febb23df3c4d4d1c1c8e32df2334c2320e384f29d9d0b9d9d10f0c0a0001ff3540001ff10f3d84fa4f224f24feb9d4d4d50f50f1c1c802334c233e0fbc3bcbcda3dfbcbce0f75f02003dbc8b28b8b08b8b00eeb9deb4d4d1c1ce2f12cb1cb14c2120e1211375f123c3c13c3c13d7cf8b3130f8b3c4d4d50f50f8b32df23300f4c2320e320b6d30c193df36d6d139df0e6ebfb0df099801fd1cb311af3fd1313fd19b3df300c1211fd1310138b13fd138b1e010c0df3998632df3cb1cb3cbbe0001ff1e330f9c51f1439c0c233c3c149c8b36a0001ff30f8ba23dfd441efd441ef998532df3cb1cb3cbdb0001ff1e330f9c51f1439c0c7a0001ff33c3c149c8b3653df34b8b8b30f8bebeb4beb4d4d998432df2cb1cb3cb4c2323330f204b30c093df33c3c13c3c4b3d25fa4f3630fa4f3c4d4d9981211cb4c2121115f211375f12118b0e68b4d99e0df8cb4130e197f25f25f4965dfa0fc43df4d98e0df847b3df371f71f1d1d25fa0f6 66))) (by decide +kernel)
def ZfF : List Zi := Zn Ze 256 9 (unB 61 0x106020f0409800008301180204c014041844083c2e00a1c02041e08170050108020f040b802808b81078205d4280418083c102e0020c041e56081750106020f10040b800830107820485c0041808c010247600a288402040807005143f01020403802db1100810201c0158c700408100e 15)
def ZnL : List Nat := [1787,8,1884,1753,11321921,4079,16,3961,2731,422,2283,4]
set_option maxHeartbeats 0 in
lemma ZnM : Zc Zg ZfF := capStepP ZnL (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 429 (unW 0x6f06f400001ff08f2df09b012d1cc3df0e0108b0e013c103d1a0f049f0103c0e10149f0100106f06f400001ff07f2df09b012d19b0e0108b0e015b105b15b5b49f0105b114cf104cf14cf4cf49f010018041ef8041ef1e7541ef575f03c3d97cdfa0f968dfa0f166df166df070001ffa0f08b3c03c04fdfa0ff4f089ff4f34fdf34fdf3c3dff4fb441efb441ef06f06fa72df1170f118b175f113c3c1a0f5c3df13c1170f70f0e14b11b441efb441ef1c1c42f472df2c70fbcbc5eb3b75fa6f3c3d956df370001ff03c0860df1d3dfc9fb441efb441ef1c1c872df12c170f18b75f13c3da0f3c3df13c1e1b441ef06f772dfcb70f51f3c3c968df4b0d3df06f06f6541ef6541ef672df113b8b8b170001ff3c3da0f0113c1e1fc3df01e1b441ef06f572df5270001ff81f70fa0f3c0ec3df06f06f372df16f2df11470001ff8b3c3da0f013c1e1bc3df01e106f06f272df15f2df118cf8b1e5b15bcb2c0c7df01e17c3df0114d4da8f3db0df38732fd0001ff332339c9d9d40c735b5b45b5b9d335d3853df30f9d5b4d4d6b0df38742df324a0001ff332330ebc40c0cf333c3ce73df5b5b45b5bf1f28f38b8b30febebc9feb5b4d4d8b0df38112cb1cb1321175f1123c3c13c3c125f25ff1f8b3130f3c4d4d50f50f8542df20e326d6d0c593df5b35b5b6d5b5b6d5b5b1d326d6d5b 62))) (by decide +kernel)
def ZfG : List Zi := Zn Ze 256 9 (unB 53 0x143804083c1200a0210041e090050117020f04a85008301078254880418083c12 5)
def ZnN : List Nat := [844,713,487,2088,4079,1881,11321921,3251,3248,2084,10119456,1267]
set_option maxHeartbeats 0 in
lemma ZnO : Zc Zg ZfG := capStepP ZnN (by decide +kernel) Zt (Zm 173 808 0 (Zb Zj 209 (unW 0xb2f082df04c114b1010e70f4b4b100b1d1f08b0b00b100b1dc3df1ed0f4f114b1f4ff4f49f01011c1cb2ff72df0fdc9f04c0e70ffd70fe3ddf0860dfa2fbcbcfdc9f00b00fd0bd1f00b00b0b0cc3df00fdc9fed070ff4ff4f0911ef070f001c1cb2fe72df1fd104c170f70ffd1015fd10b70f70f0510fd1d1f070f09b1bc3df11fd1ed01b3fdfb3fdf0911ef0101b2fd72df0cb1cb4bcb4c70f570f04b30f6411ef51f14b55f9c4b0fcfc4b4bd1f4bac3df014bedf4ff4f8811ef382df11cb1cb1cb4c70f170f1130f4b11c5f1011d1f1e1eda0f4d3df8811ef 28))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZuU : List Zi := (((((Zhv ++ Zhw) ++ (Zhx ++ Zhy)) ++ ((Zhz ++ ZhA) ++ (ZhB ++ ZhC))) ++ (((ZhD ++ ZhE) ++ (Zfi ++ Zfj)) ++ ((Zfk ++ Zfl) ++ (Zfm ++ (Zfn ++ Zfo))))) ++ ((((Zfp ++ Zfq) ++ (Zfr ++ Zfs)) ++ ((Zft ++ Zfu) ++ (Zfv ++ (Zfw ++ Zfx)))) ++ (((Zfy ++ Zfz) ++ (ZfA ++ ZfB)) ++ ((ZfC ++ ZfD) ++ (ZfE ++ (ZfF ++ ZfG))))))
set_option maxRecDepth 16384 in
lemma ZaS : Zc Zg ZuU := (Za (Za (Za (Za (Za ZpD ZpF) (Za ZpH ZpJ)) (Za (Za ZpL ZpN) (Za ZpP ZpR))) (Za (Za (Za ZpT ZpV) (Za ZmS ZmU)) (Za (Za ZmW ZmY) (Za Zna (Za Znc Zne))))) (Za (Za (Za (Za Zng Zni) (Za Znk Znm)) (Za (Za Zno Znq) (Za Zns (Za Znu Znw)))) (Za (Za (Za Zny ZnA) (Za ZnC ZnE)) (Za (Za ZnG ZnI) (Za ZnK (Za ZnM ZnO))))))
def ZfH : List Zi := Zn Ze 256 10 (unB 61 0x50106200204030768083010c820183a000041808240c1d0020c040812060e8050106020b0307680830102058183b404180810b40c1da020c040806180ed0106020403120768083010201839db4041808100c1d1100a020c0408063ed0106110204031f40280830102019934a8041808100cc9 15)
def ZnP : List Nat := [2283,487,4014,15581696,2367744,1364,2368512,2731,8,4091,1787,1428]
set_option maxHeartbeats 0 in
lemma ZnQ : Zc Zg ZfH := capStepP ZnP (by decide +kernel) ZaS (Zm 173 515 0 (Zb Zj 1042 (unW 0x1101f60001ff550df121470df13bf123f223f121009bf01d3fab1e8fe8f1cf550df020f1b2f470df290001ff120f18a0df18b21ef020f122f47f22f120f20f00f7f10d8f1010e01564f0110001ff061df020f17c7c470df17c1082df17c19331ef17c0bb21efbb21ef007c195f2e03b1e0ab4b3b002052e02022e0d9f0e0990001ff2e04b4e07a0001ff00d8f0d8f0b0f0e0b0f1e0530001ff0e07c7c3e07c07c4e03b60f80fabdc9b60f80f5ddc60f80f4a0001ff950001ff5ddc60f80fdb0001ff640001ff6c0001ffd8f430001ff5ddc60f80f0d0001ff750001ff714df7c5b21ef80f0b0001ffc20001ff3b60f0abdcfaf60f05d0dcdc60f080f03a0001ff053b0dc0e0a90001ff0dc0e0440001ff4c0001ff0140001ff00d8f05007c07c55f07c7c80f0e01e22f9b02ff0f9bf22f22fd3f2df0fe8fe8f5d02fe60df20f0e22f20fc5f2f0f8b21ef8b21ef5d02f20fe60df22fd8f22f9bf0f02fe60df6a0001ff600001ff3b5d0001ff0bfa0001ff20fc40001ff69f69f0e22f9bf0f02f91fe60df7c8b0001ff5740001ff7c20ff80001ff0b0001ff440001ff11019b02f19bf01d3f2d1e8fe8f9b02f022f1522f270001ff1a6f1f0f102f0e60df1d4f640001ff002122f11c0001ff12156f21a0001ff02f010d8f1010e0b50001ffca0001ff06e0df13b561df00b50001ff17c7c22f2e17c07c1007c7c470df11011013b0101ab13b0020f1500120f14b18b21ef020f120f03b121d8f0d8f101212180f1e0112fd4f12f020f020f141cdf0d8f10db1f9f0e03b00b0e020f17c7c02e17c07c11e092f009bb5f09bf0140dfcf21ef2d92f6cf6cfa2fb5f020f05140df5020f092f92f8b21ef020f012f20f12f05370001ff0d8f140dfd8f6b0f060b0f6590001ff00b020f710001ff20f620140df6b7fbd0001ffb7f2d2656f2710001ffb5f066e0001ff0590001ff020f170001ff20f67c7c140df005007c07c4af12f0670001ff067c7cf7f3b0611013b0101ab13b0020f1500120f19af18b21ef020f120f05141cdf0d8f60db6f9f060a8f655f0e021d8f0d8f623f023f1262006005d67c7c02e17c07c10106011e03b2e0ab12f5a0df3b012f020f050e020f05a0df08b21ef020f020f05500001ff0e0d8f3e012f0e020f06b21ef6b21ef3e078f0bb21efbb21ef1e080f21e055f5f0001ff002056f21e020f020f6e03b1e0ab030df3b0020f050e020f0030df08b21ef020f020f0800001ff00d8f0d8f6b0f060b0f60060020f020f66b21ef6b21ef3e095f095f1e080f20e06d9f02634f234f0067f0001ff0060b1e039f003b8bf00580df580dfab12f39fb2f8bf12f062f05008c39fc36df0e0a7fad21ef53b0d8f0039f0e012f8cf62f006b21ef6b21ef580df00e3f007c07c55f8cfab0b2f3e03b1e0ab2e039f5e0412f4a2f012f062f1e08c0c36df00a7fad21ef0e0d8f4e0a2f1e012f062f006b21ef6b21ef3e07c07c7c4e0252f0e252f223f22a80df52f23f2a2f2006fdf2500043dfdd21ef52f2849df20091f52d8f023f02200a8fbaf007c7ca80df203b52f27c07cab022db00223b001202e20152f223f22103e3f1323f264f2006fdf201043dfdd21ef02849df21091f12d8f103dbdb0123f3220e0baf017c7c0210127c37c1322db13 148))) (by decide +kernel)
def ZfI : List Zi := Zn Ze 256 10 (unB 61 0x5010602040c12800830102048192c014041808100cb2a020c040816065900001060204030d400830102048186a014041808640c1d00a1c020408060e805010802040307685008301020183b4a8041808100c1da82020c0408060ed16010602040307680830881020183b404186008100c1d 15)
def ZnR : List Nat := [2283,422,15708672,3444,4014,841,2731,8,81,13580706,15956354,1787]
set_option maxHeartbeats 0 in
lemma ZnS : Zc Zg ZfI := capStepP ZnR (by decide +kernel) ZaS (Zm 173 515 0 (Zb Zj 973 (unW 0x45f45f1e7c5e0df95f95f071f00ab16f09bf090f610df9bab90f71f6cf6cf3b16f90f069f08c8c5091f08c71f82f08c08c8c12f082f82f90f240001ff76f6db6b7f6db6f9ff9f0e661cdf0668c1e6b0fb0f23f0e6b0f669bdf2d1df6690f6800df1e61e7c4e0df0650001ff01e95f3b01d3fab13b090f091f18c182f08c18c8c12f082f101113f0112f0510db1f9f0e090f64f90f0abf072f08c1694df0e023f023f121200179f079f0581df145f45f1e7c3e0df95f95f11019b40f19bf01d3f2d19b40f90f069f18c8c881df191f18c182f08c18c8c12f082f16db3e690f672f68c676f276f0e6b7ff82dfb7f0e6221e645f45f1e7c2e0df195f95f19bfd3fab90f69f82f82f191f82f82f91fa7fc5f2e1c5f40f11db90f72f82f64f1076f176f1b7f1b7f102f40f113b60f80fabdc3b60f80f91f5d8cdc82f60f8c80f8cc7f82f370001ff5ddc60f80fe80001ff470001ff72fe80001ff8cd60001ff5ddc60f80f971df0e0df9c21ef80fd61df9d0df3b60f0abdc42f60f091f08cdc82f08c08c082f170001ff5d0dcdc60f080f0d9f059b0dc0e0470001ff72f08c0e80001ff0670001ff05007c07ce80001ff080f07c0e04b003b0b00f10dfab4b5d0b003bf10df0b004bf24bf0b0e090fe3f90f0b0f10df0b0f00b0b0f00b00bf10df00500baf062faa0001ff0072f72f0b000e252f227a0df56f256f52f52f2273f7a0dfe50001ff7a0df256f56f52f52f252f2ea0001ff73f940001ff2db7a0df2db56ff901ef52f20d0001ff310001ff9a0001ff1d0001ffe00001ff7a0df27a0df27c56f990001ff52f27c4e0001ff750001ff7c0b0001ff8d0df0e23a7df256f2291cdf2d90df908df5a0001ff2273fd90dff40001ffd90dff80001ff0e256f56f65ddfea0001ff73f730001ff2dbd90df290001ff22b0f56f0d0001ff65ddf310001ff9a0001ff1d0001ff210001ffd90df2d90df590001ff2278f56f7c4e0001ff65ddf750001ff7c0b0001ff7d0df2235f3a0df35f3a0df252f0e256f522026f52f2c6f22d3f3a0df52f290adf90adf6a0001ff226f273f3a0df450001ff3a0df0fa0001ff0e5850001ff52f52f252f2226ffa0001ffd3f73fd3fb30001ff2db3a0df01d0001ff5b30001ffb7f52f2226fd3f1d0001ff210001ff9a0001ff1d0001ff410001ff3a0df23a0df9b0f0001ff0b00001ff590001ff52f227c26fd3f7cd3f4e0001ff750001ff7c0b0001ff600001ff2289f001202e20152f223f22100660001ff152f23f26a0001ff202a90001ff00152f202210b50001ff12db100dbdb0123f0222e010212201227c07c107c10220012bdf3e200f901ef52ff921ef0e20e0660001ff0b7f52f27a0001ff20289f2e0d4f0e023f00e200b30001ff0299f0003df5c21ef0131ef2c0adf200b0f0b0fb0f1e023e023f227c07c007c0b0f022ba0df10eadf3e20055f52f1a0df0e21f7f15660001ffab52f27a0001ff20264fba0df090001ff11e2010e210f7f12db1015d9f04bf2200110001ff161df01ba0df2102278f0082df10a031ef12e09b0020ab2e02023e0ab39f6cf6cfb90001ff0e089f1e039f0e0d4f0cf0e0db4e0630001ff0e079f8e07c0e07c7c0e07c3e09b0020ab2e04bf24bf020e079f00d3fab4b990001ff0d3f00e80001ff1e04b2e0c7f0e079f0a90001ff00db00db0f9f004f2dfdc0001ff2e21ef00b7e07c07c7c1e07c079f07c0e0 154))) (by decide +kernel)
def ZfJ : List Zi := Zn Ze 256 10 (unB 61 0x501080204030c802808d010201865428041808100c32a54020c0408061951c01060204030ca808308810201865404180878100c320020c04081206195010602040b030c8028083010c82094014380408100c4a00a02100408062550a01060204031280083010204818954041808102c0c4a 15)
def ZnT : List Nat := [422,2283,4079,11321921,16,1168,1787,2734,8,2731,10381600,4]
set_option maxHeartbeats 0 in
lemma ZnU : Zc Zg ZfJ := capStepP ZnT (by decide +kernel) ZaS (Zm 173 515 0 (Zb Zj 939 (unW 0x78f78f20f6f0df410df830df16f3a7dfb5fb5f16fb5f410df830df830df42f3bf10f62f410dfe60001ff830dfb2f8c10f8c16fb5f8c3bf9b350001ff0b830df24fb0f0b24f0bb0f24fb601effb0001ff0b0b72f0b791df24f76f276f410df830df24f792df5c1df224f62fd62df62fea0001ffb81df24f95f95f20f5f0df530df6d16fb5fb5f16f6d530df730dfb2f89f6db5f16fb5f62f530df070001ff730df42f8c6d82f16fb5f8cf7f250001ff0e6b0f0e6b0f64f2df5d1df6672f0e676f276f0e68a0001ff0e662fc62df62f0e620f4f0df035fc30df35fc30dfb5fe3f16f092fc6f10fc30df65fdf71f92f42f10f590001ff250df62f9b082f82f660001ff8c8c92f82f8c8ce90001ff590001ffc30dfb0fb0f06b0fc6fb0f3601ef44b72f250001ff76f276fc30df3c6f2c6f224c1df26f62fb62df62f981df0b0df020f00a2f2e092f23f0670001ff92f23f9b06fdf0043df71f0849df448df00606b0fc6fb0f4f2df00baf076f276f1030616323f223f223c1df1e0120f3f0df06d6db5f6d16f06db7fc30df6dc30df0b6d6d490001ff62fd50001ff08c8c6d8c8c6d82f8c6b0fb0f66b0f6b0f4f2df4d1df672f676f376f1e6aa0001ff36662fa62df62f6db0df020f09b0470001ff0e071f0e064f89f12f62f8c8c0448df8cc36df8ca7fea1df00b0fb0f060669bdf0062f8c08c76f076f0d82df48bf0eb1df062f062f8c08ca50001ff08f0df0ab3b5050e071f0e00b62f64f0e062ff1edf62f62fda1df6b0fb0f4f2df02e662f0e676f076f62d6c62df02e65300001ff5630001ffab65f05d2da3fe80001ff65f008ca3f82f008c050a3f0e0450001ffb0f011f0b0f04f2dfcb0001ff0072f0a2f00f81df0352df2d211f60f23b1df65f00e52df0fa0001ff09b11f76f076f0581df11f5de0dfab9bfab9ba40df9b69f4af82f82fa7fd60001ff00840df990001ff71fb5f16f950001ff0840dfb0fb0f4f2dfbb0001ff072f640001ff0bb30001ff0676f076f1ce0001ff102f40f700001ff03f0001ff0c20001ff10b102df0b616be0df07c21ef7c21ef11013b0101d3fab13b0041cdf0dbdb0199f0db1f9f0db0db01a1df061cdf1abfabf01147df1abf1abf0147df161cdf0abf1106b0f160b0f669bdf079f0620fae0df95f95f0119af1015cf16f5cfd3f9af9af169f1a2f108c118c8c9af18c0141cdf0db1f9f0db6d99f0dbdbe501ef1dbdbe8f0470001ff6dabf4a1df0b021e10df1205cf19af1e501ef2e501ef179f382df79f0c81df178f78f20f9e0df95f95f0910df03a7df5cf5cf16f5cf0bbf910df908df3ba10df69f03b008ca10df8c05cf8c0bbf5d41cdf0db099f0db24fdb05cf24fdbdbbbf0470001ff24fabf3a1df0b020910df0490001ff0224f205cf24fba01ef282dfba01ef0b81df24f20f8e0df95f95f035f135f9af5cf516f09afc6f1201efd3f104df19af90adf90adf9bd3f69f3b082f82f18c8c9af82f8c8c5bfd3f41cdf0edb065699fdbdbc6ff9f0edbd3f9b470001ff6dabf490001ff4b2c10df030642f63c6f2c6f226f5bf45bfd3f981dfd3f7e0df0c40001ff095f95f3b01d3fab155f0018c182f018c00e1010199f0db1f9f0db0dbdbe8f073f0abf2e0db10121200179f079f0881df101016e0df195f95f19bfd3fe8fe8fb2f69f182f82fa7f02e15cf01141cdfdb99fdbf9f0edbe8f491dfabf10010dbdb61e1010011011616 154))) (by decide +kernel)
def ZfK : List Zi := Zn Ze 256 10 (unB 61 0x501061102040b03a80830c01020581d404180864102c0ea020c041e081607001060204090b03800830102048e81c014041808100c56a14020c0408062b00501060204039e80002808301020dc01404184408106e00a020c0408063700501061802040c8028500830201864014380408100c32 15)
def ZnV : List Nat := [2088,4014,422,648,11321921,1787,2731,16,3961,10381600,4,2407]
set_option maxHeartbeats 0 in
lemma ZnW : Zc Zg ZfK := capStepP ZnV (by decide +kernel) ZaS (Zm 173 515 0 (Zb Zj 972 (unW 0xa20001ff0511df086f9b0370001ff100133f033f0012d173f089f00002df0e0433f033f0e0ef0001ff48bf04b0001ff0db99f99fc8f34fdb0cd1df00dbdb0e0dbdb2e0b9f086f9b02d100134f034f0e8fe8f600001ffd3f69f091f33f91f72f72f01b1edf1e0bf0001ff4650df0db0001ff041cdfdb99f99fc8fdbf9ff9f34fdb4f2dffc1df072f072fdb0e0dbdb6211df086f53b042f100134f034f00c00001ff072f72f0baf0e72f33fbafb1edf1e0ee0001ff4b020df0702df01b0fb0fc8f34fb0f0abf11e06111df086f53b05100134f034f00a10001ff69f091f33f91fa7f0072f72f0100ab4b5e0001ff05b0001ff001c8f0c8f134f034f001c0001ff72f072f1d81df105a10001ff5071df9b29f12d12d29f091f1133f091f1a7fb20001ff001133f010018d0001ff12160f27d0001ff29f010122f199f99fc8f0134f0db0db06a1df72f0db10db1d4f1a2df00ef0001ff15a10001ff5e61df9b67f12d12d67f091f1133f08c18c8c001135f133f03a7df1b96df720001ff00cd0001ff12160f23d0001ff67f0199f99fc8f0134f0db0db0590001ff72f0db10dbdb091df1d4f0a2df00581df120f101df10f71f10f86f10f92f10f71f10f2a0df92f71fa2f10f790df10f2d2a0df91f92f71f33f10f790df12f5dfaf0e6003df92fb7f6634f0e61f1df2e620e6b7f92fb7f0e6221e620e600e620f001df10f35f2a0df35f92f86f53b10f790df92fc6fd3f104df71f92f5dd3f2d5dfaf91f92f33f5bf2a0df8d0001ff34bb7f3b7f34f480df46de20001ff22a0dfb7f3b7f0e2ce1df26f2c30dfc30df6d96f920001ff20f095f95f11086f19af01019af15e1df0069f10191f1133f08c18c8c12f0141cdf6db6003df023f6db6f9ff9f34f6db6db0e6abf0baf6db620e623f023f0e633f233f0e600e6baf2baf0e620fdf0df95f95f0800df086f03b270df09bf0800df5bfabd70df6cf6cf42f270df003b091f0d70df33f0012f0cd1df0db699f99f23f0633f0db6dbdb79f060db6eb0df020f095f95f0e086f03b1e0ab2e0d70df033f033f0e012f0e05bf412f46cf6cf9b012f008c8c00448df00c36dfc36df33f00a7f3b0e0db099f99f23f0033f0db0dbdb79f012f00dbdb8c020f095f95f0e086f03b009bf005bfab6d6cf6cfad1df2e091f0033f0012f0e00e6003df0c8f0e68f2df034f0e64f2df079f0e600e620e623f023f0e633f233f0e679f079f0e600e620faf0df04086f05d400c5f340df0b0b0f0434f0b0f041bdf04f2df340df3601ef44f2df45af5af42f44f2df005091f0433f0e05069bdf04f2dfa6f41cdf41cdf76f0db699f99fb7fabdb6f9ff9f55f4db600db6cf21efcf21ef9bf10f35fc30df10fc30df71f10f86f10f65ddff7f6cf10f250df92f10f65fdf71f10fc60001ffc30df12fa90001fff7f91f92f92f71f33f10f250df4bc30df6db0fb0f04b6db0fb0fb7f6d71f34f4bb0f6d4be40001ff6d76f10fd3f6db7f6d271f090001ff10fd3f6d5bfbb1df6d20f7f0df16f86fb5f10f92f71f9bf10f450df6cf6cfb5f16fb5f0e92f71f10ffaf450df33f16fb5f91f92f92f71f12f1cf350001ff0b450df6d34f0bb5f6db0fb0ff901ef0b71f4f2dffb0001ff0e0b891df6d76f276f10f450df6d22b5f16fb5f6df901ef92ff901ef6d271fe62dfea0001ffc81df6d 150))) (by decide +kernel)
def ZfL : List Zi := Zn Ze 256 10 (unB 61 0x1060219040903800830123020481c014041808104c0ea14020c04082607005010602047703802808301021c01c014041844082c0e00a020c220816070050e0102040b03802808401020581c014045c08102c0ea14020c0408160752a010602040b03a91008301020581d504041808102c0e 15)
def ZnX : List Nat := [2088,1267,1884,4079,11321921,3961,16,648,942,3251,4,10381600]
set_option maxHeartbeats 0 in
lemma ZnY : Zc Zg ZfL := capStepP ZnX (by decide +kernel) ZaS (Zm 173 515 0 (Zb Zj 945 (unW 0x330001ff0871df03b00abecf42f1e02034f234f2e0042df0baf072f072f72f33f0baf012f012f072f0e033f0012f0e0b5ddf0b5ddfb5ddf34f2e0abf3e0330001ff0771df03b00abecf9b1e02034f234f2e0f32df091f0033f08c08c8c12f0072f72f2e076f035f35f33f0076f76f12f0e0b5ddf0b5ddfb5ddf34f2e072f0e0694df0e03b221df11ec86f1f0fec1ec1f0f1c7fec4a0df69f1270001ff1f0f1133fec4a0df1a7fd4f5bfe3f12135f890df35f1f0f1212242fec015bf25bff0f22f1ec1f0fdb134fec4a0dfcaffa1df72f510032df613b121dfec35f135ff0f86f53bec4a0dff0fc6fd3f104df1f0fd4fd3f69f270001ff55f3ab3f0f33f480df5bf45bf235f890df35f322f0f223b26f5bf25bff0fdc0001ffb5ddfb5ddf7b0001ffdbdbc6f34f2a0001ff72f4bee0001ff021df095f95f11086f19af01019af15b0001ff0069f10101133f08c18c8c12f012101012133f233f00179f079f06f1df1010db134f3e012061b10001ff0481df011086f13b0101ab13b0069f10191f1133f091f1a7f079f01216d0001ff001012133f233f00179f079f022f141cdf010db134f0db00b20001ff0abf0e010b0e061ad21efad21ef04086f05d4069f0c5f091f0433f091f045bdf0a7f370df447df4a7f4c35dfc35df3b4a7f062f08c370df448dfab8c4c36dfc36df6c0001ff48c1e0db434f0072f0fa0001ff0b1edf0a7fea1df61cdf8a2df62f08c781df220001ff0e11df011086f13b010010133f0045bdf1a7fa7f01447df1a7f1c35dfc35df33f0a7f112f1015bf112f16cf6cfd12df012f1010db134f2e0b1edf0a7f169bdf079f012f173f011df40f86f86fd8f11f0f1ec102f40f02ff0ff0f169f1a50001ff133f40f02f191f1f0f1a7fa2f73f5d21970df12202f40f02f1f0f122f0f1ec134f40fdb02ff0fdbdbe501ef14e0001ff120001ff72f902df155f7a2df0b9f0001ff0f0001ff178f78f73fa9fd7fec40f86f02f02f40f02fd7fbbf570dfc90001ffbbfec69fd7f560001ff570df91ffafec33f40f91f02f435dfa2f73f112df2d7f570df570df53f52ecd7f570df64fdbec34f40f02f1e0001ff9b120001ff72fde0001ffb91df55f6a2df0b9f0001ff42fbe0001ff78f78f73fe01df1140f86f102f40f1ec1990001ff102f40f02f69f1a50001ff191f1133f40f91f1a7fa2f73f012df21f60df1592df121ec1d4fdb134f40f02f4e0001ff120001ff72f702df155fdb0001ff5e0001ff9f0001ff0f0001ff173fd01df035f135ff0f86f02f540f0f0fc6fd3f104df1f0fe90001ffd3f69f060001ff91f91f0191ff0f33f91f447df4a2f2870df322f0f220b0001ff26f0b5ddfb5ddfbb0001ffdbdbc6f34fba1df72f55f4a2df4b981df810001ff1911df11a6f0e186f33f33f01123f0123f912df06fdf91f91f1043df11849df849df33f91f447df0121123f223f22110dbdb1dbdbc6f34fbaf91f0101811df1135f135f186f02f140f11c6ff0f11670001ff69f191f91f1191f133f91fa7fd00001ff0e1f0f11a60001ff3110dbdb1dbdbc6f34f72f4c0001ff1762df1711df001c8f86f34f34f00f0fc8f0370001ffc8f1a0001ff69f072f72f0191fc8f33f91fa7f0020030160001ff013c8f2c8f22512df0003df1034f72f0e06 148))) (by decide +kernel)
def ZfM : List Zi := Zn Ze 256 10 (unB 61 0x50e01021904038028084010c8201d42804180864100e000020c044608070050106021e0403802808301080201c00038040810240e00002100408120700a010602040903815008301020481c17c04180810240e082020c04081207001061102040903800831e01020481c00418600810240e 15)
def ZnZ : List Nat := [2088,4079,2731,942,4091,713,11321921,1267,2283,16,1364,4]
set_option maxHeartbeats 0 in
lemma Zoa : Zc Zg ZfM := capStepP ZnZ (by decide +kernel) ZaS (Zm 173 515 0 (Zb Zj 904 (unW 0x45f45f7c7c9a0001ffb31df086f86fd8f704b4b0130df020df7020df0e4b20090001ff130df0b020020df0b0b0220e0b0e90001ff0b62f0db0001ff0062f7baf04b4b62f05e0001ff0130df00020df0bb0f0e501ef0b0b00babf1c0001ff0b045f45f78f78f9a0001ffa31df0b20df086f7020df7020df0bbfc20df9bbbfb20df2073fc20df0b00b020b20020df0b0b09be90001ff0b0b62f0db0001ff0baf0b20df0baf762f0bbf5e0001ff0c20df0b0f00b0b0f0b0b065ddf0babf1c0001ff0b045f45f7c7c9a0001ff931df035fe20df35f4b86f020df5704bc6fd3f104df4b4b5dd3f23be20df4b030564f4b3224b226f45dd90001ff4b62f3bfbafbaf0132dfbaf4bbaf62fd3fe20dfb0fb0f06b0fc6fb0f4b4babf3c0001ff4b7c7c8231ef8231ef7a0001ff831df3b0b0ab4b490001ff0b004b0e09d0001ff91f04b08c08c0602df62f080f000b0e00b0e08c045f45f7c7cebf0e51df1e086f09b1e02d330df5d0020c7f2e02022e00b062f0eb0001ff2e062f0f1edf062f062f0022df0e06b0f060b0f600600800df06662f061cdf06645f45f7c7c6a0001ff731df04b086f0ab0b09bf0420df5da6f4b9b0b350001ff0b020420df420df0b0001ff2d24b222a0001ff0b0062f0fb0001ff091f04b091f062f62f0047f62f62f0022f0e0001ff0420df0b0f00b0b0f04f2df0b000e0b0060b082fbe0001ff82f07c7c73f620001ff73f671df60f260fdcdc228c60f91fdcdc28c3d0001ff030001ff2d8f60fdcdc25d0001ffe20001ff2db60fdce501ef2c42df5b1df642df8ce91df342dfed0001ff78f78f73f620001ff73f571df60f225bbf291f64f2291f60f8c3d0001ffbbf420001ffd9f2260f5d0001ffbbf020001ffe80001ff22b0f60fb42df65ddf4b1df542df8cd91df242dfed0001ff7c7c73f620001ff73f471df60f522026fdc2c6f2104df2dc25d2d3f26f8c8c0aa0001ffabf50001ff91fdcdc228c26f8c4d0001ffd3f520001ff0ba0001ff35f35fab060001ffdcdc2226f6d0001ffd3f120001ff0ee0001ffabf10001ffdcc6f2226fa42df5d2b1df442df8cc91df142df191df2b0df07c7c330001ff0081df02201dc223f200e60001ff1dc23f2b52df20043df202849df291f1448df091f1102210100dbdb010c6f220e0baf091f101700001ff07c7c330001ff0f71df02201dc223f200e60001ff1dc23f2a52df2091f91f010191f10228c18c01658df202ba9df2100100dbdb010c6f221e08c10017c7c330001ff0e71df02200dc2c8f200e60001ff0dcc8f2952df20e08c8c0091f0c8f228c08c4e0c8f220e0003df202c0adf200b0f0b0f08c0b0f007c7c210001ff0330001ff0c71df03b1e02020e0ab12f180df1d0001ff012f0448df08c0c36df08c0a7f2a0001ffce0ed1df1e012f0e08c0e07c7cf10001ff0330001ff0b71df03b1e02020e0ab12ff80df3d0001ff012f091f0e08c08c8c1e08c4e0d8f0b96df3a0001ff5e08d1df1e012f008c076f007c7c330001ff0a71df03b1e02020e0abe8fecf5a0001ff0d3f091f0e08c0e082f82f008c0e8f4e05d0001ff1e0e8f00db0f9f004f2df1d1df1e08c1e0 143))) (by decide +kernel)
def ZfN : List Zi := Zn Ze 256 10 (unB 61 0x51c0106020403802cf8083010201c01438044408100e00a02102204080750a010611020403800008312010201c00418449008100e00a1c0230040807005010818020403a8500830c010201c00004189c08100e00a020cf60408070050106022e0403a95008301170201c014041808d0100e 15)
def Zob : List Nat := [422,2283,3444,4079,1428,11321921,1787,16,8,2731,2728,4091]
set_option maxHeartbeats 0 in
lemma Zoc : Zc Zg ZfN := capStepP Zob (by decide +kernel) ZaS (Zm 173 515 0 (Zb Zj 984 (unW 0x45f45f7c7c20fe41df23f30df3392f0e3242f230392f3b7f3390ff30df2390f90f0b6d390f90f92f71f4c0001ff390fd30df39a0001fff30df03d10001ff6d392f71f3d30dfaf0001ff90fb10001ff399f62366366364b90f672f4b645f45f95f95f7c7c20f021011013123019af323f1390f10390f90f260001ff1390f90f23f1692df390f0101210110131090f13db623dbdb663dbdb66f9f360b0fb0f90f6b0fb0fbaf0645f45f7c7c5d5c0df20fb41df07039f4209b880df7b0001ff0208bf439f02239f40880df880df8bf412f4412f12f39f462f0dcf008c708c8c39f4a7fa2f73fea0001ff0db00db8bf0e501ef40b09ba2fb90001ff0012f0c1df62f0045f45f78f78f5d4c0df20fa41df0403a7df78bf44209b280dfd60001ff0ac0001ff0242080f40280df280df465ddf462f0dcf008c408bf7435dfa2f73fea0001ff0db0040b0f8bf0b09ba2fb90001ff0065ddffb1df62f0045f45f7c7c7c0df420f941df035f380df35f48bf4404c6f2ab0001ff380df4030224322424380df65fdf0e45bf62f490001ff0d4f4f7f8c8c4c36df447df42b0001ffdb055fc6f4d4f4090001ff9c1df62f7c7c3b600001ff20f841df3bccf001af00ab90f1afcf0001ffccf90f0090f580df08c1af82f0062f080f0082f82f90f2d0001ff01af0e0db0090fdb1df72f007c7c470001ff0e1f020f051e01af6e0412f47e0001ff012f2e08c0c36df0062f0e0a7f2c0001ff5e0fd1df1e0db0012f062f0045f45f7c7c20f741df0650df04b420ab0001fff50df0b020650df40b0220b40e8ff50df650df479f44e8fe8f4b403a0001ff008c650df04b40b0b90001ff00e8f7b0001ff0db00db0b0dbdbe501ef44f2df7d1df0b0b72f0b72f0045f45f78f78f20f641df0403a7df650df650df4420ab0001ffb50df0b00b0242080f40bbfb50df4bbf403a0001ff004091f650df0b0b90001ff00bbf7b0001ff0db00db40650df0bb601ef6d1df0b0b72f0b72f0045f45f7c7c20f541df035fd50df35f4650df4404c6f2ab0001ffd50df4030224322424d3f104df0e4d3f0cf0c7f446b0001ffd3fdb01f1df46dbdbc6ff9f3601ef44b72f4b72f7c7c8231ef8231ef20f441df3b0b004b00ab90f4bfd0001ff0b90f0090fe50df04b0062f0b90001ff0090f8b0001ff0db0bf9f0e0db0090f3d1df90f0babf0b72f0045f45f7c7c1d0df020f2e03b0020ab2e02023e0479f4282df079fde0db60db6f9f0600800df066069bdf2d1df66abf062f0645f45f7c7c20ff31df1101f0fec19bf090f1f0ff0f90f1e8fe8f3bec90f021980df1f0f121224b0001ffec011942df0e1010090f12122f10db10100e8f090fcb1df006172f0145f45f3b0df17c7c20f112d0e101123f9bf90f010190f90f23fe8fe8fe72df90f21123f223f221106fdf1043df11849df191f91f90f291f91f1db0dbdb1c6fe8f90f01baf45f45f7c7c20fe31df071f0092f0b09bf090f360df92f92f90f71f6cf6cf50b90f076f276f0360df6d92f6d271f222b0001ff0b0e0db0001ff0071f0012f090f490001ff006f1df6d099f000b1e090f0b2060b72f00 141))) (by decide +kernel)
def ZfO : List Zi := Zn Ze 256 10 (unB 61 0xa020c041e090050106020f040b8028a0500810201c01428042008100e00a540210040807005410108020403802a10083010201d50828041808100ea7e14020c04080702a2f0106020403800178083010201c01488041808100e 12)
def Zod : List Nat := [422,3444,1233,2283,11321921,1881,4014,2731,8,4028,1787,10381600]
set_option maxHeartbeats 0 in
lemma Zoe : Zc Zg ZfO := capStepP Zod (by decide +kernel) ZaS (Zm 173 515 0 (Zb Zj 704 (unW 0x5761df04bf4b009b0b4bf09bf0760df2d90f90f4bf4b5d0b90f00dbdb0b004bf0b0e090f0b61cdf0aa2df0082f82f4bf4b82f0061cdf61cdf69bdf0760df082f05561df14bf1019b70f4bf19bf012d90f90f4bf19b70f90f00dbdb5104bf10e090f569f1970001ff1182f82f4bf182f01a7fc5f0e082f101760df12d14bf4b4bf155f70f74f70f01da0df220fb51df2e235f235f1e21201ef22104df1e2e30001ff1e24e0001ff382f82f5f90001ff28c8c225bf4b12df2db1e2e92df352a0001ffb7f22442f8c1df772df6c0001ff78f78f20fa51df2235f235f2e23a7df8e29201ef22904df1e2140001ff22e0001ff382f82f5e90001ff28c8c1e2ba01ef4ca0001ff2db20b351a0001ffb7f0e2b0f2442f7c1df672dff91df57b0df78f78f20f951df22ab2ab2e23a7df4e223f291cdf22c90001ff3bbfbbf53a0001ff2bbfbbf23f222c0001ff2043df2e265ddf04b0001ff2db20b3dbdbf90001ff023f0e2b0f2065ddfee0001ff0078f78f20f851df1e212bdf2c8f223a7df2e2b7f2b7f2c8f291cdf220b365ddf65ddf1a0001ff0bb7f2bbfbbfc8f22ea0001ff20b38c8c490001ff023f28c8cc8f0e265ddf0712df299f2003df1e2b0f20b0fb0f65ddf0bb0f00fa0df020f0234af003300e3230339f323f312f30312f12f23f4b92df3d3f030038c8c003012f003db0035f1df06023f3030012f0e0ea0df320f351df2370001ff0e335f335f3237c0001ff1e3c6f1201ef104df343d3fb90001ff55f31c0001ff8c8c45bfdb35355f31a0001ffb7f8f0001ff20f251df2370001ff0e335f335f3238c0001ff1e3c6f1201ef104df343d3f0cf382f82f64f382f82f2c0001ff8c8c45bfdb2f1df34bb7fdbf9fb0fb0f4bb0f970001ff0cb0df020f0100e20121dc223f20390f90f260001ff112f31390f90f23f2a92df290f0101043df2022112f0103dbdb013db123f3220090f001abbb0df20f051df04bf220dc24bf212f0260001ffdc90f90f4bf2992df290f0080f008c8c4bf22012f02d0001ff0db0c8f0220090f3f0001ff0020ff41df2135f170df35f11f0f131242f2301f0f3c6f19bf312390f90ff0f1390f90ff0f13c0001ff390f070df1740001ff12182f82ff0f1182f82ff0f1315bfb2f13db10361b7f313070df782df90f1c1df572df1 105))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZqW : List Zi := (((ZfH ++ ZfI) ++ (ZfJ ++ ZfK)) ++ ((ZfL ++ ZfM) ++ (ZfN ++ ZfO)))
set_option maxRecDepth 16384 in
lemma ZqX : Zc Zg ZqW := (Za (Za (Za ZnQ ZnS) (Za ZnU ZnW)) (Za (Za ZnY Zoa) (Za Zoc Zoe)))
def ZqY : List Zi := Zn Ze 256 11 (unB 53 0x14380408100e00a021004080750a0106020403a950083010201d504041808100ea020c220408075010618020403a8083010c8201c004180810240ea020c04081607501060204030ca80830102018954041808100c1d 13)
def ZqZ : List Nat := [487,2283,4079,324,841,11321921,388,3771,16,8,10381600,3571]
set_option maxHeartbeats 0 in
lemma Zra : Zc Zg ZqY := capStepP ZqZ (by decide +kernel) ZqX (Zm 173 117 0 (Zb Zj 879 (unW 0xc211ef340001ff37f22516df252f2237f7a0df56f28af56f52f52f298adf2d60001ff7a0dff8f256f2b5df52f52f24a0001fff8f160001ff2aaf7a0df256f52f0dedf24b0001ff8af450001ffbe3df7b0001ff73fa311efa311efc211ef420001ff516df0e2516df256f22b8adf237fd90dfb76dff90001ff298adf2260001ffd90df2b5dfc7f222b5df56f8cbdf4a0001fff8f250001ff2aafd90dff80001ff225dddf56f4b0001ff8cbdf450001ffbe3df7b0001ff73fc211ef220001ff2237f3a0df37f3a0df516df252f237f2256f52280f26f52f28cedf22376df376df37f3a0df372df252f2b78dfb78df0a0001ff226f98adf2360001ff3a0df55a0001fff8ff8f5360001ff2b5df52f52f2f8f226f5a0001fff8ff8f376df350001ff2aaf3a0df0b7b0001ffdcbdfdcbdf5550001ff52f8cedf2226f1b0001ff5d350001ffbe3df7b0001fff90001ff5d60001ffc211ef920001ff22aba80dfc5f0516df252f237f1e280f052f251adf2237fa80df290001ff05b60001ff52f51adf20a0001ff202dddf22b5df2b5df290001ff02b1df252f2ab7df22b5df06b6df02b5dfc7f2aaf00b064f008cedf22008aff7f3f5df02b5df0c211ef830001ff22aaf460dfaaf0516df2371df237f1e280f052f2371df2237f460df0b08af8afb60001ff0b52f371df21a0001ff2098adf255f0be3dfbe3df0b064f02b5df0371df2f8f200f8f9b0001ff2676df676dfaaf0271df20b22676df0676df08af0bbe3df0676df05270001ffc211efa20001ff516df039f37f009b8bf0205580df470001ff064f0239f2080f0037f580df37f580dfab8c9df39f0dbdf0dbdf0cf8bf098adf0d4f06b6df039fea4df006a1df555fd4f0aaf0039f000b055d4f008c9df0cf98adf00c211efe20001ff516df04b37f009b0b020abe50df0b00b020b2080f0037fe50dfab4b590001ff0b098adf0a2f02b5df04bf8f000b0f8ff8fc7f00f8fc7f68adf0aaf0676df00be64df00661df0cf0b0bbe3df0bbe3df0064f430001ff516df04b37f003b0b0037ff10dfab4b3b0b0203bf10df0b00b020b2080f00b08af64f8af0b98adf0be3dfbe3df89f03f5df0be3df4bbe3df03f5df098adf0be3df1cf0aaff10dfaaf00dcbdf0b05dddf00b08af0bba3dff7f0b05270001ff5540001ff3b60f80fabdc3b60f80f2b5df9bdcf8f60f80f1cff8f860001ff516df9bdc37f60f80f1cf37f860001ff9bdc60f80f6a0001ff8afb50001ffbe3dfba0001ff650001ffdcfaaf290001ff5740001ff516df22f22f37f22f22f9b02ff0f649df22f37f22f376df2df0f64f02f8afe60dfacbdf22ff8ff8f970001ff22f2b5dfa8ff8ff0ff8f02f2b5dfe60df6a1df555f250001ff222f37f22f37f22fca0001ffc5f2f0f56f25d02f80fe60df22faaf22f3bf0f02fe60df1cf8afb60001ffbe3dfb90001fff8fa20001ff5bb0001ff0bd90001ff53bfc211efa50001ff516df610df92f37f610df0babb5f0b649df610df8af8af37f140df5d2d8af92f0dbdf0dbdfb2fb5f8af0b98adf610dfe3f140df2b5df3b92ff8fb5f0b8c9df9bf8ff8f8affaf0baaf140dfaaf60bdcbdf60b5dddf6661df290001ff0b0bbe3df0b530001ff62610dfaaf140dfaaf60c0001ffc5f2656f2650001ffb5f80f698adffa0001ff98adfc7f590001ff6c211ef460001ff2411ef2411ef516df09af37f003b5cf0037fd00dfab9af3b5cf0acbdf0502b5df09aff8f0e0f8f568adf0aaf6676df06e64df0608afa8f8af6ba3dfc30001ff0b020aafd00dfaaf664f0262080f62c0001ff042f6516df80f52f37f80f80f3b56f80f80f37f560dfab52fd4f56f80fc211ef80f5560df4af560dfc211ef9b52f52fa211ef56fc211ef80fc211efa2f58cf80faaf560df9b52f56f80f55f8af070001ff64fb2fc211effaf560df80f560dfe511ef9b52f56f80fd4fc5f5d2411ef5d 175))) (by decide +kernel)
def Zrb : List Zi := [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]
def Zrc : List Nat := [1688,2407,844,3251,2734,1361,2088,4014,422,11321921,81,1787]
set_option maxHeartbeats 0 in
lemma Zrd : Zc Zg Zrb := capStepP Zrc (by decide +kernel) Zra (Zm 173 13 0 (Zb Zj 42 (unW 0x1311ef1311efab01efab01ef4c01ef470001ff80f52f80f2c0df80f3b56f80f80f560dfab52fb2f56f80f80fa6f560df3b52f5a9df56f80f5da6f80f560df3b52f301df56f80f5dc5f5d5 10))) (by decide +kernel)
lemma Zre : Zc Zg [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := Zrd

def T_raw : Nat := 16493347523594611951
def wit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [2,3]⟩, ⟨.or, [4,7]⟩, ⟨.or, [6,4]⟩, ⟨.and, [1,2]⟩, ⟨.or, [0,10]⟩, ⟨.and, [5,11]⟩, ⟨.and, [2,9]⟩, ⟨.or, [6,12]⟩, ⟨.and, [13,11]⟩, ⟨.and, [14,8]⟩, ⟨.not, [16]⟩, ⟨.or, [17,15]⟩], 18⟩
lemma wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
lemma wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := Zjj wit_legal (by decide +kernel)
lemma upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
lemma lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact Zdu (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 0) (p1 := 4) (p2 := 5) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change ZX true stop_R stop_T 10; exact stop_L) (by decide) Zre h hlt

end PEqualNP.Outside.V_meta_127592__k13_aux

theorem PEqualNP.Outside.V_meta_127592__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16493347523594611951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16493347523594611951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127592__k13_aux.upper, PEqualNP.Outside.V_meta_127592__k13_aux.lower⟩
