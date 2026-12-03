import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127170__k13_aux
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez, as used in the merged V_meta_127264__k13.lean
   (odinfree). Namespace and row payload changed. Counted-NOT split (ZD, ZcK, Zdz) added. -/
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
def Zcc (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
lemma ZZ {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
lemma Zis {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (Zcc d) b a := by
  rcases ZZ h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, Zcc, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
lemma ZoB {u d} (h : allowed u d) : allowed u (Zcc d) ∧ Zcc (Zcc d) = d := by
  rcases ZZ h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def ZU (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ ZU u target k (insert (bin d a b) U)
lemma ZU.stop {u} {target : Sig} (hp : proper target) : ZU u target 0 {target} := ⟨rfl, hp⟩
lemma ZU.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZU u target k (insert (bin d a b) U)) :
    ZU u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
lemma ZU.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), ZU u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (ZU.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZU u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (ZU.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : ZU u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma Zdi {u target k S} (h : ZU u target k S) : ∀ a ∈ S, proper a := by
  induction h using ZU.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma ZoC {u target k S} (h : ZU u target k S) : S.card ≤ k + 1 := by
  induction h using ZU.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma Zar (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma ZaE (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma Zaj (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma Zav (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
lemma Zao {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
lemma ZbJ (a : Sig) : nrm false a = a := rfl
lemma ZsF (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, Zaj, Bool.not_true]
lemma ZoD {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
lemma Zit (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
lemma Zjt (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, Zaj, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, Zit]
lemma Zcg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
lemma ZjI {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact Zcg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
lemma ZaU (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
lemma ZoE (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply Zao
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ZaU, ha, hb, Zav, Zaj, Bool.and_true, Bool.and_false,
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
private lemma Ziu (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Zao <;> intro i <;>
    simp only [Zav, Zar, ZaE, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma ZqU : neg zero = one ∧ neg one = zero := by decide
private lemma Zcs {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma Zju {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := Ziu a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := Ziu b
  by_cases he : a = b
  · subst b
    left
    rcases ZZ hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases Zcs ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases ZZ hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases ZZ hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases Zcs hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases ZZ hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases ZZ hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
lemma Zdj (a : Sig) : nrm true a ≠ one := by
  intro h
  have := ZsF a
  rw [h, ZaE] at this
  exact Bool.noConfusion this
lemma ZgN {u w a b} (d : Bool) (ha : ZaJ u w a) (hb : ZaJ u w b) :
    ZaJ u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := Zju (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold ZaJ
    simp only [ZbJ] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := ZoE d a b
    unfold ZaJ
    rw [eq]
    exact Zju e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨Zdj a, Zdj b⟩)
lemma ZaW {u w} {v : Sig} (h : v = zero ∨ v = one) : ZaJ u w v := by
  refine Or.inr fun hp => ?_
  have := ZjI hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma ZcL {u} (w : List Sig) (i : Nat) : ZaJ u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact ZaW (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
lemma ZqV {w a} (h : ZaJ true w a) : ZaJ true w (neg a) := by
  unfold ZaJ
  rwa [Zjt]
def ZG (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma ZqW (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ZG g = false) :
    ZaJ u (w.map (nrm u)) (gv w g) ∨ (ZG g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : ZaJ u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply Zao
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ZaU, ZaE, Bool.and_true]; simp only [ite_true, ZaU, Zar, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (ZaW (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (ZcL w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact ZgN d (ZcL w i) (ZcL w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact ZaW (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, ZqU]))
    | cons i l => exact ZqV (ZcL w i)
private lemma ZoF {u target} {w : List Sig} {z : Sig} {k S c} (h : ZU u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ ZU u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := Zdi h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : ZU u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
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
        exact ⟨_, _, Nat.le_refl _, ZU.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma ZoG (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (Zar _).symm
  | some a => rfl
private lemma ZsG (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, ZoG]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact ZaE _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [ZaU]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact Zar _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [ZaU]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [Zaj, Zar]
    | cons a l => exact Zaj _ _
private lemma Ziv (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, ZsG i g w (hg g (List.mem_cons_self ..))]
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
def Zn {R} (u : Bool) (pool : List (Zr R)) (v : Zr R) : Prop :=
  v ∈ pool ∨ Zu v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Zr R)) := ∀ a ∈ xs, Zn u pool a
def ZC {R} (u : Bool) (roots : List (Zr R)) : Nat → List (Zr R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Zr R)) (a b : Zr R), ZC u roots p bank ∧ Zn u bank a ∧
      Zn u bank b ∧ c = combine op a b :: bank
lemma ZC.start {R u} {roots : List (Zr R)} : ZC u roots 0 roots := rfl
lemma ZC.two {R u} {roots : List (Zr R)} {p bank a b} (op : Bool) (h : ZC u roots p bank)
    (ha : Zn u bank a) (hb : Zn u bank b) : ZC u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
lemma ZC.ind {R u} {roots : List (Zr R)} {motive : ∀ p bank, ZC u roots p bank → Prop}
    (start : motive 0 roots ZC.start)
    (two : ∀ {p bank a b} (op : Bool) (h : ZC u roots p bank) (ha : Zn u bank a)
      (hb : Zn u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (ZC.two op h ha hb))
    {p bank} (h : ZC u roots p bank) : motive p bank h := by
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
lemma Zbm {R} (a : Zr R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
lemma ZgO {R} (a : Zr R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
lemma Zay {R} {a : Zr R} (h : Zu a) : Zu (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma ZaR {R} (a : Zr R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
lemma Zdq {R} (a : Zr R) : cost (inv a) = cost a := by
  have : Zu (inv a) ↔ Zu a := ⟨fun h => ZaR a ▸ Zay h, Zay⟩
  by_cases h : Zu a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Zu (inv a) from fun x => h (this.mp x), ite_false]
lemma ZaV {R u} {bank : List (Zr R)} {a} (hu : u = true) (h : Zn u bank a) : Zn u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (ZaR a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (Zay h))
  · exact Or.inl h
lemma ZhQ {R} {a b : Zr R} (op) (h : Zu a) (g : Zu b) : Zu (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
lemma ZhR {R u} (op) {a b : Zr R} {bank}
    (h : Zu a ∨ Zu b) (ha : Zn u bank a) (hb : Zn u bank b) : Zn u bank (combine op a b) := by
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
lemma ZaF {R u} {bank v} (w : Zr R) (h : Zn u bank v) : Zn u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
lemma ZjJ {R u} (roots : List (Zr R)) {p bank a b} (op) (hp : ZC u roots p bank)
    (ha : Zn u bank a) (hb : Zn u bank b) :
    ∃ q next, ZC u roots q next ∧ Zn u next (combine op a b) ∧
      (∀ v, Zn u bank v → Zn u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Zu a ∨ Zu b
  · refine ⟨p, bank, hp, ZhR op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Zu a <;> by_cases cb : Zu b
    · simp only [cost, ca, cb, ZhQ op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Zu a := fun h => c (Or.inl h)
    have cb : ¬Zu b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ZC.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => ZaF _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
lemma ZdA {R u} {bank : List (Zr R)} {d a b} (hd : allowed u d) (ha : Zn u bank a) (hb : Zn u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Zn u bank x ∧ Zn u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases ZZ hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, ZaV hu hb, rfl, Zdq b⟩
  · exact ⟨false, inv a, b, rfl, ZaV hu ha, hb, Zdq a, rfl⟩
lemma Zdk {R u} (roots : List (Zr R)) {p bank a b} (d) (hd : allowed u d) (hp : ZC u roots p bank)
    (ha : Zn u bank a) (hb : Zn u bank b) :
    ∃ q next, ZC u roots q next ∧ Zn u next (comb d a b) ∧
      (∀ v, Zn u bank v → Zn u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := ZdA hd ha hb
  rw [e, ← cx, ← cy]
  exact ZjJ roots op hp hx hy
lemma Zaz {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
lemma contraction {R u} {goal : Zr R} (nc : ¬Zu goal) {s ws}
    (h : Run u goal s ws) (roots : List (Zr R)) {p bank}
    (hp : ZC u roots p bank) (hs : supply u bank ws) :
    ∃ q next, ZC u roots q next ∧ Zn u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := Zdk roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases Zaz hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Zaz hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := ZgO a (kept kb b rest) ka
    have hlen' := ZgO b rest kb
    rw [Zbm] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [Zbm, Zbm]
    omega
def observe (a : Sig) : Zr Row := fun r => bit r a
def table (f : Zr Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
lemma ZaA (f : Zr Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma Zbp (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact ZaA (observe v) ⟨j, hj⟩
lemma ZhS (f : Zr Row) : observe (table f) = f := by funext r; exact ZaA f r
lemma Zjv (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact Zaj _ _
lemma ZfW (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, Zav, comb]; split_ifs <;> rfl
lemma Zch {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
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
lemma ZqX {u} {T : Sig} {k S} (h : ZU u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using ZU.ind generalizing v with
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
    rw [List.map_cons, Zch, Zch, ZfW] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
lemma ZoH (f : Zr Row) : table (inv f) = neg (table f) := by
  rw [← Zbp (neg (table f)), Zjv, ZhS]
lemma Zjo (d : Bool) (f g : Zr Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply Zao; intro r; rw [ZaA, ZaU, ZaA, ZaA]; cases d <;> rfl
lemma Zbq {u} {bank : List (Zr Row)} {a} (h : Zn u bank a) :
    ZaJ u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply ZaW
    cases b
    · exact Or.inl (Zao fun i => (ZaA _ i).trans (Zar i).symm)
    · exact Or.inr (Zao fun i => (ZaA _ i).trans (ZaE i).symm)
  · have := ZoH a
    refine Or.inl ?_
    rw [← Zjt, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
lemma ZfX {u} {roots : List (Zr Row)} {p bank}
    (h : ZC u roots p bank) {T k S} (run : ZU u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ ZU u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using ZC.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, Zjo] at sub
    have rep := ZgN d (Zbq ha) (Zbq hb)
    obtain ⟨k', S', hk, run', sub'⟩ := ZoF (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def Zae (a : Sig) : Bool := !(bit 0 a)
lemma ZsH {u} {w : List Sig} (h : w.all Zae = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact ZoD (by have hw := List.all_eq_true.mp h a ha; simp only [Zae, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
lemma ZjK {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : Zae T = true) (nR : roots.all Zae = true)
    (h : ZC u (roots.map observe) p bank) (hit : Zn u bank (observe T)) :
    ∃ k S, k ≤ p ∧ ZU u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := Zbq hit
  rw [Zbp] at hm
  unfold ZaJ at hm
  rw [ZoD (by simp only [Zae, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := ZfX h (ZU.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, Zbp, List.map_id']
  rw [e, ZsH nR] at hs
  exact hs
lemma Zbc {u T k S} (h : ZU u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using ZU.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [Zav, Zav, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
lemma Ziw {u T k S} (h : ZU u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := Zbc h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
lemma Zct {u T k S} (h : ZU u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using ZU.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [Zav] at hp hn
      subst none
      rcases ZZ hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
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
def Zsf (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ZC u (roots.map observe) p bank → Zn u bank (observe T) → L ≤ p
def Zw (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬ZU u T k S
def Zcv (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
lemma Zdr {u roots T L} (hp : proper T) (nT : Zae T = true) (nR : roots.all Zae = true)
    (essential : ∀ a ∈ roots, Zcv T roots a)
    (noRun : Zw u T L roots.toFinset) : Zsf u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := ZjK hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact Ziw run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
lemma Zbd {v : Sig} (hv : proper v) : ¬Zu (observe v) := by
  rintro ⟨b, h⟩
  have hr : ZaJ false [] v := by
    apply ZaW
    cases b
    · exact Or.inl (Zao fun i => (congrFun h i).trans (Zar i).symm)
    · exact Or.inr (Zao fun i => (congrFun h i).trans (ZaE i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
lemma ZoI (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
lemma ZjL (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def Zcw (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
lemma Zal (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
lemma ZaX (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
lemma nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
lemma ZaM (w p : Nat) : Zcw w (Nat.pow 2 p) = w.testBit p := by
  unfold Zcw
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
lemma ZfY (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply Zao; intro r; rw [Zav, Zx, Zx, Zx]
  by_cases h0 : o = 0
  · subst h0; exact ZQ a b _
  by_cases h1 : o = 1
  · subst h1; exact Zal a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [ZaX, ZQ]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [ZaX, ZQ]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
lemma ZqY (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
lemma ZoJ : W full = one := by
  apply Zao; intro r; rw [Zx, ZaE]; revert r; decide +kernel
lemma ZcM {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def Zah (R : List Nat) : List Sig := R.map fun i => W (xN i)
def ZY (u : Bool) (R : List Nat) (T L : Nat) : Prop := Zsf u (Zah R) (W T) L
def ZA (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (Zah R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev ZxW (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ Zae (W T) = true ∧ (Zah R).Nodup ∧ (Zah R).all Zae = true ∧
  (∀ a ∈ Zah R, Zcv (W T) (Zah R) a) ∧ proper (W T)
lemma ZbK {T R E} (h : ZA T R E = true) : ZxW T R := by
  simp only [ZA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ Zah R, Zcv (W T) (Zah R) a := by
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
      · intro hh; rw [hh, Zar, Zar] at hd; exact hd rfl
      · intro hh; rw [hh, ZaE, ZaE] at hd; exact hd rfl
lemma ZxX {u T R E K} (hB : ZA T R E = true) (h : Zw u (W T) K (Zah R).toFinset) :
    ZY u R T (K + 1) := by
  have b := ZbK hB
  exact Zdr b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
lemma Zbu : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def Zak (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma Zbn {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
lemma ZoK {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (Zak ws a b d ka kb).length ≤ cap →
      Zw u T (cap - 1) (Zak ws a b d ka kb).toFinset) :
    Zw u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using ZU.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := Zdi tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, Zbn (hn.erase _) b, Zbn hn a]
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
    have nd : (Zak ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ZaG ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (Zak ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := ZoC tail
    have len : (Zak ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Zci (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def Zac (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def ZO (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def Zab (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
lemma Zcj (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zab rest a b z ka kb).map W).toFinset = (Zac rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [Zab, Zac, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
lemma ZdB (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (Zab rest a b z ka kb).length = (Zac rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [Zab, Zac, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
lemma ZjM {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ Zab rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [Zab, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
lemma ZgP {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (Zac rest a b z ka kb).Nodup) :
    ((Zab rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((Zab rest a b z ka kb).map W).toFinset.card = (Zac rest a b z ka kb).length := by
    rw [Zcj, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, ZdB]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
lemma ZbA : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (ZbA h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
lemma Zix {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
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
lemma ZgQ {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := Zix h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => ZcM (h2 x hx) (h2 y hy) e⟩
def Zt (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Zw u (W T) k (s.map W).toFinset
lemma Zs (u T k) : Zt u T k [] := fun _ h => by cases h
private lemma Zaw {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || ZO z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || ZO z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact ZoJ))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
lemma Zv {u R T E K W'} (hB : ZA T R E = true) (hI : Zt u T K W')
    (h : W'.contains (R.map xN) = true) : ZY u R T (K + 1) := by
  apply ZxX hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [Zah, List.map_map, Function.comp_def] using this
def Zm {R S : Type} (rows : S → R) (a : Zr R) : Zr S := fun r => a (rows r)
lemma ZhT {R S : Type} (rows : S → R) (k : Bool) (a : Zr R) (ws) :
    (kept k a ws).map (Zm rows) = kept k (Zm rows a) (ws.map (Zm rows)) := by cases k <;> rfl
lemma Zbr {R S : Type} (rows : S → R) (d) (a b : Zr R) :
    Zm rows (comb d a b) = comb d (Zm rows a) (Zm rows b) := by unfold comb; split_ifs <;> rfl
lemma Ziy {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (Zm rows goal) s (ws.map (Zm rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, ZhT, Zbr] at ih ⊢; exact Run.two op hd ka kb ih
lemma ZdC {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Zu (Zm rows goal)) {roots : List (Zr S)} {p bank L}
    (hp : ZC u roots p bank) (hs : supply u bank (ws.map (Zm rows)))
    (hl : ∀ q bs, ZC u roots q bs → Zn u bs (Zm rows goal) → L ≤ q) :
    L + mass (ws.map (Zm rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (Ziy rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev ZI := Nat × Nat × List Nat × Bool
def Zd (u : Bool) (R : List Nat) (T : Nat) (s : ZI) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ Zah R, Zn u (roots.map observe) (Zm f (observe a))) ∧
    ¬Zu (Zm f (observe (W T))) ∧
    ∀ p bank, ZC u (roots.map observe) p bank → Zn u bank (Zm f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def ZdD : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && ZdD xs
lemma ZoL {l : List Nat} (h : ZdD l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [ZdD, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def Zbv : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => Zbv vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
lemma Zck (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
lemma ZqZ (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    Zbv vs w r < 64 := by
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
    (Zbv vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [Zbv, ih _ _ hni, Zal, Zck, decide_eq_false hne, Bool.and_false, Bool.or_false]
lemma Ziz (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (Zbv vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [Zbv, List.getElem_cons_zero]
      rw [ZbC vs _ _ v hv_not, Zal, Zck, hw v (List.mem_cons_self ..), ZjL, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [Zbv, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [Zal, Zck, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def ZiA (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  ZdD vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := Zbv vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
lemma Zl {u R T E R' E' G d L vs w flip} (_hB : ZA T R E = true) (hB' : ZA G R' E' = true)
    (hL : ZY u R' G L) (h : ZiA u R T R' G d vs w flip = true) : Zd u R T (d, L, vs, flip) := by
  have b' := ZbK hB'
  simp only [ZiA, ZoI, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := ZoL hnd
  let f : Row → Row := fun r => ⟨Zbv vs w r.val, ZqZ vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := Zx _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ Zah R, Zn u ((Zah R').map observe) (Zm f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : Zm f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, Zx, Zbu ⟨vs[j], hi6⟩ (f r), Zbu ⟨j, hj6⟩ r]
        exact Ziz vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : Zm f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, Zbu ⟨i, hi6⟩ (f r)]
        exact ZbC vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, Zah R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : Zm f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, Zx]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact Zbd b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zm f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, Zx]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => Zbd b'.2.2.2.2.2 (by rw [← ZaR (observe (W G))]; exact Zay hc)
  · cases flip
    · have obs : Zm f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, Zx]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zm f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, Zx]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := ZaV hu ha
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
def ZiB (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => ZiB u (bif Zci u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def ZiC (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Zr Row := Zm f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Zr Row)) (P : List Nat) : Prop := ∀ v ∈ P, Zn u bank (RF f v)
lemma ZbD (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := Zx _ _
lemma ZfZ {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [Zx] at h; rw [ZbD, ZbD]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
lemma Zga {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [ZbD]; exact Nat.zero_testBit _
lemma ZoM {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
lemma ZvG {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [Zx] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [ZbD, ZbD]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
lemma ZjN {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Zu (RF f v) := by
      rw [← ZfZ dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, Zga]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, ZoM dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
lemma ZxY {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Zn u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← ZfZ dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, Zga]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, ZoM dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, ZvG dom] at e
    have e' := ZaV hu e; rwa [ZaR] at e'
lemma ZoN {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : Zci u o = true) (hr : ZC u roots p bank) (hP : PS u f bank P)
    (ha : Zn u bank (RF f a)) (hb : Zn u bank (RF f b)) :
    ∃ next, ZC u roots (p + 1) next ∧ PS u f next P ∧ Zn u next (RF f (nb o a b)) ∧ ∀ v, Zn u bank v → Zn u next v := by
  obtain ⟨e, he, heq⟩ := ZqY u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [ZfY, heq, ZfW, Zbr]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := ZdA (d := e) he ha hb
  refine ⟨_, ZC.two op hr hx hy, fun v hv => ZaF _ (hP v hv), ?_, fun v hv => ZaF _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
lemma Zjw {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Zn u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, Zga⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
lemma ZoO {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : ZC u roots p bank)
    (hP : PS u f bank P) : ∃ next, ZC u roots (p + cs.length) next ∧ PS u f next (ZiB u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, ZC u roots (p + 1) next ∧ PS u f next (bif Zci u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : Zci u c.1
      · refine ⟨_, ZC.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => ZaF _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := ZoN c.1 _ _ ho hr hP (Zjw hP c.2.1) (Zjw hP c.2.2)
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
def Zap (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then Zap u d P vs (Nat.add acc 1)
    else if avD u d P m then Zap u d P vs acc
    else none
def ZbL (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def Zgb (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : ZP) : Bool :=
  match Zap u c.1 c.2.2.2 rest 0 with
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
    Zn u bank (RF f v) :=
  ZxY dom hP (by simpa only [av, avD] using h)
lemma Zbw {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), Zap u d P l acc = some s0 →
      (∀ v ∈ l, Zn u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [Zap, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold Zap at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := Zbw dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ZbE dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := Zbw dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ZbE dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
lemma Zjx {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, Zbm]; exact Nat.add_le_add (ZjN dom v) ih
lemma ZgR {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Zr Row)) :
    ZbL d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [ZbL, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (ZjN dom a) _
lemma Zjy (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zac rest a b z ka kb).map observe).map (Zm f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [Zac, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def ZbY (u : Bool) (_R : List Nat) (T : Nat) (c : ZP) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Zr Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Zu (Zm f (observe (W T))) ∧ ZC u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, ZC u (roots.map observe) p bank → Zn u bank (Zm f (observe (W T))) → c.2.1 ≤ p
lemma ZoP {u R T c k rest a b o ka kb} (hc : ZbY u R T c) (ho : Zci u o = true)
    (nd : (Zac rest a b (nb o a b) ka kb).Nodup)
    (h : Zgb u k rest a b (nb o a b) ka kb c = true) :
    Zw u (W T) k (Zac rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold Zgb at h
  cases hr0 : Zap u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := Zbw dom hP rest 0 s0 hr0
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
        (sumc c.1 rest + cn c.1 (nb o a b)) + (ZbL c.1 ka a + ZbL c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = ZbL c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = ZbL c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ZC u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Zn u bank' (RF f (nb o a b)) ∧
        (∀ v, Zn u bank v → Zn u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (ZbL c.1 ka a + ZbL c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := ZoN o a b ho hr hP (ZbE dom hP ha') (ZbE dom hP hb')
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
    have supp : supply u bank' (((Zac rest a b (nb o a b) ka kb).map observe).map (Zm f)) := by
      rw [Zjy]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Zn u bank' v := by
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
    have bound := ZdC f (ZqX run _ nd rfl) nc r1 supp lo
    rw [Zjy, Zbm] at bound
    have m1 := ZgR dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := ZgR dom kb b (rest.map (RF f))
    have m3 := Zjx dom rest
    have m4 := ZjN dom (nb o a b)
    omega
def ZR (u : Bool) (Z : List ZI) (c : Nat × List (Nat × Nat × Nat)) : ZP :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, ZiB u (ZiC s.1 s.2.2.1) c.2)
lemma ZB {u R T} {Z : List ZI} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, Zd u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ZR u Z), ZbY u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (ZiC (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [ZfZ dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := ZoO q.2 (ZC.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [ZR, Nat.zero_add] using b1, b2, lo⟩
def Zbk (_l : List Nat) (v : Nat) : Nat := v
lemma ZoQ : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (Zbk l a) = W (Zbk l b) → W a = W b := by
  intro l hl a b h
  exact h
def ZhU (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
lemma ZjO {u T k} (l : List Nat) (hT : ZhU T l = true) (s : List Nat)
    (h : Zw u (W T) k ((s.map (Zbk l)).map W).toFinset) : Zw u (W T) k (s.map W).toFinset := by
  rw [show (s.map (Zbk l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def Zy (q : KwD) : KwM := q
def ZjP (_T : Nat) (_q : KwD) : Bool := false
def ZoR (_l : List Nat) (_q : KwM) : Bool := false
lemma Zra {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : ZjP T q = true) (h : ZoR l (Zy q) = true) : Zw false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
lemma Zcu (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
lemma Zgc (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := Zcu (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
lemma Zbl {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
lemma ZaN (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := Zgc b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
lemma Zdl {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
lemma ZiD {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [ZQ, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
lemma Zdm {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← ZiD hv]
  rw [ZaN, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
lemma Zbe {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
def ZV (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (ZV N m) (Nat.pow 2 N))
lemma Zcx (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (ZV N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [ZV, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := Zcx N m x hx
    change x * (1 + ZV N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (ZV N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * ZV N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + ZV N m * x * 2 ^ N < 2 ^ N + ZV N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = ZV N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * ZV N m + 1) * 2 ^ N := by rw [Nat.mul_comm (ZV N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
lemma Zcy (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (ZV N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (ZV N (m + 1)) = 2 ^ N * Nat.mul x (ZV N m) + x := by
      change x * (1 + ZV N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (ZV N m)]
      rw [Nat.mul_comm (ZV N m) x, Nat.mul_comm (x * ZV N m) (2 ^ N)]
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
      exact Zcy N m x hx i' j (by omega) hj
def Zai (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif Zcw w m then blkM else 0) (Nat.mul (Zai blkM pow2N w ms) pow2N)
lemma ZiE (N w : Nat) : ∀ P : List Nat,
    Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, Zai, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := ZiE N w ps
    simp only [List.map_cons, Zai, List.length_cons, Nat.succ_mul, ZaM]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
lemma ZiF (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, Zai, Zal, ZaM]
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
      exact ZiF N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def ZN (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif Zcw w m then 1 else 0) (Nat.mul (ZN w ms) 2)
lemma ZbZ (w : Nat) : ∀ Q : List Nat, ZN w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, ZN, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := ZbZ w qs
    simp only [List.map_cons, ZN, List.length_cons, Nat.pow_succ, ZaM]
    change ((bif w.testBit q then 1 else 0) ||| (ZN w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
lemma Zdn (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (ZN w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, ZN, Zal, ZaM]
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
      exact Zdn w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
lemma Zgd {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Zw uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := Zbe hlt hne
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
  · obtain ⟨v, hv, hvp, hvq⟩ := Zct run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [Zx]; exact hpi.2) (by rw [Zx]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [Zx] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := Zbc run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [Zx, Zx, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [Zx, Zx]; exact hw0 x hx
def Zcl : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: Zcl 15 [x] xs
  | n + 1, acc, x :: xs => Zcl n (x :: acc) xs
def Zi (l : List α) : List (List α) := Zcl 16 [] l
lemma ZoS {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ Zcl k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold Zcl at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold Zcl at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold Zcl at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
lemma ZoT {l b : List α} {x : α} (hb : b ∈ Zi l) (hx : x ∈ b) : x ∈ l := by
  rcases ZoS hb hx with h | h
  · cases h
  · exact h
def Zbx (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
lemma Zcz {l : List α} {i : Nat} {x : α} (h : Zbx (Zi l) i = some x) : x ∈ l := by
  unfold Zbx at h
  cases hb : nth (Zi l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact ZoT (ZbA hb) (ZbA h)
abbrev ZK := List ZP × List KwD × List (List Nat) × List Nat × List Nat
def ZK.cuts (t : ZK) : List ZP := t.1
def ZK.kws (t : ZK) : List KwD := t.2.1
def ZK.perms (t : ZK) : List (List Nat) := t.2.2.1
def ZK.mts (t : ZK) : List Nat := t.2.2.2.1
def ZK.xts (t : ZK) : List Nat := t.2.2.2.2
def ZdE (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match Zbx cuts i with
    | some c => Zgb u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match Zbx kwms (Nat.sub i n0) with
      | some q => ZoR (Zab rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), Zbx nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := Zab rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => ZO w s) else kd.all (fun w => ZO (Zbk l w) s))
    | _, _ => false
def ZS : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match ZS ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def Zby (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if ZdE u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def Zaa (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match Zby u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match Zby u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match Zby u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  Zby u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def ZaB (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZO z0 s then some hs
      else Zaa true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || ZO z1 s then some hs1
      else Zaa true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || ZO z2 s then some hs2
      else Zaa true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || ZO z3 s then some hs3
    else Zaa true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZO z0 s then some hs
      else Zaa false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || ZO z1 s then some hs1
    else Zaa false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def Zds (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match ZaB u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => Zds u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def Zge (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match Zds u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => Zge u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def ZvH (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := Zai blkM pow2N w PM
  let vw := Nat.mul (ZN w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def ZjQ (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(ZO T s)) then none
  else
    let winfo := s.map (ZvH u blkM pow2N repM allM PM QM)
    Zge u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (ZS winfo) 0 hs
def ZbM (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZP)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match ZjQ u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => ZbM u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev ZJ (u : Bool) (R : List Nat) (T : Nat) (t : ZK) : Prop :=
  (∀ c ∈ t.cuts, ZbY u R T c) ∧ t.kws.all (ZjP T) = true ∧ t.perms.all (ZhU T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def ZdF (T : Nat) (t : ZK) : Bool :=
  t.kws.all (ZjP T) && t.perms.all (ZhU T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
lemma ZH {u R T t} (hc : ∀ c ∈ t.cuts, ZbY u R T c) (h : ZdF T t = true) : ZJ u R T t := by
  simp only [ZdF, ZoI, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
lemma ZjR {u R T t k next o rest a b ja jb i} (ht : ZJ u R T t)
    (hn : ∀ s ∈ next, Zw u (W T) k (s.map W).toFinset)
    (ho4 : Zci u o = true) (nk : (Zac rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zab rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : ZdE u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next) rest a b (nb o a b) ja jb i = true) :
    Zw u (W T) k (Zac rest a b (nb o a b) ja jb).toFinset := by
  unfold ZdE at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : Zbx (Zi next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ Zab rest a b (nb o a b) ja jb, ZO (Zbk l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (ZbA hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [ZhU, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← Zcj]
          apply ZjO l hsym
          have hsub : (((Zab rest a b (nb o a b) ja jb).map (Zbk l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((Zab rest a b (nb o a b) ja jb).map (Zbk l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (Zbk l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, ZoQ l hlt5 he⟩
            exact hgen _ (ZgP nk)
          have hcard : (s.map W).toFinset.card ≤ (((Zab rest a b (nb o a b) ja jb).map (Zbk l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (Zcz hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : Zbx (Zi (t.kws.map Zy)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← Zcj]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Zcz hg)
          have hqok : ZjP T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (Zab rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [ZdB]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [Zac, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact Zra (ZgP nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : Zbx (Zi t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact ZoP (ht.1 q (Zcz hg)) ho4 nk hi
def ZaY (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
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
lemma ZdG (u : Bool) (P Q : List Nat) : ZF u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
lemma ZW {u P Q m1 m2 l1 l2} (h1 : ZF u P Q m1 l1) (h2 : ZF u P Q m2 l2) :
    ZF u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [Zal, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
lemma ZaC {u P Q x} (hx : ZaY u P Q x) : ZF u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
lemma ZsI (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (ZN w (Q.map (Nat.pow 2))) (ZV Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    ZaY u P Q (w, Zai (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (Zai (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (Zai (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (ZN w (Q.map (Nat.pow 2))) (ZV N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := ZiE N w P
  have hvw : vw < 2 ^ (M * N) := Zcx N M (ZN w (Q.map (Nat.pow 2))) (ZbZ w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact Zdl
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := ZiF N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [Zcy N M (ZN w (Q.map (Nat.pow 2))) (ZbZ w Q) i j hi hj, Zdn w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, Zdm hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, ZQ, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, ZaX, etu, etv']
    simp only [↓reduceIte]
lemma ZgS (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, ZaY u P Q x) →
    ZF u P Q ((ZS ws).headD 0) (ws.map Prod.fst)
  | [], _ => ZdG u P Q
  | x :: xs, hxs => by
    have ih := ZgS u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := ZaC (hxs x (List.mem_cons_self ..))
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
lemma ZdH {u : Bool} {P Q : List Nat} {z kz : Nat}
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
lemma ZdI {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ZF u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ Zdl
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [ZQ, Zdm hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [ZaX, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
lemma Zax (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (Zac rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [Zac, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
lemma Zcm {u : Bool} {R : List Nat} {T0 : Nat} {t : ZK} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : ZJ u R T0 t) (hn : ∀ sx ∈ next, Zw u (W T0) k (sx.map W).toFinset)
    (ho4 : Zci u o = true) (nk : (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zab (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : ZF u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : Zby u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Zw u (W T0) k (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold Zby at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : ZdE u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact ZjR ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact Zgd ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
lemma ZiG {u : Bool} {R : List Nat} {T0 : Nat} {t : ZK} {k : Nat}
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
    (hchk : Zaa u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Zw u (W T0) k (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : Zci u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [Zci, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (Zac (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := ZaG jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, ZaG ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases Zaz hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases Zaz h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ Zab (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases ZjM hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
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
  set cuts := Zi t.cuts
  set kwms := Zi (t.kws.map Zy)
  set nx := Zi next
  set m0 := Nat.lor kRest kz
  cases h1 : Zby u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : Zby u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : Zby u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact Zcm ht hn opk nk sub rlen_eq hfit (ZW hkR hkz) (Zax (prefWs ++ bsWs) a b z false false) hchk
        · exact Zcm ht hn opk nk sub rlen_eq hfit (by have h := ZW (ZW hkR hkz) hkb; rwa [List.append_assoc] at h) (Zax (prefWs ++ bsWs) a b z false true) h3
        · exact Zcm ht hn opk nk sub rlen_eq hfit (by have h := ZW (ZW hkR hkz) hka; rwa [List.append_assoc] at h) (Zax (prefWs ++ bsWs) a b z true false) h2
        · exact Zcm ht hn opk nk sub rlen_eq hfit (by have h := ZW (ZW hkR hkz) (ZW hka hkb); rwa [List.append_assoc] at h) (Zax (prefWs ++ bsWs) a b z true true) h1
lemma Zjp {u : Bool} {R : List Nat} {T : Nat} {t : ZK} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : ZJ u R T t) (hn : ∀ sx ∈ next, Zw u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : ZaY u t.mts t.xts (a, ua, va, kaM)) (hb : ZaY u t.mts t.xts (b, ub, vb, kbM))
    (hkR : ZF u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : ZaB u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Zw u (W T) k (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    ZiG ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (ZaC ha) (ZaC hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold ZaB at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s then some hs
        else Zaa false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := Zaw hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := ZdH (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [ZQ, ZQ, Zal, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ZQ, ZQ]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := Zaw hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZO (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := ZdH (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [ZQ, Zal, ZQ, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [Zal, Zal]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s then some hs
        else Zaa true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZO (Nat.lor a b) s then some hs1
          else Zaa true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZO (Nat.xor a (Nat.land a b)) s then some hs2
            else Zaa true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := Zaw hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := ZdI (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [ZQ, ZQ]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := Zaw hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZO (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := ZdI (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [Zal, Zal]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := Zaw hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZO (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := ZdI (u := true) (z := nb 2 a b) (@Zbl ua ub _ ha.1) (@Zbl va vb _ ha.2.1) (fun i j hi hj => by
              rw [ZaN, ZaN, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [ZaX, ZQ, ZaX, ZQ]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := Zaw hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || ZO (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := ZdI (u := true) (z := nb 3 a b) (@Zbl ub ua _ hb.1) (@Zbl vb va _ hb.2.1) (fun i j hi hj => by
              rw [ZaN, ZaN, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [ZaX, ZQ, ZaX, ZQ]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
lemma Zjz {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZP)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaY u P Q x) → ZF u P Q prefK prefWs →
    Zds u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (ZS ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      ZF u P Q kRest (pW ++ bW) ∧
      ZaB u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaY u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, ZaY u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := ZgS u P Q tl htl
      unfold Zds at hgo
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
        have hkR := ZW hkP hsf_cov
        cases hpk_eq : ZaB u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : ZF u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZW (ZaC hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : Zds u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (ZS tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
lemma ZsJ {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZP)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaY u P Q x) → ZF u P Q prefK prefWs →
    Zge u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (ZS ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZF u P Q kRest (pW ++ bW) ∧
        ZaB u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZF u P Q kRest (pW ++ bW) ∧
        ZaB u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaY u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, ZaY u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold Zge at hgo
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
        cases hbk0 : Zds u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : Zds u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (ZS tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := Zjz tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := Zjz tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : ZF u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZW (ZaC hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : Zge u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (ZS tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
lemma ZvI {u R T E t k next s hs hs_out} (hB : ZA T R E = true) (ht : ZJ u R T t)
    (hn : ∀ sx ∈ next, Zw u (W T) k (sx.map W).toFinset)
    (h : ZjQ u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next) s hs = some hs_out) :
    Zw u (W T) (k + 1) (s.map W).toFinset := by
  have b := ZbK hB
  unfold ZjQ at h
  dsimp only at h
  cases hpre : asc s && !(ZO T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := ZgQ ha
    have lt := (Zix ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := ZcM (lt x hx) b.1 e; subst this
      have : ZO x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (ZvH u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (ZV t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, ZaY u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact ZsI u t.mts t.xts (lt w hw)
    apply ZoK ndW hTm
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
    have hgo' : Zge u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
        s [] winfo s (ZS winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := ZsJ winfo s [] 0 hs hs_out hfst.symm hwinfo (ZdG u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        ZaY u t.mts t.xts (p1, u1, v1, k1) → ZaY u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ZF u t.mts t.xts kRest (pW ++ bW) →
        ZaB u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Zw u (W T) k (Zac (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact Zjp ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (ZfY d a c) fits
      have e : (Zak (s.map W) (W a) (W c) d ka kb).toFinset = (Zac (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold Zak Zac; rw [ZfY]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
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
      have hfl := ZoB hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [ZfY]; exact (Zis hd _ _).symm) fits
      have e : (Zak (s.map W) (W a) (W c) d ka kb).toFinset = (Zac (pW ++ bW) c a (nb (Zcc d) c a) kb ka).toFinset := by
        unfold Zak Zac; rw [ZfY, Zis hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
lemma ZcA {u R T E t k next} (hB : ZA T R E = true) (ht : ZJ u R T t)
    (hn : ∀ sx ∈ next, Zw u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    ZbM u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next) Ws hs = true →
    Zt u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold ZbM at hl
    cases h1 : ZjQ u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZV t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact ZvI hB ht hn h1
      · exact ZcA hB ht hn ss hs' hl st hst
def ZoU (t : ZK) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ZV t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ZL (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : ZK)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List ZP)) (kwms : List (List KwM)) : Prop :=
  ZA T R E = true ∧ ZJ u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = ZV t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = Zi t.cuts ∧ kwms = Zi (t.kws.map Zy)
lemma ZE {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : ZA T R E = true) (ht : ZJ u R T t)
    (hc : ZoU t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    ZL u R T E t n0 n1 blkM M N pow2N repM allM PM QM (Zi t.cuts) (Zi (t.kws.map Zy)) := by
  simp only [ZoU, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
lemma Zo {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : ZL u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : Zt u T k next) (hnl : nl = next.length) (hnx : nx = Zi next)
    (h : ZbM u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    Zt u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact ZcA hB ht hI Wpart hs h
def ZdJ (cs : List (List Nat)) (i : Nat) : Nat :=
  match Zbx cs i with | some v => v | none => 0
def ZiH : List Nat → List Nat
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
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: ZiH ws
def Zgf (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => Zgf v n (v :: acc)
def Zbz (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := ZdJ pal b
      Zbz pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := ZdJ pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        Zbz pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            Zbz pal prev n rest2 (Zgf prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else Zbz pal prev n rest (Zgf prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := ZdJ pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            Zbz pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            Zbz pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            Zbz pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            Zbz pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def Zb (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  Zbz pal 0 tokens (ZiH ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ZX : List Sig := Zah [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (ZX.getD i.val zero)
lemma ZsK : List.ofFn (fun i : Fin 6 => ZX.getD i.val zero) = ZX := rfl
lemma sampled (r : Row) : List.ofFn (sample r) = ZX.map (bit r) := by rw [← ZsK, List.map_ofFn]; rfl
lemma ZoV : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
lemma ZgT (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (Zx r (xN 0)).trans (Zbu 0 r)
  | ⟨1, _⟩ => exact (Zx r (xN 1)).trans (Zbu 1 r)
  | ⟨2, _⟩ => exact (Zx r (xN 2)).trans (Zbu 2 r)
  | ⟨3, _⟩ => exact (Zx r (xN 3)).trans (Zbu 3 r)
  | ⟨4, _⟩ => exact (Zx r (xN 4)).trans (Zbu 4 r)
  | ⟨5, _⟩ => exact (Zx r (xN 5)).trans (Zbu 5 r)
lemma ZoW (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (ZgT r)
  rw [he]; exact ZoV r
lemma ZiI (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [Zx]; simp only [fOf, ZoW]
lemma ZjA (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates ZX).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← ZoG, Ziv _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def ZhV (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
lemma ZiJ (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (ZhV b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [ZgT]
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
lemma Zjq (x : Fin 6 → Bool) :
    sample (ZhV (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [ZiJ]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
lemma Zjr {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates ZX).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates ZX).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← Zjq x]
  change (C.wires (List.ofFn (sample (ZhV (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← ZjA C h C.output (ZhV (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', ZiI]
lemma ZoX (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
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
      exact ZoX g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma Zbf (gs : List Gate)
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
private lemma ZdK (gs : List Gate) (h : gs.countP ZG = 1) :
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
private lemma ZbN (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma ZbO (p q : Nat) (hle : p &&& q = p) :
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
private lemma ZdL {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma Zbs (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma ZiK (gs : List Gate) :
    gs.countP ZG + gs.countP (fun q => !ZG q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases ZG g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def ZjS (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
def ZD (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ ZD T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        ZD T n k (m - 1) (insert (neg a) U))
lemma ZD.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, ZD T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
lemma ZD.stop' {T : Sig} (n k m : Nat) (hp : proper T) : ZD T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
lemma ZD.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : ZD T n k m (insert (bin d a b) U)) :
    ZD T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZD.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : ZD T n k m (insert (neg a) U)) : ZD T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZD.mono {T : Sig} : ∀ {n k m S}, ZD T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → ZD T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
lemma ZD.proper_mem {T : Sig} {n k m S} (h : ZD T n k m S) : ∀ x ∈ S, proper x := by
  refine ZD.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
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
lemma ZD.size {T : Sig} {n k m S} (h : ZD T n k m S) : S.card ≤ k + 1 := by
  refine ZD.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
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
lemma ZD.diff {T : Sig} {n k m S} (h : ZD T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine ZD.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [Zav, Zav, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [Zaj, Zaj, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
lemma ZcN {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [Zav] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
lemma ZD.markov {T : Sig} {n k m S} (h : ZD T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine ZD.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (ZcN hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (ZcN hd h12) (ZcN hd h23) (ZcN hd h34)⟩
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
noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (Zm f (observe s))
lemma ZaZ (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (Zm f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
lemma ZcB (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (Zm f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
lemma Zas (f : Row → Row) (a : Sig) :
    Zm f (observe (neg a)) = inv (Zm f (observe a)) := by
  rw [Zjv]; rfl
lemma ZD.contract {T : Sig} {n k m S} (h : ZD T n k m S) (f : Row → Row)
    (nc : ¬Zu (Zm f (observe T))) :
    ∀ {roots : List (Zr Row)} {p bank}, ZC true roots p bank →
      (∀ s ∈ S, Zn true bank (Zm f (observe s))) →
      ∃ q next, ZC true roots q next ∧ Zn true next (Zm f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine ZD.ind (motive := fun k _ S => ∀ {roots : List (Zr Row)} {p bank}, ZC true roots p bank →
      (∀ s ∈ S, Zn true bank (Zm f (observe s))) →
      ∃ q next, ZC true roots q next ∧ Zn true next (Zm f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := Zdk roots d (Or.inl hd) hp ha hb
    rw [← Zbr, ← ZfW] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Zn true n1 (Zm f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [ZcB f hu] at le2
    have m1 := ZaZ f a (insert b U)
    have m2 := ZaZ f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Zn true bank (Zm f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [Zas]; exact ZaV rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [ZcB f hu, Zas, Zdq] at le2
    have m1 := ZaZ f a U
    exact ⟨q, nx, r2, hT, by omega⟩
def ZaO (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
lemma ZdM {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply Zao; intro r; rw [Zaj, Zx, Zx, ZaX]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
lemma ZcO {T Tp : Nat} (h : ZaO T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [ZaO, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, ZdM])
lemma ZgU {T Tp : Nat} (h : ZaO T Tp = true) (f : Row → Row) {bank : List (Zr Row)}
    (ha : Zn true bank (Zm f (observe (W T)))) : Zn true bank (Zm f (observe (W Tp))) := by
  rcases ZcO h with e | e
  · rwa [← e]
  · rw [e, Zas] at ha
    have := ZaV rfl ha; rwa [ZaR] at this
lemma ZvJ {T Tp : Nat} (h : ZaO T Tp = true) (f : Row → Row)
    (nc : ¬Zu (Zm f (observe (W Tp)))) : ¬Zu (Zm f (observe (W T))) := by
  rcases ZcO h with e | e
  · rwa [e]
  · rw [e, Zas]; intro hc; exact nc (ZaR (Zm f (observe (W Tp))) ▸ Zay hc)
def ZbF (k : Nat) (l : List Nat) (c : ZP) : Bool :=
  match Zap true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma ZjT (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
lemma Zrb {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : ZP} (hc : ZbY true R Tp c) (hr : ZaO T Tp = true)
    (nd : (l.map W).Nodup) (h : ZbF k l c = true) : ∀ n m, ¬ZD (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold ZbF at h
  cases hr0 : Zap true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := Zbw dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Zn true bank (Zm f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (ZvJ hr f nc) hreach hs
    have hb := lo q nx r2 (ZgU hr f hT)
    rw [ZjT f nd] at le2
    have := Zjx dom l
    omega
def tbP (w r : Nat) : Bool := Zcw w (Nat.pow 2 r)
lemma ZoY (w r : Nat) : tbP w r = w.testBit r := ZaM w r
def ZcP (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma ZiL {T k m p q : Nat} {l : List Nat} (h : ZcP T m p q l = true) :
    ∀ n, ¬ZD (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZcP, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, ZoY] at h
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
def Zcd (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
lemma ZgV {T k m c : Nat} {l : List Nat} (h : Zcd T m c l = true) :
    ∀ n, ¬ZD (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [Zcd, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, ZoY, Bool.or_eq_true] at h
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
def ZjU (T p q : Nat) : Bool := Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q)
def ZhW (m p q : Nat) (l : List Nat) : Bool :=
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma Zrc {T m p q : Nat} {l : List Nat} (h1 : ZjU T p q = true) (h2 : ZhW m p q l = true) :
    ZcP T m p q l = true := by
  unfold ZcP; unfold ZjU at h1; unfold ZhW at h2; rw [h1, h2]; rfl
def ZiM (T c : Nat) : Bool :=
  tbP T (c % 64) && !(tbP T (c / 64 % 64)) && tbP T (c / 4096 % 64) && !(tbP T (c / 262144 % 64))
def ZdN (m c : Nat) (l : List Nat) : Bool :=
  Nat.ble m 1 && l.all (fun e => (!(tbP e (c % 64)) || tbP e (c / 64 % 64)) && (!(tbP e (c / 64 % 64)) || tbP e (c / 4096 % 64)) &&
    (!(tbP e (c / 4096 % 64)) || tbP e (c / 262144 % 64)))
lemma ZoZ {T m c : Nat} {l : List Nat} (h1 : ZiM T c = true) (h2 : ZdN m c l = true) :
    Zcd T m c l = true := by
  unfold ZiM at h1; unfold ZdN at h2; unfold Zcd
  simp only [Bool.and_eq_true] at h1 h2 ⊢
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  exact ⟨⟨⟨⟨⟨b1, a1⟩, a2⟩, a3⟩, a4⟩, b2⟩
def Zba (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: Zba w xs
def ZcQ (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || ZO z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def ZcR (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif ZO z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def Zbo (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then ZcQ s k m a b (Zba b (Zba a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => ZcR s k m a (Zba a s)) else [])
abbrev Zh := List Nat × Nat × Nat
def Zbg (T : Nat) (cuts : List ZP) (D : List Zh) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => ZbF k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => ZO x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then ZcP T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => Zcd T m c kid
  | none => false
def ZcS (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then ZhW m (c / 64) (c % 64) kid else ZdN m (c - 4096) kid)
def ZcT (T : Nat) (CP : List Nat) : Bool :=
  CP.all (fun c => bif Nat.blt c 4096 then ZjU T (c / 64) (c % 64) else ZiM T (c - 4096))
def Zaq (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || ZcS T CP kid m then Zaq T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif Zbg T cuts D CH kid k m h then Zaq T cuts D CH CP ks hs' else none
def Zcn (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) (e : Zh) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZO T e.1) then Zaq T cuts D CH CP (Zbo e.1 e.2.1 e.2.2) hs else none
def ZcK (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) : List Zh → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match Zcn T cuts D CH CP e hs with
    | none => false
    | some hs' => ZcK T cuts D CH CP es hs'
def Zsg (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else ZdJ WS (c % B - 1) :: Zsg WS B f (c / B)
def Zk (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List Zh :=
  cs.map (fun c => (Zsg WS B 16 (c / 4), t - c % 4, c % 4))
def unW (n : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => n % 18446744073709551616 :: unW (n / 18446744073709551616) f
def unB (b x : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => x % 2 ^ b :: unB b (x / 2 ^ b) f
def Zj (nc nD : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | p, h :: hs =>
    bif Nat.ble 1048576 h then (nc + (p + (h - 1048576) - 128)) :: Zj nc nD (p + (h - 1048576) - 128) hs
    else h :: Zj nc nD (bif Nat.ble nc h && Nat.blt h (nc + nD) then h - nc else p) hs
def Zsh (T : Nat) (e : Zh) : Prop := ∀ n, ¬ZD (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def Zc (T : Nat) (D : List Zh) : Prop := ∀ e ∈ D, Zsh T e
lemma ZdO (T : Nat) : Zc T [] := fun _ h => by cases h
lemma Za {T D1 D2} (h1 : Zc T D1) (h2 : Zc T D2) : Zc T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
lemma ZbG {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    Zaq T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || ZcS T CP x.1 x.2.2) = true ∨
      ∃ h, Zbg T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold Zaq at hc
    cases he : (Nat.blt (k + 1) kid.length || ZcS T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : Zbg T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact ZbG ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact ZbG ks hs r hc x hx
lemma Zrd {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zh} {CH CP : List Nat}
    (hraw : ZaO T Tp = true) (hcuts : ∀ x ∈ cuts, ZbY true R Tp x) (hD : Zc T D) (hH : ZcT T CP = true)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || ZcS T CP kid m) = true ∨ ∃ h, Zbg T cuts D CH kid k m h = true) :
    ∀ n, ¬ZD (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, hcm, hc⟩ := List.any_eq_true.mp h
      have hh := List.all_eq_true.mp hH c hcm
      cases hb : Nat.blt c 4096
      · rw [hb] at hc hh; exact ZgV (ZoZ hh hc) n run
      · rw [hb] at hc hh; exact ZiL (Zrc hh hc) n run
  unfold Zbg at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact ZgV h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact ZiL h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (ZbA hn)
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
      exact Zrb (hcuts c (ZbA hn)) hraw nd h n m run
lemma Zco {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (Zba w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := Zco hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [Zba, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (ZcM (h x (List.mem_cons_self ..)) hw h')
      simp only [Zba, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
lemma ZiN (w : Nat) : ∀ (l : List Nat), ∀ x ∈ Zba w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold Zba at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ZiN w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
lemma Zpa {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
lemma ZjB {z : Nat} {s : List Nat} (h : z ∈ s) : ZO z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
lemma Zre (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
lemma ZiO {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : ZO z s = false := by
  cases hm1 : ZO z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)
lemma ZjV {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zh} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaO T Tp = true) (hcuts : ∀ x ∈ cuts, ZbY true R Tp x) (hD : Zc T D) (hH : ZcT T CP = true)
    {e : Zh} {hs r : List Nat} (h : Zcn T cuts D CH CP e hs = some r) : Zsh T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold Zcn at h
  cases hst : (asc s && !(ZO T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := ZgQ hasc
  have s64 := (Zix hasc).2
  have allk := ZbG _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ Zbo s k m, (x.1.map W).Nodup → ∀ n, ¬ZD (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => Zrd hraw hcuts hD hH nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcM (s64 a ha) hT ea] at ha
    rw [ZjB ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcM (s64 a ha) hT ea] at ha
    rw [ZjB ha] at hTs; exact Bool.noConfusion hTs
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
        rw [ZfY]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, Zpa hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := Zba y (Zba x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := Zco (s64 x hx) s s64'
        have h2 := Zco (s64 y hy) (Zba x s) (fun t ht => s64 t (ZiN _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ Zbo s k m := by
        unfold Zbo
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold ZcQ
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || ZO (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, ZoJ])⟩, ZiO hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, Zch, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [Zbn (swnd.erase _), Zbn swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (ZcM (s64 x hx) (s64 y hy) e)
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
          rcases Zaz hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases Zaz hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases Zaz hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := ZdM.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := Zba a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := Zco (s64 a ha) s s64'
    have kmem : kid ∈ Zbo s k m := by
      unfold Zbo
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold ZcR
      dsimp only; rw [ZiO hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, Zch, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, ZaS, Zbn swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact Zre (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, ZaG ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases Zaz hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
lemma ZiP {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zh} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaO T Tp = true) (hcuts : ∀ x ∈ cuts, ZbY true R Tp x) (hD : Zc T D) (hH : ZcT T CP = true) :
    ∀ (D' : List Zh) (hs : List Nat), ZcK T cuts D CH CP D' hs = true → Zc T D'
  | [], _, _ => ZdO T
  | e :: es, hs, h => by
    unfold ZcK at h
    cases hst : Zcn T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ZjV hT hraw hcuts hD hH hst
      · exact ZiP hT hraw hcuts hD hH es hs' h x hx
lemma Zdo {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
lemma ZjW (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (ZG g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (ZG g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : ZG g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => ZbJ a)
    have r := ZqW false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold ZaJ represented at r; rw [ZbJ] at r
      exact absurd hp (r.resolve_left hn)
    · rw [ZbJ] at eq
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
      have pa := Zcg hp
      exact ⟨w.getD i zero, Zdo rfl pa.1, pa, rfl⟩
lemma Zrf {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, ZD T n (gs.countP (fun g => !ZG g)) (gs.countP ZG) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, ZD.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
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
      rcases ZjW w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply ZD.two' hd pa pb hab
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
        · apply ZD.one' pa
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
lemma Zjs {T p0 p1 p2 p3 : Nat} (hnm : ZjS T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP ZG := by
  classical
  simp only [ZjS, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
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
      rw [correct]; unfold fOf; have := ZoV ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP ZG) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, ZG g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        ZaH C.gates (Zbf C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (ZbO p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP ZG = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := ZdK C.gates h1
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
        ZaH pre (Zbf pre lgpre hpre) (x p0) (x p1) rfl (ZbO p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        ZaH pre (Zbf pre lgpre hpre) (x p1) (x p2) rfl (ZbO p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        ZaH pre (Zbf pre lgpre hpre) (x p2) (x p3) rfl (ZbO p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [ZbN, ZbN]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [ZbN, ZbN]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := Zbs g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := Zbs g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := ZdL l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply ZaH post (Zbf post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := Zbs g hgop hpre01 hv1
        have hstep01 := ZdL l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply ZaH post (Zbf post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
lemma Zdz {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : ZaO T Tp = true) (hnm : ZjS T p0 p1 p2 p3 = true)
    (hB : ZA Tp [0, 1, 2, 3, 4, 5] E = true) (hf : ZY true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : Zc T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := Zjs hnm C legal correct
  have hsum := ZiK C.gates
  have b := ZbK hB
  have hT64 : T < 2 ^ 64 := by simp only [ZaO, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases ZcO hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply Zcg; rw [Zit]; exact b.2.2.2.2.2
  have goalEq : (execute C.gates ZX).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (ZjA C legal C.output r).trans ((correct (sample r)).trans (ZiI T r).symm)
  obtain ⟨n, S, run, sub⟩ := Zrf C.gates ZX legal pT (Zdo goalEq pT.1)
  have eqS : S = ZX.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases ZcO hraw with e | e
        · rwa [e]
        · rw [e, Zaj, Zaj]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP ZG
  · have nc : ¬Zu (Zm id (observe (W T))) := Zbd pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (ZC.start (u := true) (roots := ZX.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (ZgU hraw id hT)
    omega
  · have m2 : C.gates.countP ZG = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = ZX.toFinset := by
      simp only [ZX, Zah, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
noncomputable def Zgg (p : Nat → Bool) (l : List Nat) : Bool := List.rec true (fun h _ r => p h && r) l
lemma ZcU (p : Nat → Bool) : ∀ l, Zgg p l = l.all p
  | [] => rfl
  | h :: t => by show (p h && Zgg p t) = _; rw [ZcU p t]; rfl
noncomputable def Zdt (z : Nat) (l : List Nat) : Bool := List.rec false (fun x _ r => Nat.beq x z || r) l
lemma Zce (z : Nat) : ∀ l, Zdt z l = ZO z l
  | [] => rfl
  | h :: t => by show (Nat.beq h z || Zdt z t) = _; rw [Zce z t]; unfold ZO; rfl
noncomputable def Zca {α : Type} (l : List α) : Nat := List.rec 0 (fun _ _ r => r + 1) l
lemma ZcV {α : Type} : ∀ l : List α, Zca l = l.length
  | [] => rfl
  | _ :: t => by show Zca t + 1 = _; rw [ZcV t]; rfl
noncomputable def ZiQ {α : Type} (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none) (fun x _ r n => bif Nat.beq n 0 then some x else r (n - 1)) l
lemma ZjC {α : Type} : ∀ (l : List α) (n : Nat), ZiQ l n = nth l n
  | [], _ => rfl
  | x :: t, 0 => rfl
  | x :: t, n + 1 => by
    show (bif Nat.beq (n + 1) 0 then some x else ZiQ t (n + 1 - 1)) = _
    rw [show Nat.beq (n + 1) 0 = false from rfl, Nat.add_sub_cancel, ZjC t n]; rfl
abbrev ZbH := List (List Nat × Nat × Nat)
noncomputable def Zgh (l1 l2 : ZbH) : ZbH := List.rec l2 (fun h _ r => h :: r) l1
lemma ZcW (l2 : ZbH) : ∀ l1, Zgh l1 l2 = l1 ++ l2
  | [] => rfl
  | h :: t => by show h :: Zgh t l2 = _; rw [ZcW l2 t]; rfl
noncomputable def fmR (f : Nat → ZbH) (l : List Nat) : ZbH := List.rec [] (fun h _ r => Zgh (f h) r) l
lemma Zpb (f : Nat → ZbH) : ∀ l, fmR f l = l.flatMap f
  | [] => rfl
  | h :: t => by show Zgh (f h) (fmR f t) = _; rw [ZcW, Zpb f t, List.flatMap_cons]
noncomputable def ZiR (w : Nat) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun x xs r => bif Nat.beq x w then xs else x :: r) l
lemma ZjD (w : Nat) : ∀ l, ZiR w l = Zba w l
  | [] => rfl
  | x :: t => by show (bif Nat.beq x w then t else x :: ZiR w t) = _; rw [ZjD w t]; rfl
noncomputable def Zrg (s : List Nat) (k m a b : Nat) (rest : List Nat) : ZbH :=
  Zgh (let z := Nat.land a b
    bif Nat.beq z 0 || Nat.beq z full || Zdt z s then [] else
    [(z :: a :: b :: rest, k - 1, m), (z :: a :: rest, k - 1, m), (z :: b :: rest, k - 1, m), (z :: rest, k - 1, m)])
   (let z := Nat.lor a b
    bif Nat.beq z 0 || Nat.beq z full || Zdt z s then [] else
    [(z :: a :: b :: rest, k - 1, m), (z :: a :: rest, k - 1, m), (z :: b :: rest, k - 1, m), (z :: rest, k - 1, m)])
lemma ZsL (s : List Nat) (k m a b : Nat) (rest : List Nat) : Zrg s k m a b rest = ZcQ s k m a b rest := by
  unfold Zrg ZcQ
  have e10 : Nat.beq 1 0 = false := rfl
  simp only [e10, ZcW, Zce, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, nb, kept, List.append_nil,
    Nat.beq_refl, Bool.false_eq_true, cond_true, cond_false, ite_true, ite_false, List.cons_append, List.nil_append]
noncomputable def Zrh (s : List Nat) (k m a : Nat) (rest : List Nat) : ZbH :=
  let z := Nat.xor a full
  bif Zdt z s then [] else [(z :: a :: rest, k, m - 1), (z :: rest, k, m - 1)]
lemma ZsM (s : List Nat) (k m a : Nat) (rest : List Nat) : Zrh s k m a rest = ZcR s k m a rest := by
  unfold Zrh ZcR
  simp only [Zce, List.map_cons, List.map_nil, kept, ite_true, Bool.false_eq_true, ite_false]
noncomputable def ZjX (s : List Nat) (k m : Nat) : ZbH :=
  Zgh (bif Nat.blt 0 k then fmR (fun a => fmR (fun b =>
      bif Nat.blt a b then Zrg s k m a b (ZiR b (ZiR a s)) else []) s) s else [])
  (bif Nat.blt 0 m then fmR (fun a => Zrh s k m a (ZiR a s)) s else [])
lemma Zri (s : List Nat) (k m : Nat) : ZjX s k m = Zbo s k m := by
  unfold ZjX Zbo
  simp only [ZcW, Zpb, ZjD, ZsL, ZsM]
noncomputable def Zrj (p : Nat → Bool) (l : List Nat) : Bool := List.rec false (fun h _ r => p h || r) l
lemma ZjE (p : Nat → Bool) : ∀ l, Zrj p l = l.any p
  | [] => rfl
  | h :: t => by show (p h || Zrj p t) = _; rw [ZjE p t]; rfl
noncomputable def ZhX (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  Zrj (fun c => bif Nat.blt c 4096 then
      (bif Nat.beq m 0 then Zgg (fun e => !(tbP e (c / 64)) || tbP e (c % 64)) kid else Zgg (fun e => !(xor (tbP e (c / 64)) (tbP e (c % 64)))) kid)
    else Nat.ble m 1 && Zgg (fun e => (!(tbP e ((c - 4096) % 64)) || tbP e ((c - 4096) / 64 % 64)) &&
      (!(tbP e ((c - 4096) / 64 % 64)) || tbP e ((c - 4096) / 4096 % 64)) &&
      (!(tbP e ((c - 4096) / 4096 % 64)) || tbP e ((c - 4096) / 262144 % 64))) kid) CP
lemma ZsN (x y : Bool) : (!(xor x y)) = (x == y) := by cases x <;> cases y <;> rfl
lemma ZiS (T : Nat) (CP kid : List Nat) (m : Nat) : ZhX CP kid m = ZcS T CP kid m := by
  unfold ZhX ZcS ZhW ZdN; rw [ZjE]; congr 1; funext c
  cases Nat.blt c 4096
  · simp only [Bool.cond_false, ZcU]
  · cases Nat.beq m 0 <;> simp only [Bool.cond_true, Bool.cond_false, ZcU, ZsN]
noncomputable def avR (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ r => (Nat.beq x m || (u && Nat.beq x (Nat.xor d m))) || r) P
lemma Zpc (u : Bool) (d : Nat) (m : Nat) : ∀ P, avR u d P m = avD u d P m
  | [] => rfl
  | x :: t => by
    show ((Nat.beq x m || (u && Nat.beq x (Nat.xor d m))) || avR u d t m) = _
    rw [Zpc u d m t]; unfold avD; rfl
noncomputable def ZhY (u : Bool) (d : Nat) (P : List Nat) (l : List Nat) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun acc => some acc) (fun v _ r acc =>
    bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then r (Nat.add acc 1)
    else bif avR u d P (Nat.land v d) then r acc else none) l
lemma Zdu (u : Bool) (d : Nat) (P : List Nat) : ∀ (l : List Nat) (acc : Nat), ZhY u d P l acc = Zap u d P l acc
  | [], _ => rfl
  | v :: vs, acc => by
    show (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then ZhY u d P vs (Nat.add acc 1)
      else bif avR u d P (Nat.land v d) then ZhY u d P vs acc else none) = _
    rw [Zap, Zpc, Zdu u d P vs, Zdu u d P vs]
    cases (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) <;> cases avD u d P (Nat.land v d) <;> rfl
noncomputable def ZiT (k : Nat) (l : List Nat) (c : ZP) : Bool :=
  match ZhY true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma Zpd (k : Nat) (l : List Nat) (c : ZP) : ZiT k l c = ZbF k l c := by
  unfold ZiT ZbF; rw [Zdu]
noncomputable def ZhZ (T : Nat) (cuts : List ZP) (D : List Zh) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h (Zca cuts) then (match ZiQ cuts h with | some c => ZiT k kid c | none => false) else
  let h1 := h - Zca cuts
  bif Nat.blt h1 (Zca D) then (match ZiQ D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq (Zca e.1) (Zca kid) && Zgg (fun x => Zdt x e.1) kid
    | none => false) else
  let h2 := h1 - Zca D
  bif Nat.blt h2 4096 then ZcP T m (h2 / 64) (h2 % 64) kid else
  match ZiQ CH (h2 - 4096) with
  | some c => Zcd T m c kid
  | none => false
lemma Zrk (T : Nat) (cuts : List ZP) (D : List Zh) (CH : List Nat) (kid : List Nat) (k m h : Nat) :
    ZhZ T cuts D CH kid k m h = Zbg T cuts D CH kid k m h := by
  unfold ZhZ Zbg; simp only [ZcV, ZjC, ZcU, Zce, Zpd]
noncomputable def ZdP (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) (ks : ZbH) : List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → Option (List Nat)) (fun hs => some hs) (fun x _ r hs =>
    bif Nat.blt (x.2.1 + 1) (Zca x.1) || ZhX CP x.1 x.2.2 then r hs else
    match hs with
    | [] => none
    | h :: hs' => bif ZhZ T cuts D CH x.1 x.2.1 x.2.2 h then r hs' else none) ks
lemma ZcC (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) :
    ∀ (ks : ZbH) (hs : List Nat), ZdP T cuts D CH CP ks hs = Zaq T cuts D CH CP ks hs
  | [], _ => rfl
  | (kid, k, m) :: ks, hs => by
    show (bif Nat.blt (k + 1) (Zca kid) || ZhX CP kid m then ZdP T cuts D CH CP ks hs else
      match hs with
      | [] => none
      | h :: hs' => bif ZhZ T cuts D CH kid k m h then ZdP T cuts D CH CP ks hs' else none) = _
    cases hs with
    | nil => rw [Zaq.eq_2, ZcV, ZiS T]; simp only [ZcC T cuts D CH CP ks]
    | cons h hs' => rw [Zaq.eq_3, ZcV, ZiS T]; simp only [Zrk, ZcC T cuts D CH CP ks]
noncomputable def stR (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) (e : Zh) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(Zdt T e.1) then ZdP T cuts D CH CP (ZjX e.1 e.2.1 e.2.2) hs else none
noncomputable def ZdQ (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) (D' : List Zh) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true) (fun e _ r hs =>
    match stR T cuts D CH CP e hs with
    | none => false
    | some hs' => r hs') D'
lemma ZiU (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) :
    ∀ (D' : List Zh) (hs : List Nat), ZdQ T cuts D CH CP D' hs = ZcK T cuts D CH CP D' hs
  | [], _ => rfl
  | e :: es, hs => by
    have hst : stR T cuts D CH CP e hs = Zcn T cuts D CH CP e hs := by
      unfold stR Zcn; rw [Zce, Zri, ZcC]
    show (match stR T cuts D CH CP e hs with
      | none => false
      | some hs' => ZdQ T cuts D CH CP es hs') = _
    rw [hst, ZcK]
    cases Zcn T cuts D CH CP e hs with
    | none => rfl
    | some hs' => exact ZiU T cuts D CH CP es hs'
lemma ZiV {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zh} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaO T Tp = true) (hcuts : ∀ x ∈ cuts, ZbY true R Tp x) (hD : Zc T D) (hH : ZcT T CP = true)
    (D' : List Zh) (hs : List Nat) (h : ZdQ T cuts D CH CP D' hs = true) : Zc T D' :=
  ZiP hT hraw hcuts hD hH D' hs (by rw [← ZiU]; exact h)
def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xffffffff00000000
def w2 : Nat := 0xff00ff00ff00ff00
def w3 : Nat := 0xffffccccffffcccc
def w4 : Nat := 0xfffff0f0fffff0f0
def w5 : Nat := 0xffff0000ffff0000
def w6 : Nat := 0xcccccccccccccccc
def w7 : Nat := 0xf0f0f0f0f0f0f0f0
def w8 : Nat := 0xf0f00000f0f
def w9 : Nat := 0xff00cc00ff00cc00
def w10 : Nat := 0xfffffffffffff0f0
def w11 : Nat := 0xffffffffffffcccc
def w12 : Nat := 0xff00f000ff00f000
def w13 : Nat := 0xaa00aa00aa00aa00
def w14 : Nat := 0xfffffffff0f0f0f0
def w15 : Nat := 0xfffff0f000000000
def w16 : Nat := 13107
def w17 : Nat := 0xf0f0f0f000000000
def w18 : Nat := 3855
def w19 : Nat := 0xffffffffffff0000
def w20 : Nat := 0xf0f0f0f
def w21 : Nat := 0xfffff0f0ffffc0c0
def w22 : Nat := 0xffffffffcccccccc
def w23 : Nat := 0xaaaaa0a0aaaaa0a0
def w24 : Nat := 0xaaaaaaaa00000000
def w25 : Nat := 0xffffffff00000f0f
def w26 : Nat := 0xf0f00003f3f
def w27 : Nat := 0xff00ff00ff00f000
def w28 : Nat := 0xfffffcfcfffffcfc
def w29 : Nat := 0x30300000303
def w30 : Nat := 0xffffc0c0ffffc0c0
def w31 : Nat := 0xff00ff00ff00cc00
def w32 : Nat := 0xaa00a000aa00a000
def w33 : Nat := 0xff00c000ff00c000
def w34 : Nat := 0xffffffffffffc0c0
def w35 : Nat := 0xfcfcfcfcfcfcfcfc
def w36 : Nat := 0xa0a0a0a0a0a0a0a0
def w37 : Nat := 0xaaaa8888aaaa8888
def w38 : Nat := 0xaa008800aa008800
def w39 : Nat := 0xf0f00000000
def w40 : Nat := 0xf0f0f0f0c0c0c0c0
def w41 : Nat := 0xff00fc00ff00fc00
def w42 : Nat := 0xfffff0f0ffff0000
def w43 : Nat := 0xa0a00000a0a
def w44 : Nat := 0xfffffcfc00000000
def w45 : Nat := 0xfffffcfcffffcccc
def w46 : Nat := 0xffffcfcfffffcfcf
def w47 : Nat := 0xf0f0f0f0f0f0c0c0
def w48 : Nat := 16191
def w49 : Nat := 0xaaaa8a8aaaaa8a8a
def w50 : Nat := 0xffffceceffffcece
def w51 : Nat := 0xf0f0f0f0f0f00000
def w52 : Nat := 0xfcfcfcfc00000000
def w53 : Nat := 0xffffffffaaaaa0a0
def w54 : Nat := 0xfffff0f0ccccc0c0
def w55 : Nat := 0xffffcccc00000000
def w56 : Nat := 0xff00f000ff00c000
def w57 : Nat := 0xf0f0c0c0f0f0c0c0
def w58 : Nat := 0xffff0000ffff0f0f
def w59 : Nat := 0xfffffffff0f0c0c0
def w60 : Nat := 0xffffffff00000a0a
def w61 : Nat := 0xfcfcfcfccccccccc
def w62 : Nat := 0x30300003333
def w63 : Nat := 0xaa008a0aaa008a0a
def w64 : Nat := 0xffffa0a0ffffa0a0
def w65 : Nat := 0xcccccfcfcccccfcf
def w66 : Nat := 0xaa00af0faa00af0f
def w67 : Nat := 0xfffffafafffff0f0
def w68 : Nat := 0xaa008f0faa008f0f
def w69 : Nat := 0xfafafafaf0f0f0f0
def w70 : Nat := 0xffff0f0fffff0f0f
def w71 : Nat := 0xff00cf0fff00cf0f
def w72 : Nat := 0xffffcfcfffffcccc
def w73 : Nat := 0xffffeeeeffffcccc
def w74 : Nat := 0xcccccececccccece
def w75 : Nat := 0xf0f0f0f000000f0f
def w76 : Nat := 0xeeeeeeeecccccccc
def w77 : Nat := 0xffffffffa0a0a0a0
def w78 : Nat := 0xaaaaaaaaaaaaa0a0
def w79 : Nat := 0xfffffcfccccccccc
def w80 : Nat := 0xaaaaaaaa00000a0a
def w81 : Nat := 0xffff0a0affff0a0a
def w82 : Nat := 0xff00cf00ff00cf00
def w83 : Nat := 0xfffff0f000000f0f
def w84 : Nat := 0x8888888888888888
def w85 : Nat := 0xa8a8a8a8a8a8a8a8
def w86 : Nat := 0x5555000055550000
def w87 : Nat := 0xa0a0a0a000000000
def w88 : Nat := 0xaaaaaaaa88888888
def w89 : Nat := 0x5f5f5f5f
def w90 : Nat := 0xffffffffff00cc00
def w91 : Nat := 0xffffffffaaaa8888
def w92 : Nat := 0x55555f5f
def w93 : Nat := 0x111100003333
def w94 : Nat := 0xffffccccffffc0c0
def w95 : Nat := 0xff00cc00ff00c000
def w96 : Nat := 0xaaaaaaaaa0a0a0a0
def w97 : Nat := 0xfffffffffcfcfcfc
def w98 : Nat := 0x3030303
def w99 : Nat := 0xff00a000ff00a000
def w100 : Nat := 0x50500000f0f
def w101 : Nat := 0xaaaaafaf00000f0f
def w102 : Nat := 0xeecceecceecceecc
def w103 : Nat := 0xeeeeeeeeeeeeeeee
def w104 : Nat := 0x4444444444444444
def w105 : Nat := 0xf5f5f0f0f5f5f0f0
def w106 : Nat := 0xaaaaaaaaaaaa0000
def w107 : Nat := 0xecececececececec
def w108 : Nat := 0xffffffff0f0f0f0f
def w109 : Nat := 0xaaaaaaaaaaaa8888
def w110 : Nat := 0xffffffffff00f000
def w111 : Nat := 0xfffffffffffffcfc
def w112 : Nat := 771
def w113 : Nat := 0xf0f3f3f
def w114 : Nat := 0xffffffffcccccfcf
def w115 : Nat := 0xf0f0f0f00f0f0f0f
def w116 : Nat := 0xffffffffffffcfcf
def w117 : Nat := 0xaa008800aa00aa22
def w118 : Nat := 0xaa008800aa00bb33
def w119 : Nat := 0xfafafafafafafafa
def w120 : Nat := 0x3333000033330000
def w121 : Nat := 0xffffaa00ffffaa00
def w122 : Nat := 0xaaaaa0a000000000
def w123 : Nat := 0xaaaaa8a8aaaaa8a8
def w124 : Nat := 0xfff0fcf0fff0fcf0
def w125 : Nat := 0xffffccccffffffff
def w126 : Nat := 0xffffffff00000303
def w127 : Nat := 0xaaaa8888aaaaaaaa
def w128 : Nat := 0xfffff0f0fffff3f3
def w129 : Nat := 0xc0c0c0c0c0c0c0c
def w130 : Nat := 0x3300330033003300
def w131 : Nat := 0x5500550055005500
def w132 : Nat := 0x2222222222222222
def w133 : Nat := 0xbbbbaaaabbbbaaaa
def w134 : Nat := 0xf3f3f0f0f3f3f0f0
def w135 : Nat := 0xddddccccddddcccc
def w136 : Nat := 0x5555444455554444
def w137 : Nat := 0xfaf0faf0faf0faf0
def w138 : Nat := 0xffffffffaa00aa00
def w139 : Nat := 0xeeeeececeeeeecec
def w140 : Nat := 0xfafaf8f8fafaf8f8
def w141 : Nat := 0xffffececffffecec
def w142 : Nat := 0xfffffcfcf0f0f0f0
def w143 : Nat := 0xffff0000ffff3333
def w144 : Nat := 0x55557777
def w145 : Nat := 0xffff0f0fffff0000
def w146 : Nat := 0xcccccfcfcccccccc
def w147 : Nat := 0x131300001313
def w148 : Nat := 0x1111131311111313
def w149 : Nat := 0xff00cc00ff00ff00
def w150 : Nat := 0xff00cc00ff00ff33
def w151 : Nat := 0xfffff0f00f0f0f0f
def w152 : Nat := 0x3232323232323232
def w153 : Nat := 0xa0a0a0a0a0a0a0a
def w154 : Nat := 0xf4f4f4f4f4f4f4f4
def w155 : Nat := 0xdddd8888dddd8888
def w156 : Nat := 0xf5f5f4f4f5f5f4f4
def w157 : Nat := 0xa000a000a000a000
def w158 : Nat := 0xaa00aa0000000000
def w159 : Nat := 0xffffaaaaffff0000
def w160 : Nat := 0xa0a0a0a
def w161 : Nat := 0xeeeeeeeeeeeecccc
def w162 : Nat := 0xfafafafafafaf0f0
def w163 : Nat := 0xfcfcfcfcfcfc0000
def w164 : Nat := 0xffffa0a0ffff0000
def w165 : Nat := 0xfffffcfcffff0000
def w166 : Nat := 0xffffffffffffa0a0
def w167 : Nat := 0xccccccccccccffff
def w168 : Nat := 24415
def w169 : Nat := 0xffffffff0a0a0a0a
def w170 : Nat := 0xcccccccccececece
def w171 : Nat := 0xffff0303ffff0303
def w172 : Nat := 0x3030f0f0f0f
def w173 : Nat := 0x1111111111113333
def w174 : Nat := 0xff00fc00ff00cc00
def w175 : Nat := 0xfff0fcf000000000
def w176 : Nat := 0xfffffcf0fffffcf0
def w177 : Nat := 0xffffccccffffcfcf
def w178 : Nat := 0xffffcccc00003333
def w179 : Nat := 0xffffcfcf00000f0f
def w180 : Nat := 0xffffcfcf00000000
def w181 : Nat := 0xf0f0f0f0f0f00f0f
def w182 : Nat := 0xfffff0f0ff00c000
def w183 : Nat := 0xffffe0e0ffffc0c0
def w184 : Nat := 0xfffff0f0aaaa8080
def w185 : Nat := 0xaaaa8888aaaa8a8a
def w186 : Nat := 0xff00cc00ff00cf00
def w187 : Nat := 0xff00cc00ff00cf0f
def w188 : Nat := 0xaaaaa0a0aaaaa2a2
def w189 : Nat := 0xaa008a00aa008a00
def w190 : Nat := 0xaaaaaaaaaaaa8a8a
def w191 : Nat := 0xffffcfcfffffc0c0
def w192 : Nat := 0xaa008800aa008a0a
def w193 : Nat := 0xff00cf0fff00c000

def Zdv : Nat := 7378697629483820646
def ZiW : List Nat := [0,1]
def ZvK : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
lemma ZaT : ZA Zdv ZiW ZvK = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZvL : List ZI := []
lemma ZsO : ∀ p ∈ ZvL, Zd true ZiW Zdv p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zzh : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZjY : ZK := (Zzh.map (ZR true ZvL),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxZ : ZJ true ZiW Zdv ZjY := ZH (ZB ZsO (by decide +kernel)) (by decide +kernel)
def Zya : List Nat := [2,4]
def Zyb : List Nat := [1,8]
def ZvM := Zi ZjY.cuts
def ZvN := Zi (ZjY.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvO : ZL true ZiW Zdv ZvK ZjY 0 0 3 2 2 4 5 15 Zya Zyb ZvM ZvN := ZE ZaT ZxZ (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzi : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZiX : List (List Nat) := [[w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvP : Zt true Zdv 2 ZiX := Zo (nl := 0) (nx := []) (Zb Zzi 0 []) ZvO (Zs true Zdv 1) rfl rfl (by decide +kernel)
def ZAg := Zi ZiX
set_option maxRecDepth 16384 in
lemma ZAh : 1 = ZiX.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zbh : ZY true ZiW Zdv 3 := Zv ZaT ZvP (by decide +kernel)

def ZcD : Nat := 1880844493789993498
def Zgi : List Nat := [0,1,2]
def ZvQ : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZcE : ZA ZcD Zgi ZvQ = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvR : Zd true Zgi ZcD (51,3,[0,2],false) := Zl (w := 0) ZcE ZaT Zbh (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrl : List ZI := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsP : ∀ p ∈ Zrl, Zd true Zgi ZcD p := by
  intro p hp
  simp only [Zrl, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZvR
set_option maxRecDepth 16384 in
def Zzj : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZjZ : ZK := (Zzj.map (ZR true Zrl),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyc : ZJ true Zgi ZcD ZjZ := ZH (ZB ZsP (by decide +kernel)) (by decide +kernel)
def Zyd : List Nat := [2,8,16]
def Zye : List Nat := [1,4,32,64,128]
def ZvS := Zi ZjZ.cuts
def ZvT := Zi (ZjZ.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvU : ZL true Zgi ZcD ZvQ ZjZ 1 1 31 3 5 32 1057 32767 Zyd Zye ZvS ZvT := ZE ZcE Zyc (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzk : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZiY : List (List Nat) := [[w0,w6,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvV : Zt true ZcD 3 ZiY := Zo (nl := 0) (nx := []) (Zb Zzk 2 [480]) ZvU (Zs true ZcD 2) rfl rfl (by decide +kernel)
def ZAi := Zi ZiY
set_option maxRecDepth 16384 in
lemma ZAj : 1 = ZiY.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZiZ : ZY true Zgi ZcD 4 := Zv ZcE ZvV (by decide +kernel)

def ZcF : Nat := 10995706271387654296
def Zgj : List Nat := [0,1,2]
def ZvW : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zja : ZA ZcF Zgj ZvW = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvX : Zd true Zgj ZcF (240,3,[0,1],true) := Zl (w := 4) Zja ZaT Zbh (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrm : List ZI := [(240,3,[0,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsQ : ∀ p ∈ Zrm, Zd true Zgj ZcF p := by
  intro p hp
  simp only [Zrm, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZvX
set_option maxRecDepth 16384 in
def Zzl : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zka : ZK := (Zzl.map (ZR true Zrm),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyf : ZJ true Zgj ZcF Zka := ZH (ZB ZsQ (by decide +kernel)) (by decide +kernel)
def Zyg : List Nat := [8,16,128]
def Zyh : List Nat := [1,2,4,32,64]
def ZvY := Zi Zka.cuts
def ZvZ := Zi (Zka.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwa : ZL true Zgj ZcF ZvW Zka 1 1 31 3 5 32 1057 32767 Zyg Zyh ZvY ZvZ := ZE Zja Zyf (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzm : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjb : List (List Nat) := [[w0,w6,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwb : Zt true ZcF 3 Zjb := Zo (nl := 0) (nx := []) (Zb Zzm 2 [480]) Zwa (Zs true ZcF 2) rfl rfl (by decide +kernel)
def ZAk := Zi Zjb
set_option maxRecDepth 16384 in
lemma ZAl : 1 = Zjb.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwc : ZY true Zgj ZcF 4 := Zv Zja Zwb (by decide +kernel)

def Zdw : Nat := 3327647950551526958
def Zjc : List Nat := [0,1,2]
def Zwd : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
lemma Zat : ZA Zdw Zjc Zwd = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zwe : List ZI := []
lemma ZsR : ∀ p ∈ Zwe, Zd true Zjc Zdw p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zzn : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zkb : ZK := (Zzn.map (ZR true Zwe),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyi : ZJ true Zjc Zdw Zkb := ZH (ZB ZsR (by decide +kernel)) (by decide +kernel)
def Zyj : List Nat := [2,4,8,32]
def Zyk : List Nat := [1,16,64,128]
def Zwf := Zi Zkb.cuts
def Zwg := Zi (Zkb.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwh : ZL true Zjc Zdw Zwd Zkb 0 0 15 4 4 16 4369 65535 Zyj Zyk Zwf Zwg := ZE Zat Zyi (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzo : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjd : List (List Nat) := [[w0,w6,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwi : Zt true Zdw 2 Zjd := Zo (nl := 0) (nx := []) (Zb Zzo 0 []) Zwh (Zs true Zdw 1) rfl rfl (by decide +kernel)
def ZAm := Zi Zjd
set_option maxRecDepth 16384 in
lemma ZAn : 1 = Zjd.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZaD : ZY true Zjc Zdw 3 := Zv Zat Zwi (by decide +kernel)

def ZaL : Nat := 718335101489383928
def Zbt : List Nat := [0,1,2,3]
def Zwj : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zbi : ZA ZaL Zbt Zwj = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwk : Zd true Zbt ZaL (13107,4,[2,0,3],false) := Zl (w := 0) Zbi ZcE ZiZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwl : Zd true Zbt ZaL (21845,4,[2,1,3],false) := Zl (w := 0) Zbi ZcE ZiZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwm : Zd true Zbt ZaL (3855,4,[0,1,3],false) := Zl (w := 0) Zbi Zja Zwc (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwn : Zd true Zbt ZaL (4369,3,[2,3],false) := Zl (w := 0) Zbi ZaT Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwo : Zd true Zbt ZaL (3840,3,[0,1],true) := Zl (w := 8) Zbi ZaT Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwp : Zd true Zbt ZaL (43690,3,[1,2,3],false) := Zl (w := 1) Zbi Zat ZaD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwq : Zd true Zbt ZaL (52428,3,[0,2,3],false) := Zl (w := 2) Zbi Zat ZaD (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrn : List ZI := [(13107,4,[2,0,3],false),(21845,4,[2,1,3],false),(3855,4,[0,1,3],false),(4369,3,[2,3],false),(3840,3,[0,1],true),(43690,3,[1,2,3],false),(52428,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsS : ∀ p ∈ Zrn, Zd true Zbt ZaL p := by
  intro p hp
  simp only [Zrn, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zwk
  · exact Zwl
  · exact Zwm
  · exact Zwn
  · exact Zwo
  · exact Zwp
  · exact Zwq
set_option maxRecDepth 16384 in
def Zzp : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
set_option maxRecDepth 16384 in
def Zkc : ZK := (Zzp.map (ZR true Zrn),[],[[]],[3,4,5,6,7,8,11],[0,1,2,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyl : ZJ true Zbt ZaL Zkc := ZH (ZB ZsS (by decide +kernel)) (by decide +kernel)
def Zym : List Nat := [8,16,32,64,128,256,2048]
def Zyn : List Nat := [1,2,4,512,1024,4096,8192,16384,32768]
def Zwr := Zi Zkc.cuts
def Zws := Zi (Zkc.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zje : ZL true Zbt ZaL Zwj Zkc 7 7 511 7 9 512 18049651735527937 9223372036854775807 Zym Zyn Zwr Zws := ZE Zbi Zyl (by decide +kernel)
set_option maxRecDepth 16384 in
def Zro : List (List Nat) := [[4,3,2,5,6,0,8,7,1,11,14,10,12,13,9]]
set_option maxRecDepth 16384 in
def Zjf : List (List Nat) := [[w152,w6,w7,w119,w2],[0x5454545454545454,w0,w7,w35,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwt : Zt true ZaL 4 Zjf := Zo (nl := 0) (nx := []) (Zb Zro 0 []) Zje (Zs true ZaL 3) rfl rfl (by decide +kernel)
def Zwu := Zi Zjf
set_option maxRecDepth 16384 in
lemma Zwv : 2 = Zjf.length := rfl
set_option maxRecDepth 16384 in
def Zjg : List (List Nat) := [[w153,w6,w7,w2],[w129,w0,w7,w2],[w130,w0,w6,w7,w2],[w131,w0,w6,w7,w2],[w0,w6,w7,w119,w2],[w0,w6,w7,w35,w2],[w0,w7,w35,w2],[w6,w7,w119,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zww : Zt true ZaL 5 Zjg := Zo (nl := 2) (nx := Zwu) (Zb Zro 83 [0x3e19e00e13e03e1,0xe13e01e19e00e13e,0xe10e30e00e41e01,0xe12e00e3001e11e0,0x1221e11e03e16e06,0x64413e21e015e06e,0xe073313e25e013e0,385043]) Zje Zwt Zwv rfl (by decide +kernel)
def Zwx := Zi Zjg
set_option maxRecDepth 16384 in
lemma Zwy : 8 = Zjg.length := rfl
set_option maxRecDepth 16384 in
def Zjh : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwz : Zt true ZaL 6 Zjh := Zo (nl := 8) (nx := Zwx) (Zb Zro 23 [0x1b50b008278a92e1,0x1e03b0052652b]) Zje Zww Zwy rfl (by decide +kernel)
def ZAo := Zi Zjh
set_option maxRecDepth 16384 in
lemma ZAp : 1 = Zjh.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkd : ZY true Zbt ZaL 7 := Zv Zbi Zwz (by decide +kernel)

def ZcG : Nat := 718598984280111608
def Zgk : List Nat := [0,1,2,3,4]
def ZwA : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,12,28)]
set_option maxHeartbeats 0 in
lemma Zke : ZA ZcG Zgk ZwA = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwB : Zd true Zgk ZcG (4294901760,7,[0,1,2,3],false) := Zl (w := 16) Zke Zbi Zkd (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrp : List ZI := [(4294901760,7,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsT : ∀ p ∈ Zrp, Zd true Zgk ZcG p := by
  intro p hp
  simp only [Zrp, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZwB
set_option maxRecDepth 16384 in
def Zzq : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zkf : ZK := (Zzq.map (ZR true Zrp),[],[[]],[3,4,5,6,7,8,11,12,13,14,15,19,20,21,22,23,24,27],[0,1,2,9,10,16,17,18,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyo : ZJ true Zgk ZcG Zkf := ZH (ZB ZsT (by decide +kernel)) (by decide +kernel)
def Zyp : List Nat := [8,16,32,64,128,256,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,16777216,134217728]
def Zyq : List Nat := [1,2,4,512,1024,65536,131072,262144,33554432,67108864,268435456,536870912,1073741824,2147483648]
def ZwC := Zi Zkf.cuts
def ZwD := Zi (Zkf.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwE : ZL true Zgk ZcG ZwA Zkf 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) Zyp Zyq ZwC ZwD := ZE Zke Zyo (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzr : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zji : List (List Nat) := [[w0,w6,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwF : Zt true ZcG 7 Zji := Zo (nl := 0) (nx := []) (Zb Zzr 2 [126944]) ZwE (Zs true ZcG 6) rfl rfl (by decide +kernel)
def ZAq := Zi Zji
set_option maxRecDepth 16384 in
lemma ZAr : 1 = Zji.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzs : ZY true Zgk ZcG 8 := Zv Zke ZwF (by decide +kernel)

def Zdx : Nat := 12442509728149187756
def Zjj : List Nat := [0,1,2]
def ZwG : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zbj : ZA Zdx Zjj ZwG = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZwH : List ZI := []
lemma ZsU : ∀ p ∈ ZwH, Zd true Zjj Zdx p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zzt : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zkg : ZK := (Zzt.map (ZR true ZwH),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyr : ZJ true Zjj Zdx Zkg := ZH (ZB ZsU (by decide +kernel)) (by decide +kernel)
def Zys : List Nat := [4,8,32,128]
def Zyt : List Nat := [1,2,16,64]
def ZwI := Zi Zkg.cuts
def ZwJ := Zi (Zkg.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwK : ZL true Zjj Zdx ZwG Zkg 0 0 15 4 4 16 4369 65535 Zys Zyt ZwI ZwJ := ZE Zbj Zyr (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzu : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjk : List (List Nat) := [[w0,w6,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwL : Zt true Zdx 2 Zjk := Zo (nl := 0) (nx := []) (Zb Zzu 0 []) ZwK (Zs true Zdx 1) rfl rfl (by decide +kernel)
def ZAs := Zi Zjk
set_option maxRecDepth 16384 in
lemma ZAt : 1 = Zjk.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZbI : ZY true Zjj Zdx 3 := Zv Zbj ZwL (by decide +kernel)

def Zcb : Nat := 10067950591721114552
def ZcH : List Nat := [0,1,2,3]
def ZwM : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zgl : ZA Zcb ZcH ZwM = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwN : Zd true ZcH Zcb (4369,3,[2,3],false) := Zl (w := 0) Zgl ZaT Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwO : Zd true ZcH Zcb (255,3,[0,2,1],false) := Zl (w := 0) Zgl Zbj ZbI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwP : Zd true ZcH Zcb (65280,3,[2,1,0],true) := Zl (w := 8) Zgl Zat ZaD (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrq : List ZI := [(4369,3,[2,3],false),(255,3,[0,2,1],false),(65280,3,[2,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsV : ∀ p ∈ Zrq, Zd true ZcH Zcb p := by
  intro p hp
  simp only [Zrq, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ZwN
  · exact ZwO
  · exact ZwP
set_option maxRecDepth 16384 in
def Zzv : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def Zkh : ZK := (Zzv.map (ZR true Zrq),[],[[]],[3,4,5,7,8,9,11,15],[0,1,2,6,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyu : ZJ true ZcH Zcb Zkh := ZH (ZB ZsV (by decide +kernel)) (by decide +kernel)
def Zyv : List Nat := [8,16,32,128,256,512,2048,32768]
def Zyw : List Nat := [1,2,4,64,1024,4096,8192,16384]
def ZwQ := Zi Zkh.cuts
def ZwR := Zi (Zkh.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwS : ZL true ZcH Zcb ZwM Zkh 3 3 255 8 8 256 72340172838076673 18446744073709551615 Zyv Zyw ZwQ ZwR := ZE Zgl Zyu (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzw : List (List Nat) := [[0,1,2]]
set_option maxRecDepth 16384 in
def Zjl : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwT : Zt true Zcb 5 Zjl := Zo (nl := 0) (nx := []) (Zb Zzw 6 [0x122108fe0]) ZwS (Zs true Zcb 4) rfl rfl (by decide +kernel)
def ZAu := Zi Zjl
set_option maxRecDepth 16384 in
lemma ZAv : 1 = Zjl.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzx : ZY true ZcH Zcb 6 := Zv Zgl ZwT (by decide +kernel)

def ZcI : Nat := 7318461065330714
def Zgm : List Nat := [0,1,2,3]
def ZwU : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zki : ZA ZcI Zgm ZwU = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwV : Zd true Zgm ZcI (255,4,[0,1,2],false) := Zl (w := 0) Zki ZcE ZiZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrr : List ZI := [(255,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsW : ∀ p ∈ Zrr, Zd true Zgm ZcI p := by
  intro p hp
  simp only [Zrr, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZwV
set_option maxRecDepth 16384 in
def Zzy : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zkj : ZK := (Zzy.map (ZR true Zrr),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyx : ZJ true Zgm ZcI Zkj := ZH (ZB ZsW (by decide +kernel)) (by decide +kernel)
def Zyy : List Nat := [2,8,16]
def Zyz : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def ZwW := Zi Zkj.cuts
def ZwX := Zi (Zkj.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwY : ZL true Zgm ZcI ZwU Zkj 1 1 8191 3 13 8192 67117057 549755813887 Zyy Zyz ZwW ZwX := ZE Zki Zyx (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzz : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjm : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwZ : Zt true ZcI 4 Zjm := Zo (nl := 0) (nx := []) (Zb Zzz 2 [2016]) ZwY (Zs true ZcI 3) rfl rfl (by decide +kernel)
def ZAw := Zi Zjm
set_option maxRecDepth 16384 in
lemma ZAx : 1 = Zjm.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzA : ZY true Zgm ZcI 5 := Zv Zki ZwZ (by decide +kernel)

def ZcJ : Nat := 13744632839234567870
def Zgn : List Nat := [0,1,2]
def Zxa : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zkk : ZA ZcJ Zgn Zxa = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zxb : Zd true Zgn ZcJ (85,3,[1,2],false) := Zl (w := 0) Zkk ZaT Zbh (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrs : List ZI := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsX : ∀ p ∈ Zrs, Zd true Zgn ZcJ p := by
  intro p hp
  simp only [Zrs, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zxb
set_option maxRecDepth 16384 in
def ZzB : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zkl : ZK := (ZzB.map (ZR true Zrs),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyA : ZJ true Zgn ZcJ Zkl := ZH (ZB ZsX (by decide +kernel)) (by decide +kernel)
def ZyB : List Nat := [2,4,8,16,32,128]
def ZyC : List Nat := [1,64]
def Zxc := Zi Zkl.cuts
def Zxd := Zi (Zkl.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxe : ZL true Zgn ZcJ Zxa Zkl 1 1 3 6 2 4 1365 4095 ZyB ZyC Zxc Zxd := ZE Zkk ZyA (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzC : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjn : List (List Nat) := [[w0,w6,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxf : Zt true ZcJ 3 Zjn := Zo (nl := 0) (nx := []) (Zb ZzC 2 [480]) Zxe (Zs true ZcJ 2) rfl rfl (by decide +kernel)
def ZAy := Zi Zjn
set_option maxRecDepth 16384 in
lemma ZAz : 1 = Zjn.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzD : ZY true Zgn ZcJ 4 := Zv Zkk Zxf (by decide +kernel)

def ZbP : Nat := 17292397580289503226
def ZcX : List Nat := [0,1,2,3]
def Zsi : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
lemma ZdR : ZA ZbP ZcX Zsi = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZsY : Zd true ZcX ZbP (13107,4,[0,2,3],false) := Zl (w := 0) ZdR Zkk ZzD (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkm : List ZI := [(13107,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrt : ∀ p ∈ Zkm, Zd true ZcX ZbP p := by
  intro p hp
  simp only [Zkm, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZsY
set_option maxRecDepth 16384 in
def ZyD : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zia : ZK := (ZyD.map (ZR true Zkm),[],[[]],[1,3,4,5,6,7,8,9,10,11,13,14,15],[0,2,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxg : ZJ true ZcX ZbP Zia := ZH (ZB Zrt (by decide +kernel)) (by decide +kernel)
def Zxh : List Nat := [2,8,16,32,64,128,256,512,1024,2048,8192,16384,32768]
def Zxi : List Nat := [1,4,4096]
def ZsZ := Zi Zia.cuts
def Zta := Zi (Zia.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztb : ZL true ZcX ZbP Zsi Zia 1 1 7 13 3 8 78536544841 549755813887 Zxh Zxi ZsZ Zta := ZE ZdR Zxg (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyE : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgo : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztc : Zt true ZbP 4 Zgo := Zo (nl := 0) (nx := []) (Zb ZyE 2 [2016]) Ztb (Zs true ZbP 3) rfl rfl (by decide +kernel)
def ZzE := Zi Zgo
set_option maxRecDepth 16384 in
lemma ZzF : 1 = Zgo.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsj : ZY true ZcX ZbP 5 := Zv ZdR Ztc (by decide +kernel)

def ZbQ : Nat := 13599952493558414524
def ZcY : List Nat := [0,1,2]
def Zsk : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZcZ : ZA ZbQ ZcY Zsk = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztd : Zd true ZcY ZbQ (85,3,[1,2],false) := Zl (w := 0) ZcZ ZaT Zbh (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkn : List ZI := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zru : ∀ p ∈ Zkn, Zd true ZcY ZbQ p := by
  intro p hp
  simp only [Zkn, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Ztd
set_option maxRecDepth 16384 in
def ZyF : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zib : ZK := (ZyF.map (ZR true Zkn),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxj : ZJ true ZcY ZbQ Zib := ZH (ZB Zru (by decide +kernel)) (by decide +kernel)
def Zxk : List Nat := [4,8,16,32,128]
def Zxl : List Nat := [1,2,64]
def Zte := Zi Zib.cuts
def Ztf := Zi (Zib.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztg : ZL true ZcY ZbQ Zsk Zib 1 1 7 5 3 8 4681 32767 Zxk Zxl Zte Ztf := ZE ZcZ Zxj (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyG : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgp : List (List Nat) := [[w0,w6,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zth : Zt true ZbQ 3 Zgp := Zo (nl := 0) (nx := []) (Zb ZyG 2 [480]) Ztg (Zs true ZbQ 2) rfl rfl (by decide +kernel)
def ZzG := Zi Zgp
set_option maxRecDepth 16384 in
lemma ZzH : 1 = Zgp.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zko : ZY true ZcY ZbQ 4 := Zv ZcZ Zth (by decide +kernel)

def Zbb : Nat := 10083713430938749936
def ZbR : List Nat := [0,1,2,3]
def Zsl : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zcp : ZA Zbb ZbR Zsl = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zti : Zd true ZbR Zbb (43690,4,[1,2,3],false) := Zl (w := 1) Zcp ZcZ Zko (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztj : Zd true ZbR Zbb (4369,3,[2,3],false) := Zl (w := 0) Zcp ZaT Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztk : Zd true ZbR Zbb (65280,3,[2,1,0],true) := Zl (w := 8) Zcp Zat ZaD (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkp : List ZI := [(43690,4,[1,2,3],false),(4369,3,[2,3],false),(65280,3,[2,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrv : ∀ p ∈ Zkp, Zd true ZbR Zbb p := by
  intro p hp
  simp only [Zkp, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Zti
  · exact Ztj
  · exact Ztk
set_option maxRecDepth 16384 in
def ZyH : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(3,0,2)]),(2,[])]
set_option maxRecDepth 16384 in
def Zic : ZK := (ZyH.map (ZR true Zkp),[],[[]],[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxm : ZJ true ZbR Zbb Zic := ZH (ZB Zrv (by decide +kernel)) (by decide +kernel)
def Zxn : List Nat := [16,32,64,128,256,512,2048,32768]
def Zxo : List Nat := [1,2,4,8,1024,4096,8192,16384]
def Ztl := Zi Zic.cuts
def Ztm := Zi (Zic.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjF : ZL true ZbR Zbb Zsl Zic 4 4 255 8 8 256 72340172838076673 18446744073709551615 Zxn Zxo Ztl Ztm := ZE Zcp Zxm (by decide +kernel)
set_option maxRecDepth 16384 in
def Zsm : List (List Nat) := [[1,2,3,0,5,6,4]]
set_option maxRecDepth 16384 in
def Zgq : List (List Nat) := [[0xf000f000f000f00,w0,w6,w7,w2],[w130,w0,w7,w2],[w0,w6,0xf000f000f000f000,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztn : Zt true Zbb 4 Zgq := Zo (nl := 0) (nx := []) (Zb Zsm 4 [73217]) ZjF (Zs true Zbb 3) rfl rfl (by decide +kernel)
def Zto := Zi Zgq
set_option maxRecDepth 16384 in
lemma Ztp : 3 = Zgq.length := rfl
set_option maxRecDepth 16384 in
def Zgr : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztq : Zt true Zbb 5 Zgr := Zo (nl := 3) (nx := Zto) (Zb Zsm 10 [0x622546e03ce0]) ZjF Ztn Ztp rfl (by decide +kernel)
def ZzI := Zi Zgr
set_option maxRecDepth 16384 in
lemma ZzJ : 1 = Zgr.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsn : ZY true ZbR Zbb 6 := Zv Zcp Ztq (by decide +kernel)

def ZbS : Nat := 12298392341016521388
def Zda : List Nat := [0,1,2,3]
def Zso : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZdS : ZA ZbS Zda Zso = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztr : Zd true Zda ZbS (255,3,[0,1,2],false) := Zl (w := 0) ZdS Zbj ZbI (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkq : List ZI := [(255,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrw : ∀ p ∈ Zkq, Zd true Zda ZbS p := by
  intro p hp
  simp only [Zkq, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Ztr
set_option maxRecDepth 16384 in
def ZyI : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zid : ZK := (ZyI.map (ZR true Zkq),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxp : ZJ true Zda ZbS Zid := ZH (ZB Zrw (by decide +kernel)) (by decide +kernel)
def Zxq : List Nat := [4,8,32,128,512,2048,8192,32768]
def Zxr : List Nat := [1,2,16,64,256,1024,4096,16384]
def Zts := Zi Zid.cuts
def Ztt := Zi (Zid.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztu : ZL true Zda ZbS Zso Zid 1 1 255 8 8 256 72340172838076673 18446744073709551615 Zxq Zxr Zts Ztt := ZE ZdS Zxp (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyJ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgs : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztv : Zt true ZbS 3 Zgs := Zo (nl := 0) (nx := []) (Zb ZyJ 1 [0]) Ztu (Zs true ZbS 2) rfl rfl (by decide +kernel)
def ZzK := Zi Zgs
set_option maxRecDepth 16384 in
lemma ZzL : 1 = Zgs.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsp : ZY true Zda ZbS 4 := Zv ZdS Ztv (by decide +kernel)

def Zaf : Nat := 12154001123948867488
def Zan : List Nat := [0,1,2,3,4]
def Zsq : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
lemma Zau : ZA Zaf Zan Zsq = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztw : Zd true Zan Zaf (858993459,6,[0,2,3,4],false) := Zl (w := 0) Zau Zgl Zzx (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztx : Zd true Zan Zaf (1431655765,5,[3,1,4,2],false) := Zl (w := 0) Zau Zki ZzA (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zty : Zd true Zan Zaf (2863311530,5,[2,1,3,4],false) := Zl (w := 1) Zau ZdR Zsj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztz : Zd true Zan Zaf (252645135,6,[0,1,3,4],false) := Zl (w := 0) Zau Zcp Zsn (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtA : Zd true Zan Zaf (3435973836,4,[0,3,2,4],false) := Zl (w := 2) Zau ZdS Zsp (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtB : Zd true Zan Zaf (858980352,3,[3,2,0],true) := Zl (w := 16) Zau Zat ZaD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtC : Zd true Zan Zaf (252641280,3,[3,1,0],true) := Zl (w := 16) Zau Zat ZaD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtD : Zd true Zan Zaf (13107,3,[0,3,2],false) := Zl (w := 0) Zau Zbj ZbI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtE : Zd true Zan Zaf (52428,3,[0,3,2],false) := Zl (w := 2) Zau Zbj ZbI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtF : Zd true Zan Zaf (3342387,3,[0,4,2],false) := Zl (w := 0) Zau Zbj ZbI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zrx : Zd true Zan Zaf (855651072,3,[4,2,0],true) := Zl (w := 8) Zau Zat ZaD (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkr : List ZI := [(858993459,6,[0,2,3,4],false),(1431655765,5,[3,1,4,2],false),(2863311530,5,[2,1,3,4],false),(252645135,6,[0,1,3,4],false),(3435973836,4,[0,3,2,4],false),(858980352,3,[3,2,0],true),(252641280,3,[3,1,0],true),(13107,3,[0,3,2],false),(52428,3,[0,3,2],false),(3342387,3,[0,4,2],false),(855651072,3,[4,2,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zry : ∀ p ∈ Zkr, Zd true Zan Zaf p := by
  intro p hp
  simp only [Zkr, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Ztw
  · exact Ztx
  · exact Zty
  · exact Ztz
  · exact ZtA
  · exact ZtB
  · exact ZtC
  · exact ZtD
  · exact ZtE
  · exact ZtF
  · exact Zrx
set_option maxRecDepth 16384 in
def ZyK : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(3,1,2)]),(2,[(3,1,3)]),(3,[(3,1,3)]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(3,[(0,2,3)]),(9,[]),(3,[(3,2,3)]),(10,[])]
set_option maxRecDepth 16384 in
def Zie : ZK := (ZyK.map (ZR true Zkr),[],[[]],[5,7,8,9,10,11,13,15,16,17,19,21,23,27,29,31],[0,1,2,3,4,6,12,14,18,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxs : ZJ true Zan Zaf Zie := ZH (ZB Zry (by decide +kernel)) (by decide +kernel)
def Zxt : List Nat := [32,128,256,512,1024,2048,8192,32768,65536,131072,524288,2097152,8388608,134217728,536870912,2147483648]
def Zxu : List Nat := [1,2,4,8,16,64,4096,16384,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def ZtG := Zi Zie.cuts
def ZtH := Zi (Zie.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zgt : ZL true Zan Zaf Zsq Zie 16 16 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) Zxt Zxu ZtG ZtH := ZE Zau Zxs (by decide +kernel)
set_option maxRecDepth 16384 in
def Zks : List (List Nat) := [[9,8,10,6,3,0,2,1,13,14,12,15,4,5,11,17],[7,16,18,19,20]]
set_option maxRecDepth 16384 in
def Zgu : List (List Nat) := [[0x3333330033333300,w0,w7,w2,w5],[w0,0xccccffccccccffcc,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtI : Zt true Zaf 5 Zgu := Zo (nl := 0) (nx := []) (Zb Zks 2 [3552]) Zgt (Zs true Zaf 4) rfl rfl (by decide +kernel)
def ZtJ := Zi Zgu
set_option maxRecDepth 16384 in
lemma ZtK : 2 = Zgu.length := rfl
set_option maxRecDepth 16384 in
def Zgv : List (List Nat) := [[0xff000000ff00,w0,w6,w7,w2,w5],[0xff000000ff0000,w0,w6,w7,w2,w5],[w120,w0,w7,w2,w5],[w0,w6,w7,0xff000000ff000000,w2,w5],[w0,w6,w7,w2,w5,0xffffff00ffffff00]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtL : Zt true Zaf 6 Zgv := Zo (nl := 2) (nx := ZtJ) (Zb Zks 106 [0x2e050e14b0e17660,0x662083e01e10e088,0x23b3b0e0b0e92e27,0x2b2b1b00e0b1e90e,0xe355115b15b3e31b,0x32b111b2b1b2b1b1,0x5e23b3b76721129e,0x60070e2820e84ea,0xe085e06b1e153e10,544]) Zgt ZtI ZtK rfl (by decide +kernel)
def ZtM := Zi Zgv
set_option maxRecDepth 16384 in
lemma ZtN : 5 = Zgv.length := rfl
set_option maxRecDepth 16384 in
def Zgw : List (List Nat) := [[w0,w6,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtO : Zt true Zaf 7 Zgw := Zo (nl := 5) (nx := ZtM) (Zb Zks 23 [0xe4676767671e41e5,0xb6b9b8b9e47b6e53,4]) Zgt ZtL ZtN rfl (by decide +kernel)
def ZzM := Zi Zgw
set_option maxRecDepth 16384 in
lemma ZzN : 1 = Zgw.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsr : ZY true Zan Zaf 8 := Zv Zau ZtO (by decide +kernel)

def Zam : Nat := 1853259525159131576
def ZaP : List Nat := [0,1,2,3]
def Zss : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
lemma ZaQ : ZA Zam ZaP Zss = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtP : Zd true ZaP Zam (13107,3,[2,3,0],false) := Zl (w := 0) ZaQ Zat ZaD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtQ : Zd true ZaP Zam (43690,3,[1,2,3],false) := Zl (w := 1) ZaQ Zat ZaD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtR : Zd true ZaP Zam (3855,4,[0,1,3],false) := Zl (w := 0) ZaQ Zja Zwc (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtS : Zd true ZaP Zam (65280,4,[2,0,1],true) := Zl (w := 8) ZaQ ZcZ Zko (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtT : Zd true ZaP Zam (61680,3,[3,1,0],true) := Zl (w := 4) ZaQ Zbj ZbI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtU : Zd true ZaP Zam (255,3,[0,2,1],false) := Zl (w := 0) ZaQ Zbj ZbI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtV : Zd true ZaP Zam (3840,3,[0,1],true) := Zl (w := 8) ZaQ ZaT Zbh (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkt : List ZI := [(13107,3,[2,3,0],false),(43690,3,[1,2,3],false),(3855,4,[0,1,3],false),(65280,4,[2,0,1],true),(61680,3,[3,1,0],true),(255,3,[0,2,1],false),(3840,3,[0,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrz : ∀ p ∈ Zkt, Zd true ZaP Zam p := by
  intro p hp
  simp only [Zkt, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZtP
  · exact ZtQ
  · exact ZtR
  · exact ZtS
  · exact ZtT
  · exact ZtU
  · exact ZtV
set_option maxRecDepth 16384 in
def ZyL : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(3,0,2)]),(3,[(3,0,2)]),(6,[])]
set_option maxRecDepth 16384 in
def Zif : ZK := (ZyL.map (ZR true Zkt),[],[[]],[3,4,5,7,8,11,12],[0,1,2,6,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxv : ZJ true ZaP Zam Zif := ZH (ZB Zrz (by decide +kernel)) (by decide +kernel)
def Zxw : List Nat := [8,16,32,128,256,2048,4096]
def Zxx : List Nat := [1,2,4,64,512,1024,8192,16384,32768]
def ZtW := Zi Zif.cuts
def ZtX := Zi (Zif.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zdb : ZL true ZaP Zam Zss Zif 9 9 511 7 9 512 18049651735527937 9223372036854775807 Zxw Zxx ZtW ZtX := ZE ZaQ Zxv (by decide +kernel)
set_option maxRecDepth 16384 in
def Zig : List (List Nat) := [[1,3,0,4,2,5,9,10,8,11,12,13,14,15,19,18],[16,17,20,6,7,22,26,25,27,28,21,23,29,24]]
set_option maxRecDepth 16384 in
def Zgx : List (List Nat) := [[w84,w102,w7,w2],[w85,w103,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtY : Zt true Zam 3 Zgx := Zo (nl := 0) (nx := []) (Zb Zig 0 []) Zdb (Zs true Zam 2) rfl rfl (by decide +kernel)
def ZtZ := Zi Zgx
set_option maxRecDepth 16384 in
lemma Zua : 2 = Zgx.length := rfl
set_option maxRecDepth 16384 in
def Zgy : List (List Nat) := [[w129,w0,w103,w7,w2],[w132,w0,w6,w7,w2],[w104,w13,w6,w7,w2],[w104,w0,w7,w35,w2],[w131,w84,w6,w7,w2],[w84,w13,w6,w7,w2],[w0,w103,w7,w35,w2],[0x22aa22aa22aa22aa,w0,w6,w7,w2],[w152,w0,w6,w7,w2],[0x88aa88aa88aa88aa,w0,w6,w7,w2],[0xa2a2a2a2a2a2a2a2,w0,w6,w7,w2],[w85,w0,w6,w7,w2],[w0,0xbb00bb00bb00bb00,w6,w7],[w0,w6,0xcececececececece,w7,w2],[w0,w6,0xddccddccddccddcc,w7,w2],[w0,w6,w102,w7,w2],[w0,w6,w7,0xf300f300f300f300],[w0,w6,w7,0xf500f500f500f500],[w0,w6,0xf3f0f3f0f3f0f3f0,w2],[w0,w6,w154,w2],[w0,w6,0xf5f0f5f0f5f0f5f0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zub : Zt true Zam 4 Zgy := Zo (nl := 2) (nx := ZtZ) (Zb Zig 26 [0x552216070e476141,0x3300339b0e58b3]) Zdb ZtY Zua rfl (by decide +kernel)
def Zuc := Zi Zgy
set_option maxRecDepth 16384 in
lemma Zud : 21 = Zgy.length := rfl
set_option maxRecDepth 16384 in
def Zgz : List (List Nat) := [[w153,w0,w6,w7,w2],[w129,w0,w6,w7,w2],[w132,w0,w6,w7,w2],[w130,w0,w6,w7,w2],[w104,w0,w6,w7,w2],[w131,w0,w6,w7,w2],[w84,w0,w6,w7,w2],[w13,w0,w6,w7,w2],[w0,0xcc00cc00cc00cc00,w6,w7,w2],[w0,w6,w103,w7,w2],[w0,w6,w7,w119,w2],[w0,w6,w7,w35,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zue : Zt true Zam 5 Zgz := Zo (nl := 21) (nx := Zuc) (Zb Zig 225 [0xb530e11e323ab244,0xe23b00243434433b,0x31e26cb520e10e30,0x251154334002243,0x55db355114b00520,0x20e015115510e544,0x500e1004400eb30e,0xc0e02a0920e0fb,0xe00b5544001c3002,0x51124330e2721551,0x4252c2110b1b0e20,0x515100e191b00433,0x20e1554331e25b02,0x15033462b071e020,0x15336b0021e04401,0x33440337b34a2b01,0x31153420e4]) Zdb Zub Zud rfl (by decide +kernel)
def Zuf := Zi Zgz
set_option maxRecDepth 16384 in
lemma Zug : 12 = Zgz.length := rfl
set_option maxRecDepth 16384 in
def ZgA : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuh : Zt true Zam 6 ZgA := Zo (nl := 12) (nx := Zuf) (Zb Zig 22 [0x115b463b40b94b2b,0x1e8a116b477b41b]) Zdb Zue Zug rfl (by decide +kernel)
def ZzO := Zi ZgA
set_option maxRecDepth 16384 in
lemma ZzP : 1 = ZgA.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zku : ZY true ZaP Zam 7 := Zv ZaQ Zuh (by decide +kernel)

def ZbT : Nat := 1853435447019616696
def Zdc : List Nat := [0,1,2,3,4]
def Zst : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,13,29)]
set_option maxHeartbeats 0 in
lemma Zih : ZA ZbT Zdc Zst = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zui : Zd true Zdc ZbT (4294901760,7,[0,1,2,3],false) := Zl (w := 16) Zih ZaQ Zku (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkv : List ZI := [(4294901760,7,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrA : ∀ p ∈ Zkv, Zd true Zdc ZbT p := by
  intro p hp
  simp only [Zkv, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zui
set_option maxRecDepth 16384 in
def ZyM : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zii : ZK := (ZyM.map (ZR true Zkv),[],[[]],[3,4,5,7,8,11,12,13,15,19,20,21,23,24,27,28],[0,1,2,6,9,10,14,16,17,18,22,25,26,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxy : ZJ true Zdc ZbT Zii := ZH (ZB ZrA (by decide +kernel)) (by decide +kernel)
def Zxz : List Nat := [8,16,32,128,256,2048,4096,8192,32768,524288,1048576,2097152,8388608,16777216,134217728,268435456]
def ZxA : List Nat := [1,2,4,64,512,1024,16384,65536,131072,262144,4194304,33554432,67108864,536870912,1073741824,2147483648]
def Zuj := Zi Zii.cuts
def Zuk := Zi (Zii.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zul : ZL true Zdc ZbT Zst Zii 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) Zxz ZxA Zuj Zuk := ZE Zih Zxy (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyN : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgB : List (List Nat) := [[w0,w6,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zum : Zt true ZbT 7 ZgB := Zo (nl := 0) (nx := []) (Zb ZyN 2 [118752]) Zul (Zs true ZbT 6) rfl rfl (by decide +kernel)
def ZzQ := Zi ZgB
set_option maxRecDepth 16384 in
lemma ZzR : 1 = ZgB.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyO : ZY true Zdc ZbT 8 := Zv Zih Zum (by decide +kernel)

def ZbU : Nat := 4485090715960753726
def Zdd : List Nat := [0,1,2]
def Zsu : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zde : ZA ZbU Zdd Zsu = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zun : Zd true Zdd ZbU (85,3,[1,2],false) := Zl (w := 0) Zde ZaT Zbh (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkw : List ZI := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrB : ∀ p ∈ Zkw, Zd true Zdd ZbU p := by
  intro p hp
  simp only [Zkw, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zun
set_option maxRecDepth 16384 in
def ZyP : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zij : ZK := (ZyP.map (ZR true Zkw),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxB : ZJ true Zdd ZbU Zij := ZH (ZB ZrB (by decide +kernel)) (by decide +kernel)
def ZxC : List Nat := [2,4,8,16,32]
def ZxD : List Nat := [1,64,128]
def Zuo := Zi Zij.cuts
def Zup := Zi (Zij.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuq : ZL true Zdd ZbU Zsu Zij 1 1 7 5 3 8 4681 32767 ZxC ZxD Zuo Zup := ZE Zde ZxB (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyQ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgC : List (List Nat) := [[w0,w6,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zur : Zt true ZbU 3 ZgC := Zo (nl := 0) (nx := []) (Zb ZyQ 2 [480]) Zuq (Zs true ZbU 2) rfl rfl (by decide +kernel)
def ZzS := Zi ZgC
set_option maxRecDepth 16384 in
lemma ZzT : 1 = ZgC.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkx : ZY true Zdd ZbU 4 := Zv Zde Zur (by decide +kernel)

def ZbV : Nat := 283168147373949934
def Zdf : List Nat := [0,1,2,3]
def Zsv : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zik : ZA ZbV Zdf Zsv = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zus : Zd true Zdf ZbV (3855,4,[0,1,3],false) := Zl (w := 0) Zik Zde Zkx (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zky : List ZI := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrC : ∀ p ∈ Zky, Zd true Zdf ZbV p := by
  intro p hp
  simp only [Zky, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zus
set_option maxRecDepth 16384 in
def ZyR : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zil : ZK := (ZyR.map (ZR true Zky),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxE : ZJ true Zdf ZbV Zil := ZH (ZB ZrC (by decide +kernel)) (by decide +kernel)
def ZxF : List Nat := [2,4,8,32,64,128,256,512]
def ZxG : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def Zut := Zi Zil.cuts
def Zuu := Zi (Zil.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuv : ZL true Zdf ZbV Zsv Zil 1 1 255 8 8 256 72340172838076673 18446744073709551615 ZxF ZxG Zut Zuu := ZE Zik ZxE (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyS : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgD : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuw : Zt true ZbV 4 ZgD := Zo (nl := 0) (nx := []) (Zb ZyS 2 [1504]) Zuv (Zs true ZbV 3) rfl rfl (by decide +kernel)
def ZzU := Zi ZgD
set_option maxRecDepth 16384 in
lemma ZzV : 1 = ZgD.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyT : ZY true Zdf ZbV 5 := Zv Zik Zuw (by decide +kernel)

def ZbW : Nat := 274160810678158286
def Zdg : List Nat := [0,1,2,3]
def Zsw : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zim : ZA ZbW Zdg Zsw = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zux : Zd true Zdg ZbW (3855,4,[0,1,3],false) := Zl (w := 0) Zim Zde Zkx (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkz : List ZI := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrD : ∀ p ∈ Zkz, Zd true Zdg ZbW p := by
  intro p hp
  simp only [Zkz, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zux
set_option maxRecDepth 16384 in
def ZyU : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zin : ZK := (ZyU.map (ZR true Zkz),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxH : ZJ true Zdg ZbW Zin := ZH (ZB ZrD (by decide +kernel)) (by decide +kernel)
def ZxI : List Nat := [2,4,8,64,128,256,512]
def ZxJ : List Nat := [1,16,32,1024,2048,4096,8192,16384,32768]
def Zuy := Zi Zin.cuts
def Zuz := Zi (Zin.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuA : ZL true Zdg ZbW Zsw Zin 1 1 511 7 9 512 18049651735527937 9223372036854775807 ZxI ZxJ Zuy Zuz := ZE Zim ZxH (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyV : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgE : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuB : Zt true ZbW 4 ZgE := Zo (nl := 0) (nx := []) (Zb ZyV 2 [1504]) ZuA (Zs true ZbW 3) rfl rfl (by decide +kernel)
def ZzW := Zi ZgE
set_option maxRecDepth 16384 in
lemma ZzX : 1 = ZgE.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyW : ZY true Zdg ZbW 5 := Zv Zim ZuB (by decide +kernel)

def Zcq : Nat := 17220338886723170042
def ZdT : List Nat := [0,1,2,3]
def Zsx : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZkA : ZA Zcq ZdT Zsx = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zsy : List ZI := []
lemma ZrE : ∀ p ∈ Zsy, Zd true ZdT Zcq p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZyX : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zio : ZK := (ZyX.map (ZR true Zsy),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxK : ZJ true ZdT Zcq Zio := ZH (ZB ZrE (by decide +kernel)) (by decide +kernel)
def ZxL : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def ZxM : List Nat := [1,4,256,4096]
def ZuC := Zi Zio.cuts
def ZuD := Zi (Zio.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuE : ZL true ZdT Zcq Zsx Zio 0 0 15 12 4 16 18764998447377 281474976710655 ZxL ZxM ZuC ZuD := ZE ZkA ZxK (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyY : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgF : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuF : Zt true Zcq 3 ZgF := Zo (nl := 0) (nx := []) (Zb ZyY 0 []) ZuE (Zs true Zcq 2) rfl rfl (by decide +kernel)
def ZzY := Zi ZgF
set_option maxRecDepth 16384 in
lemma ZzZ : 1 = ZgF.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyZ : ZY true ZdT Zcq 4 := Zv ZkA ZuF (by decide +kernel)

def ZbX : Nat := 215613122155512574
def Zdh : List Nat := [0,1,2,3]
def Zsz : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZdU : ZA ZbX Zdh Zsz = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuG : Zd true Zdh ZbX (3855,3,[0,1,3],false) := Zl (w := 0) ZdU Zat ZaD (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkB : List ZI := [(3855,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrF : ∀ p ∈ ZkB, Zd true Zdh ZbX p := by
  intro p hp
  simp only [ZkB, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuG
set_option maxRecDepth 16384 in
def Zza : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zip : ZK := (Zza.map (ZR true ZkB),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxN : ZJ true Zdh ZbX Zip := ZH (ZB ZrF (by decide +kernel)) (by decide +kernel)
def ZxO : List Nat := [2,4,8,16,32,64,128,512]
def ZxP : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def ZuH := Zi Zip.cuts
def ZuI := Zi (Zip.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuJ : ZL true Zdh ZbX Zsz Zip 1 1 255 8 8 256 72340172838076673 18446744073709551615 ZxO ZxP ZuH ZuI := ZE ZdU ZxN (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzb : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgG : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuK : Zt true ZbX 3 ZgG := Zo (nl := 0) (nx := []) (Zb Zzb 1 [0]) ZuJ (Zs true ZbX 2) rfl rfl (by decide +kernel)
def ZAa := Zi ZgG
set_option maxRecDepth 16384 in
lemma ZAb : 1 = ZgG.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsA : ZY true Zdh ZbX 4 := Zv ZdU ZuK (by decide +kernel)

def Zcr : Nat := 211109453807616750
def ZdV : List Nat := [0,1,2,3]
def ZsB : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZkC : ZA Zcr ZdV ZsB = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZsC : List ZI := []
lemma ZrG : ∀ p ∈ ZsC, Zd true ZdV Zcr p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zzc : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Ziq : ZK := (Zzc.map (ZR true ZsC),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxQ : ZJ true ZdV Zcr Ziq := ZH (ZB ZrG (by decide +kernel)) (by decide +kernel)
def ZxR : List Nat := [2,4,8,32,64,128,512]
def ZxS : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def ZuL := Zi Ziq.cuts
def ZuM := Zi (Ziq.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuN : ZL true ZdV Zcr ZsB Ziq 0 0 511 7 9 512 18049651735527937 9223372036854775807 ZxR ZxS ZuL ZuM := ZE ZkC ZxQ (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzd : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgH : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuO : Zt true Zcr 3 ZgH := Zo (nl := 0) (nx := []) (Zb Zzd 0 []) ZuN (Zs true Zcr 2) rfl rfl (by decide +kernel)
def ZAc := Zi ZgH
set_option maxRecDepth 16384 in
lemma ZAd : 1 = ZgH.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zze : ZY true ZdV Zcr 4 := Zv ZkC ZuO (by decide +kernel)

def ZT : Nat := 7318040158535608
def Zad : List Nat := [0,1,2,3,4]
def ZsD : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
lemma Zag : ZA ZT Zad ZsD = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuP : Zd true Zad ZT (4294901760,5,[3,2,0,1],true) := Zl (w := 16) Zag ZdR Zsj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuQ : Zd true Zad ZT (858993459,5,[2,3,0,4],false) := Zl (w := 0) Zag Zik ZyT (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuR : Zd true Zad ZT (1431655765,5,[2,3,1,4],false) := Zl (w := 0) Zag Zim ZyW (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuS : Zd true Zad ZT (16711680,4,[2,0,1],true) := Zl (w := 16) Zag ZcZ Zko (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuT : Zd true Zad ZT (286331153,4,[2,3,4],false) := Zl (w := 0) Zag Zde Zkx (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuU : Zd true Zad ZT (84215045,4,[3,1,4],false) := Zl (w := 0) Zag ZcE ZiZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuV : Zd true Zad ZT (50529027,4,[3,0,4],false) := Zl (w := 0) Zag ZcE ZiZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuW : Zd true Zad ZT (252645135,7,[0,1,3,4],false) := Zl (w := 0) Zag Zbi Zkd (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuX : Zd true Zad ZT (16711935,7,[0,1,2,4],false) := Zl (w := 0) Zag ZaQ Zku (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuY : Zd true Zad ZT (65535,4,[3,0,2,1],false) := Zl (w := 0) Zag ZkA ZyZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrH : Zd true Zad ZT (2863311530,4,[1,2,3,4],false) := Zl (w := 1) Zag ZdU ZsA (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrI : Zd true Zad ZT (3435973836,4,[0,3,2,4],false) := Zl (w := 2) Zag ZkC Zze (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrJ : Zd true Zad ZT (4042322160,4,[4,1,0,3],true) := Zl (w := 4) Zag ZdS Zsp (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrK : Zd true Zad ZT (168430090,3,[1,3,4],false) := Zl (w := 1) Zag Zat ZaD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrL : Zd true Zad ZT (11141290,3,[1,2,4],false) := Zl (w := 1) Zag Zat ZaD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrM : Zd true Zad ZT (202116108,3,[0,3,4],false) := Zl (w := 2) Zag Zat ZaD (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkD : List ZI := [(4294901760,5,[3,2,0,1],true),(858993459,5,[2,3,0,4],false),(1431655765,5,[2,3,1,4],false),(16711680,4,[2,0,1],true),(286331153,4,[2,3,4],false),(84215045,4,[3,1,4],false),(50529027,4,[3,0,4],false),(252645135,7,[0,1,3,4],false),(16711935,7,[0,1,2,4],false),(65535,4,[3,0,2,1],false),(2863311530,4,[1,2,3,4],false),(3435973836,4,[0,3,2,4],false),(4042322160,4,[4,1,0,3],true),(168430090,3,[1,3,4],false),(11141290,3,[1,2,4],false),(202116108,3,[0,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrN : ∀ p ∈ ZkD, Zd true Zad ZT p := by
  intro p hp
  simp only [ZkD, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZuP
  · exact ZuQ
  · exact ZuR
  · exact ZuS
  · exact ZuT
  · exact ZuU
  · exact ZuV
  · exact ZuW
  · exact ZuX
  · exact ZuY
  · exact ZrH
  · exact ZrI
  · exact ZrJ
  · exact ZrK
  · exact ZrL
  · exact ZrM
set_option maxRecDepth 16384 in
def Zzf : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[(3,0,3)]),(7,[(3,1,3)]),(7,[]),(8,[(0,0,1)]),(9,[]),(8,[(0,0,1),(2,3,4),(1,2,5)]),(8,[(0,0,1),(2,3,4)]),(8,[(0,0,1),(3,0,3)]),(8,[(1,0,1)]),(7,[(1,0,1)]),(7,[(1,0,1),(2,3,4)]),(8,[(1,0,1),(2,3,4),(1,2,5)]),(4,[(1,0,2)]),(8,[(1,0,1),(2,3,4)]),(8,[(2,0,1)]),(8,[(2,0,1),(2,3,4)]),(8,[(3,0,1),(1,2,4)]),(8,[(3,0,1)]),(8,[(3,0,1),(2,3,4)]),(8,[(3,0,3),(3,0,1)]),(10,[]),(6,[(3,1,2)]),(8,[]),(8,[(0,0,3)]),(7,[(1,0,3)]),(7,[(1,0,3),(3,1,4)]),(7,[(3,0,3),(1,1,4)]),(11,[]),(8,[(3,0,3),(1,1,4)]),(8,[(3,0,3),(1,2,4)]),(3,[(3,0,1)]),(12,[]),(13,[]),(14,[]),(8,[(3,0,3)]),(8,[(0,1,3)]),(7,[(1,1,3)]),(7,[(1,1,3),(3,0,4)]),(8,[(3,1,3),(1,2,4)]),(3,[(3,0,2)]),(15,[]),(8,[(3,1,3)])]
set_option maxRecDepth 16384 in
def Zir : ZK := (Zzf.map (ZR true ZkD),[],[[]],[3,4,5,7,8,9,10,11,12,13,14,15,16,19,20],[0,1,2,6,17,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxT : ZJ true Zad ZT Zir := ZH (ZB ZrN (by decide +kernel)) (by decide +kernel)
def ZxU : List Nat := [8,16,32,128,256,512,1024,2048,4096,8192,16384,32768,65536,524288,1048576]
def ZxV : List Nat := [1,2,4,64,131072,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZuZ := Zi Zir.cuts
def Zva := Zi (Zir.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zcf : ZL true Zad ZT ZsD Zir 49 49 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) ZxU ZxV ZuZ Zva := ZE Zag ZxT (by decide +kernel)
set_option maxRecDepth 16384 in
def ZdW : List (List Nat) := [[4,3,6,5,1,45,11,36,15,2,39,41,7,48,24,21],[8,29,10,27,30,42,23,37,34,9,16,19,25,31,20,13],[40,22,43,28,47,49,26,14,35,18,12,0,32,17,50,51],[33,38,46,54,52,55,53,44,56,59,60,57,58,65,63,62],[66,67,61,64,68]]
set_option maxRecDepth 16384 in
def ZgI : List (List Nat) := [[w6,w155,w105,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvb : Zt true ZT 4 ZgI := Zo (nl := 0) (nx := []) (Zb ZdW 0 []) Zcf (Zs true ZT 3) rfl rfl (by decide +kernel)
def Zvc := Zi ZgI
set_option maxRecDepth 16384 in
lemma Zvd : 1 = ZgI.length := rfl
set_option maxRecDepth 16384 in
def ZgJ : List (List Nat) := [[w86,w84,w6,w105,w2,w5],[w0,w133,w6,w134,w2,w5],[w0,w6,w135,w105,w2,w5],[w86,w6,w155,w7,w2,w5],[w136,w6,w156,w2,w5],[w0,w6,0xf1f1f0f0f1f1f0f0,w2,w5],[w0,w6,w156,w2,w5],[w0,w6,0xf7f7f0f0f7f7f0f0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zve : Zt true ZT 5 ZgJ := Zo (nl := 1) (nx := Zvc) (Zb ZdW 15 [0x3eec3ecbaaac8bac,0x3efc2ecb0ea]) Zcf Zvb Zvd rfl (by decide +kernel)
def Zvf := Zi ZgJ
set_option maxRecDepth 16384 in
lemma Zvg : 8 = ZgJ.length := rfl
set_option maxRecDepth 16384 in
def ZgK : List (List Nat) := [[0x1111000011110000,w0,w6,w7,w2,w5],[w104,w86,w6,w7,w2,w5],[w86,w84,w6,w7,w2,w5],[w120,w0,w133,w6,w7,w2,w5],[w120,w0,w6,w134,w2,w5],[0x3333222233332222,w0,w6,w7,w2,w5],[w86,w0,w6,w135,w7,w2,w5],[w86,w0,w6,w105,w2,w5],[w136,w0,w6,w7,w2,w5],[w136,w6,w7,w2,w5],[0x7777000077770000,w0,w6,w7,w2,w5],[w37,w6,w7,w2,w5],[w0,0xbbbb0000bbbb0000,w6,w7,w2,w5],[w0,w133,w6,w7,w2,w5],[w0,w6,0xdddd0000dddd0000,w7,w2,w5],[w0,w6,w135,w7,w2,w5],[w0,w6,0xf0f0fcfcf0f0fcfc,w2,w5],[w0,w6,w134,w2,w5],[w0,w6,w154,w2,w5],[w0,w6,w105,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvh : Zt true ZT 6 ZgK := Zo (nl := 8) (nx := Zvf) (Zb ZdW 335 [0x3c1e2d8d2d660606,0x118b8b3e3c1e01e,0x8b8b0d0d0bcbc2e,0x8c8c99bcbc8b8b0e,0xcccc3ac0e09d1ebc,0x61ecc0d0dcccc1e0,0x21e9c0c63d6a3d06,0x5560edb1e5221e5,0x1005e11e1d0d0d1e,0xb5d4d0663e11d1d1,0x70e30c64d0e8b108,0x60e8b78b8bac331e,0xaad0ea0e00e8b1e7,0x9e10ea2e05e130e,0x10ecdbda8c8cdbdb,0x665e005fe12e8c7e,0x4c4c441e4c1e3dd3,0x17e04c4c444c4c99,0xc1c1e004fe13e05e,0xc1c441e1c1e23e01,0x65c5c1edb1e1c441,0x5c1e01e5c1ea1e06,0x6c6c3e06c6c3e01e,0x6c6c991e6c1e300,0x6000edbdcdc1db6e,0xdcdc1e01edc1e5d,0xe0c04fe13e05e17e,0x67d7d63e59c6d6d2,0xb4e57d7d23e51e9c,0x1ebb7e00e5660e5,0x1e21ebb3e21ebb7e,0xb33e70ea2e0c1ebb,0xcb63e7a6d6daacbc,0xe7660e1b3e76cb]) Zcf Zve Zvg rfl (by decide +kernel)
def Zvi := Zi ZgK
set_option maxRecDepth 16384 in
lemma Zvj : 20 = ZgK.length := rfl
set_option maxRecDepth 16384 in
def ZgL : List (List Nat) := [[0xaaaa0000aaaa,w0,w6,w7,w2,w5],[0xcccc0000cccc,w0,w6,w7,w2,w5],[w132,w0,w6,w7,w2,w5],[w120,w0,w6,w7,w2,w5],[w104,w0,w6,w7,w2,w5],[w86,w0,w6,w7,w2,w5],[w84,w0,w6,w7,w2,w5],[0xaaaa0000aaaa0000,w0,w6,w7,w2,w5],[w0,0xcccc0000cccc0000,w6,w7,w2,w5],[w0,w6,w103,w7,w2,w5],[w0,w6,w7,w2,w5,0xffffaaaaffffaaaa],[w0,w6,w7,w2,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvk : Zt true ZT 7 ZgL := Zo (nl := 20) (nx := Zvi) (Zb ZdW 363 [0x6e17e05e15e3be0,0x20f2ce004fe13e01,0xe05e17e08e11b2e2,0x4b5e36e0ce106e13,0xbae030f0e910e92e,0xe4b1e01e4b7e01e4,0x640f9d001e4b1e33,0xf5bbd0e5b0e100ac,0xe5b5e05e2b3e5b50,0x2e2b2e261103e2b0,0x1e5b2e2b1100e144,0xbeb2e260f27e01e1,0xae070f0e410e45e3,0x1e3b5e23d2e01e3b,0xe11e3b1e21e3b3e2,0xe1b00ac680fad000,0x5e0b3e1b90f1bdd0,0xe0b2e33d0e04d1e9,0x3e0b1e1b100e1992,0x1e11e1b3e0b6110,0xe410e42e7b5e36e,0xe44d2e91e7bae0ed,0xb1e31e7b3e21e7b3,0xb992e9b5e3be01e7,0x5e00e1991e9b9e01,0xe11e33e9b1e01e9b,0x5e27e01eab00fe01,0x41eab3e45b442eab,0xe11e21eab1e20e14,0xe81efb6e01e8de01,0x10e05e82efb4e03,0xe01e81efb3e8ac0e,0x2c11b3e103e11e32,0x2c8e18d2e108e11e,0x8e10e7c2e0ce14e,0x2e210f100f2e1fd1,0x4e7c9e15b3e103e1,3297]) Zcf Zvh Zvj rfl (by decide +kernel)
def Zvl := Zi ZgL
set_option maxRecDepth 16384 in
lemma Zvm : 12 = ZgL.length := rfl
set_option maxRecDepth 16384 in
def ZgM : List (List Nat) := [[w0,w6,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvn : Zt true ZT 8 ZgM := Zo (nl := 12) (nx := Zvl) (Zb ZdW 26 [0xe6b1eebbd4d10fad,0xe6b1eeb8daceddd3,0xeb3e6b9d3dfd00f3,0x1e6b1e]) Zcf Zvk Zvm rfl (by decide +kernel)
def ZAe := Zi ZgM
set_option maxRecDepth 16384 in
lemma ZAf : 1 = ZgM.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsE : ZY true Zad ZT 9 := Zv Zag Zvn (by decide +kernel)

def stop_T : Nat := 6196795789822349006
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,7,15),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
lemma stop_B : ZA stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma stop_s_0 : Zd true stop_R stop_T (3689348814741910323,8,[2,5,4,0,3],false) := Zl (w := 0) stop_B Zke Zzs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_1 : Zd true stop_R stop_T (12297829382473034410,8,[3,1,4,5,2],true) := Zl (w := 1) stop_B Zau Zsr (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_2 : Zd true stop_R stop_T (281470681808895,8,[2,5,1,0,3],false) := Zl (w := 0) stop_B Zih ZyO (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_3 : Zd true stop_R stop_T (3674993371882992384,7,[2,5,4,0],false) := Zl (w := 8) stop_B Zbi Zkd (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_4 : Zd true stop_R stop_T (18374966859414961920,9,[2,5,1,4,0],false) := Zl (w := 8) stop_B Zag ZsE (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List ZI := [(3689348814741910323,8,[2,5,4,0,3],false),(12297829382473034410,8,[3,1,4,5,2],true),(281470681808895,8,[2,5,1,0,3],false),(3674993371882992384,7,[2,5,4,0],false),(18374966859414961920,9,[2,5,1,4,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_Z_ok : ∀ p ∈ stop_Z, Zd true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(0,0,1)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[(3,0,1)])]
set_option maxRecDepth 16384 in
def stop_t : ZK := (stop_C.map (ZR true stop_Z),[],[[]],[1,2,3,6,7,9,10,11,14,16,17,18,19,20,21,22,23,24,26,28,30,36,37,38,39,44,45,46,48,49,50,51,52,53,54,55,56,58,60,62],[0,4,5,8,12,13,15,25,27,29,31,32,33,34,35,40,41,42,43,47,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_tp : ZJ true stop_R stop_T stop_t := ZH (ZB stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,64,128,512,1024,2048,16384,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,67108864,268435456,1073741824,68719476736,137438953472,274877906944,549755813888,17592186044416,35184372088832,70368744177664,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,16,32,256,4096,8192,32768,33554432,134217728,536870912,2147483648,4294967296,8589934592,17179869184,34359738368,1099511627776,2199023255552,4398046511104,8796093022208,140737488355328,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := Zi stop_t.cuts
def stop_K16 := Zi (stop_t.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_cfg : ZL true stop_R stop_T stop_E stop_t 8 8 16777215 40 24 16777216 (ofL [281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := ZE stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[1,2,0,7,3,4,5,6]]
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w0,w6,w7,w2,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_9 : Zt true stop_T 9 stop_d_9 := Zo (nl := 0) (nx := []) (Zb stop_P 17 [0xe15e41e17e204fe0,0x3e16e37653]) stop_cfg (Zs true stop_T 8) rfl rfl (by decide +kernel)
def stop_x_9 := Zi stop_d_9
set_option maxRecDepth 16384 in
lemma stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_L : ZY true stop_R stop_T 10 := Zv stop_B stop_l_9 (by decide +kernel)

def Zf : Nat := 12249948283887202609
set_option maxHeartbeats 0 in
lemma ZjG : Zf < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZjH : ZaO Zf stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvo : Zd true stop_R stop_T (3674993371882992384,7,[2,5,4,0],false) := Zl (w := 8) stop_B Zbi Zkd (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvp : Zd true stop_R stop_T (12297829382473034410,8,[3,1,4,5,2],true) := Zl (w := 1) stop_B Zau Zsr (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvq : Zd true stop_R stop_T (50332416,3,[0,4],false) := Zl (w := 8) stop_B ZaT Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvr : Zd true stop_R stop_T (146028888098,3,[2,5],true) := Zl (w := 1) stop_B ZaT Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvs : Zd true stop_R stop_T (176609055252640,3,[5,1,3],false) := Zl (w := 5) stop_B Zat ZaD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvt : Zd true stop_R stop_T (18374966859414961920,9,[2,5,1,4,0],false) := Zl (w := 8) stop_B Zag ZsE (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvu : Zd true stop_R stop_T (280375465148160,7,[2,5,1,0],false) := Zl (w := 8) stop_B ZaQ Zku (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvv : Zd true stop_R stop_T (578721382704613384,3,[3,5,4],true) := Zl (w := 3) stop_B Zbj ZbI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvw : Zd true stop_R stop_T (365072220245,3,[2,1,5],false) := Zl (w := 0) stop_B Zbj ZbI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvx : Zd true stop_R stop_T (2314885530818453536,3,[5,4,3],false) := Zl (w := 5) stop_B Zat ZaD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrO : Zd true stop_R stop_T (187647121205930,6,[3,1,5,2],true) := Zl (w := 1) stop_B Zcp Zsn (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrP : Zd true stop_R stop_T (2459565875921944576,3,[2,4,3],false) := Zl (w := 33) stop_B Zat ZaD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrQ : Zd true stop_R stop_T (37383395353088,3,[2,5],true) := Zl (w := 9) stop_B ZaT Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrR : Zd true stop_R stop_T (150117696964744,3,[3,5,2],true) := Zl (w := 3) stop_B Zbj ZbI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrS : Zd true stop_R stop_T (65280,3,[1,0,2],false) := Zl (w := 8) stop_B Zat ZaD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrT : Zd true stop_R stop_T (864704322795998208,3,[0,5,4],true) := Zl (w := 10) stop_B Zbj ZbI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrU : Zd true stop_R stop_T (17294086455919964160,4,[5,1,4,0],false) := Zl (w := 12) stop_B ZdU ZsA (by decide +kernel)
set_option maxRecDepth 16384 in
def ZkE : List ZI := [(3674993371882992384,7,[2,5,4,0],false),(12297829382473034410,8,[3,1,4,5,2],true),(50332416,3,[0,4],false),(146028888098,3,[2,5],true),(176609055252640,3,[5,1,3],false),(18374966859414961920,9,[2,5,1,4,0],false),(280375465148160,7,[2,5,1,0],false),(578721382704613384,3,[3,5,4],true),(365072220245,3,[2,1,5],false),(2314885530818453536,3,[5,4,3],false),(187647121205930,6,[3,1,5,2],true),(2459565875921944576,3,[2,4,3],false),(37383395353088,3,[2,5],true),(150117696964744,3,[3,5,2],true),(65280,3,[1,0,2],false),(864704322795998208,3,[0,5,4],true),(17294086455919964160,4,[5,1,4,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrV : ∀ p ∈ ZkE, Zd true stop_R stop_T p := by
  intro p hp
  simp only [ZkE, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact ZrO
  · exact ZrP
  · exact ZrQ
  · exact ZrR
  · exact ZrS
  · exact ZrT
  · exact ZrU
set_option maxRecDepth 16384 in
def Zzg : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,1,4)]),(3,[]),(4,[]),(5,[(0,0,4)]),(6,[]),(6,[(0,0,3)]),(7,[]),(1,[(1,2,4)]),(1,[(1,2,4),(1,1,2)]),(1,[(0,3,4),(1,2,4)]),(6,[(0,0,1),(0,0,3)]),(1,[(0,3,4),(1,2,5)]),(6,[(0,0,1),(0,3,4)]),(1,[(0,3,4)]),(8,[]),(1,[(1,3,4)]),(9,[]),(1,[(1,1,2)]),(10,[(0,2,3)]),(11,[]),(1,[(1,2,3)]),(5,[]),(12,[]),(1,[(1,1,4),(0,3,5)]),(6,[(2,0,2),(2,3,4)]),(1,[(1,1,3)]),(13,[]),(5,[(0,1,4)]),(6,[(0,1,3)]),(6,[(1,0,2)]),(0,[(1,0,2)]),(6,[(1,0,2),(0,1,4)]),(14,[]),(0,[(1,1,2)]),(6,[(1,1,2)]),(6,[(1,1,2),(1,0,1)]),(6,[(1,0,1),(1,1,2),(0,0,5)]),(6,[(1,1,2),(0,0,4)]),(15,[]),(6,[(2,0,2)]),(0,[(1,0,2),(3,1,4)]),(6,[(0,0,1)]),(6,[(1,0,1)]),(6,[(2,0,1)]),(16,[(1,1,2)]),(16,[]),(5,[(0,0,1)]),(5,[(1,0,1)])]
set_option maxRecDepth 16384 in
def Zdy : List ZP := Zzg.map (ZR true ZkE)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zdp : ∀ x ∈ Zdy, ZbY true stop_R stop_T x := ZB ZrV (by decide +kernel)
set_option maxRecDepth 16384 in
def Zpe : List Nat := []
set_option maxRecDepth 16384 in
def Zpf : List Nat := [11929860,1855552,12230784,2945412,3842176,11964480,9719872,3686816,3842688,889860,10100864,888896,889220,263172,11931712,2986112,2462720,2462084,2462724,10096704,11927616,10358848,2421124,2987012,10363008,323972,848260,11817024,12231296,11849792,9834560,10367040,5525568,265248,13914176,263200,2987040,2986048,4476992,4213024,6310176,2945477,1591584,10367200,10100868,262532,262276,10103044,921664,12231044,12231300,10367364,13246592,2987008,2986372,12198016,897152,264452,9830464,2994564,12714048,12718144,13242432,888960,2683268,12120452,2987076,2987524,806976,3721476,10285444,1857796,9571362,12980288,9568384,10101124,4591680,2995360,10244160,12033056,4857984,12033058,14028864,1855876,15315332,263428,15343744,2994304,13504576,2994240,2995332,4858244,11858308,11916548,10103840,4858016,10100896,10367104,2945152,5906820,5124160,925824,1712256,5906560,5115968]
set_option maxRecDepth 16384 in
def Zg : List (List Nat) := [[4,2,5,9,0,996,1048705,7,19,4772,4704,676,4702,967,22,2759],[926,2788,4774,1646,947,2292,897,677,1048706,606,45,1,877,2216,4483,25],[607,4481,691,823,1048703,2857,1642,44,4803,2689,1048707,2286,17,504,3728,794],[937,2222,2718,962,4777,503,1572,1032,518,38,1048708,2853,1417,705,867,621],[1579,33,1576,37,21,951,1487,2889,4608,2783,2787,1649,4707,2615,1048709,932],[2414,1048702,4599,1473,778,10,1048711,29,4724,11,1516,774,4844,2119,1048710,35],[3722,1048701,1048712,2468,4630,3658,2586,2819,2824,1002,41,8,3308,386,4730,2754],[2918,1048713,1048700,4503,881,4781,39,1048714,656,3652,3303,4809,1995,40,2344,176],[4714,4755,4671,2113,1196,385,4800,2241,1048699,36,933,23,1048704,1482,4733,32],[3279,1358,13,4509,1048719,400,4298,3373,1680,2299,1048698,420,2829,1314,859,1048696],[1048697,2848,4711,2566,4739,31,2739,2922,1476,1048715,2229,4368,1048695,646,2562,1351],[2680,2506,1048720,2576,1048716,3209,2899,495,2684,1048718,2852,2651,2716,1031,641,3549],[1343,1048693,1991,3082,46,1446,15,12,1048726,1048717,3555,2001,4604,3227,1048689,1048725],[2497,18,1048694,642,2434,4731,961,3238,4722,1016,14,3344,3,4280,461,1048721],[4727,48,34,2728,1145,2598,863,1552,1048692,4490,1048731,2701,2725,4601,1048729,1048682],[660,1610,1127,4760,4792,1197,1379,2224,1048742,1048722,1048724,1048733,3377,1048687,1048683,1048665],[4534,4501,2655,1023,764,4195,1791,1048728,740,3437,3431]]
set_option maxHeartbeats 0 in
lemma Zvy : ZcT Zf Zpe = true := by decide +kernel
lemma capStep {D D' : List Zh} (hD : Zc Zf D) (hs : List Nat) (h : ZdQ Zf Zdy D Zpf Zpe D' hs = true) : Zc Zf D' := ZiV ZjG ZjH Zdp hD Zvy D' hs h
lemma capStepP (CP : List Nat) (hH : ZcT Zf CP = true) {D D' : List Zh} (hD : Zc Zf D) (hs : List Nat) (h : ZdQ Zf Zdy D Zpf CP D' hs = true) : Zc Zf D' := ZiV ZjG ZjH Zdp hD hH D' hs h
set_option maxRecDepth 16384 in
def Ze : List (List Nat) := [[w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15],[w16,w17,w18,w19,w20,w21,w22,w23,w24,w25,w26,w27,w29,w28,w30,w31],[w33,w32,w34,w36,w38,w37,w35,w39,w40,w41,w43,w42,w44,w45,w46,w50],[w48,w49,w47,w52,w51,w53,w54,w56,w55,w60,w59,w57,w58,w63,w62,w61],[w66,w65,w64,w68,w67,w72,w71,w69,w70,w75,w74,w73,w82,w83,w81,w80],[w79,w78,w76,w77,w95,w92,w90,w94,w91,w89,w93,w87,w88,w100,w101,w98],[w99,w96,w97,w117,w118,w116,w114,w115,w112,w108,w113,w109,w110,w85,w107,w111],[w106,w127,w128,w125,w126,w122,w124,w121,w123,w149,w150,w151,w143,w144,w145,w146],[w142,w147,w148,w102,w139,w140,w141,w137,w138,w192,w193,w185,w186,w187,w188,w189],[w190,w191,w177,w178,w182,w180,w183,w184,w169,w170,w172,w179,w176,w181,w175,w174],[w167,w168,w160,w171,w173,w163,w165,w164,w157,w158,w161,w162,w166,w159,0xaa008e0eaa008e0e,0xaa00a000aa00a222],[0xff00c000ff00f030,0xaaaaa0a0aaaaaaaa,0xffffccccfffffcfc,0xaa00aa0aaa008a0a,0xaa008800aa008f0f,0xf0f0f0f0f0f0cfcf,12336,0xff00f000ff00f333,0xffffc0c0fffff0f0,0xf0f0f0f0f0f0ffff,0xfffff0f0ffffffff,0xff00ce00ff00ce00,0xff00ce0aff00ce0a,0xff00cf00ff00cc00,0xff00cf0fff00cc00,0xff00ff0fff00cf0f],[0xf0f55557f7f,0x1f1f00003f3f,0xf0f0c0c0f0f0cfcf,0x30f0000030f,0xaaaa8f8faaaa8f8f,0xfffffcf000000000,0xffffffffffff0f0f,0xf0f0f0f0f0f0f3f3,0xa0a0a0a0a0a00000,0xfaf0faf0aa00aa00,0xf0f0f0f0a000a000,0xfaf0faf000000000,0xfaf0faf0f0f0f0f0,0xffffffffa000a000,0xaaaaa0a0aaaa0000,0xfcfcfcfcfcfccccc],[0xffffa8a8ffffa8a8,0xffffaaaaffff8888,0xffffaaaaffffa0a0]]
def Zvz : List Zh := Zk Ze 256 4 (unB 30 0x814c111b0c01444814c2bdb05016548159591c8b01096c30f825b0564117016284d 9)
def ZvA : List Nat := [521,804,12202112,2990468,3964,2761,2675,522,833,852,2093]
set_option maxHeartbeats 0 in
lemma ZbB : Zc Zf Zvz := capStepP ZvA (by decide +kernel) (ZdO Zf) (Zj 51 0 0 (Zb Zg 0 (unW 0 0))) (by decide +kernel)
def ZgW : List Zh := Zk Ze 256 5 (unB 40 0x581080044d581034044d5810e0044d301638044d301634044db81428044d305828044d581028044d301554044d301484044d58281c044d30140e304d581004384d081412284d301404944d 15)
def Zpg : List Nat := [1,3838,2,2949508,11853888,2706,12234880,3655,357,548,2755,855]
set_option maxHeartbeats 0 in
lemma Zph : Zc Zf ZgW := capStepP Zpg (by decide +kernel) ZbB (Zj 51 9 0 (Zb Zg 5 (unW 0x115f1924df15f 1))) (by decide +kernel)
def ZgX : List Zh := Zk Ze 256 5 (unB 40 0x2c15e804452dcc280445d8142804452c582804452c155404450816c404452c148404453c1484044508142a3c452c140dc845081435c845081412c04500081590452c14049445581070044d 15)
def Zpi : List Nat := [521,3964,2224,10371296,10248256,3059,796,841,522,804,513,548]
set_option maxHeartbeats 0 in
lemma Zpj : Zc Zf ZgX := capStepP Zpi (by decide +kernel) ZbB (Zj 51 9 0 (Zb Zg 8 (unW 0xa61df62f70bdf109c288df31f 2))) (by decide +kernel)
def ZgY : List Zh := Zk Ze 256 5 (unB 39 0x205309009440a604a12ac30049425610808494220504442b560a14027e88148404fdb020180ab2c050a01566c081a022ad810e0045560290808aa5b30301314a08076462ac15ec0445 15)
def Zpk : List Nat := [1,3964,2243,357,1901,2,782,2596,11853888,971,1617,548]
set_option maxHeartbeats 0 in
lemma Zpl : Zc Zf ZgY := capStepP Zpk (by decide +kernel) ZbB (Zj 51 9 0 (Zb Zg 11 (unW 0x15f06fdd4fb1f2c8df2c8dfebadf6 2))) (by decide +kernel)
def ZgZ : List Zh := Zk Ze 256 5 (unB 40 0x2cb82804252c315404252c30840425303c84042508b884042509188404258c100e44252c300cc825300834c825081412d0250008c08825e808108825300814f8250814c0f8252c0810f825 15)
def Zpm : List Nat := [521,3964,925760,15347840,788,812,2990468,522,3821,841,1777,513]
set_option maxHeartbeats 0 in
lemma Zpn : Zc Zf ZgZ := capStepP Zpm (by decide +kernel) ZbB (Zj 51 9 0 (Zb Zg 15 (unW 0xe30df240df15d02068dfc301ef02f5f1032fdb 3))) (by decide +kernel)
def Zha : List Zh := Zk Ze 256 5 (unB 40 0x2c1080046d2c1034046d3c1034046d2c10e0046d3c10e0046d2c3028046d2c1028046d2c281c046d2c1004386d8d180c042532480c04252c311c042508122c04252c3134042530d8280425 15)
def Zpo : List Nat := [1,3838,15347840,811072,2039,357,2,548,2243,893956,365,2029]
set_option maxHeartbeats 0 in
lemma Zpp : Zc Zf Zha := capStepP Zpo (by decide +kernel) ZbB (Zj 51 9 0 (Zb Zg 4 (unW 0x28f69cfc 1))) (by decide +kernel)
def Zhb : List Zh := Zk Ze 256 5 (unB 40 0x15f0102805153810280514100ed8051410292805000814c10530081405112c08100511081410c91108141110f90008140595081821959108141006d5d8100c046d2c1070046d 14)
def Zpq : List Nat := [521,12234880,357,2949508,2763,2,341,2289,981,4077,321,548]
set_option maxHeartbeats 0 in
lemma Zpr : Zc Zf Zhb := capStepP Zpq (by decide +kernel) ZbB (Zj 51 9 0 (Zb Zg 22 (unW 0xd30df968df968dfc301ef9c15f9c15f241dffc60e38df0068dfe38df15f248dffdc40dfd76dfd30df 6))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZvB : List Zh := ((ZgW ++ (ZgX ++ ZgY)) ++ (ZgZ ++ (Zha ++ Zhb)))
set_option maxRecDepth 16384 in
lemma ZM : Zc Zf ZvB := (Za (Za Zph (Za Zpj Zpl)) (Za Zpn (Za Zpp Zpr)))
def Zhc : List Zh := Zk Ze 256 6 (unB 47 0x1a05040a01134a200814022688141154044d10282108089b60403080113580a1410022694100ccc044d20f81890089a5040a1201136c08060e0226b014281c044d1028201c609ac0503012613580a08021c2688141004944d 15)
def Zps : List Nat := [1,4094,10371136,2991108,357,3959,2,12235392,2226,3693,841,2194]
set_option maxHeartbeats 0 in
lemma Zpt : Zc Zf Zhc := capStepP Zps (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 27 (unW 0xa54df230001ff1d0001ff6f20001ff13d6df7d6df7d6dfd801efdc0001ff039dfb3f44f430001ff1d0001ff15f6fc61fdbcbf15ff4bdf330001ff2d1dfdc0001ff 9))) (by decide +kernel)
def Zhd : List Zh := Zk Ze 256 6 (unB 49 0xc055803011346028f818089a40107c0c044d180a083802268c0504200113410282100089a30141034044d040a091c02268205048d0113458602850089a00301428044d18040a1402268c05040a01136b8282050089a5c141028044d 15)
def Zpu : List Nat := [521,4092,10371136,10105220,3059,2,11853888,357,2277,2698,513,2716]
set_option maxHeartbeats 0 in
lemma Zpv : Zc Zf Zhd := capStepP Zpu (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 33 (unW 0x679f1b3f44f754df63f46f6ed9af1901ef72ff5fc3f291df17ff44df291dffde801ef61f0901effc31f68ff801effd354dfe801efb1feded 7))) (by decide +kernel)
def Zhe : List Zh := Zk Ze 256 6 (unB 49 0xb0504010e11400103043208a0008140494450a080602636e8c0593030113730282018089a8c14100c044d760a08060226d90504030113570282018089a2c58100c044d182c08060226821604030113428b02018089a0058100c044d 15)
def Zpw : List Nat := [1,3964,12234880,3821,2149,981,2,841,292,10371296,2991108,2224]
set_option maxHeartbeats 0 in
lemma Zpx : Zc Zf Zhe := capStepP Zpw (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 55 (unW 0x9c9f1dfc1f7d6df1340001ffc1f175bdf7d6df10c90df11291dfeb0001ff140001ff0075bdf754df02901ef0291df3d1df3fa0001ff0344fd8f4c0b1ff5fb3fb3f219dfb3f039dff5f6132fd4f374df6131f31fdb1b3f 11))) (by decide +kernel)
def Zhf : List Zh := Zk Ze 256 6 (unB 46 0x3c0814280445273050a0111481458280445205100a01116c1410280445c0205210111400814840445b050a080111481484200445b050a07011148142804644520504038f11481428046045002050372116c140c049845 15)
def Zpy : List Nat := [521,4094,10248256,10371296,2226,3047,12235392,841,1617,2261,1,284]
set_option maxHeartbeats 0 in
lemma Zpz : Zc Zf Zhf := capStepP Zpy (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 29 (unW 0x7d6df0b1f0d4f290dffc00cbf160e01161f8dff5fd81dfb1f0669adffc30177f 4))) (by decide +kernel)
def Zhg : List Zh := Zk Ze 256 6 (unB 46 0x816e40c0445b051f0301117c147c0c0445b05041c01116c141080044520504b801114815d0340445b05040d01117c1410340445002057b0111400815e8044500b050a01116c301428044500f050a01116c0814280445 15)
def ZpA : List Nat := [521,4092,10371136,10371296,2596,3059,11821120,798,2277,1739,1,1617]
set_option maxHeartbeats 0 in
lemma ZpB : Zc Zf Zhg := capStepP ZpA (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 55 (unW 0x9af069f6df62fb1fed09c073f646f32f61bdfb1fdaf13ab1df103af690df0fd61bdf0e03af161bdfdba1bdfb1fdaf061f3901effde80df0fd4901efed61bdfd8f3013901ef1e80df298df0 10))) (by decide +kernel)
def Zhh : List Zh := Zk Ze 256 6 (unB 50 0x2c14100c04c50f05040301316ec14100c04c505160403013141440100c04c5050403ba0131458100c2004c5050403330131414100c4804c50b057403011142dcc100c044536050403011142c58100c04450b055803011140816500c0445 15)
def ZpC : List Nat := [521,4092,10248256,983,2224,2,10104992,513,3693,11821120,3829,2604]
set_option maxHeartbeats 0 in
lemma ZpD : Zc Zf Zhh := capStepP ZpC (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 22 (unW 0xc19df3d6df003afdb44f3af03af3afad6df063f46f690df0e63bfa54df1 4))) (by decide +kernel)
def Zhi : List Zh := Zk Ze 256 6 (unB 48 0x814102805598c14100c04551458100c04550058100c045530147c0c0455081410800455301410340455003014280455303c142804553008142804551440102804550814108404555818e01c045558181c043855081410049455 15)
def ZpE : List Nat := [1,12234880,357,1617,3053,2149,9723968,2,3964,2949573,3047,2198]
set_option maxHeartbeats 0 in
lemma ZpF : Zc Zf Zhi := capStepP ZpE (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 28 (unW 0x6161633161f1db15f3940001ff37d6df37b0001ff9c291df2a0001ff44f139f7df132d1df 5))) (by decide +kernel)
def Zhj : List Zh := Zk Ze 256 6 (unB 46 0x3014280424a1204210109287028200424a10020504412b4008108824ad2050425092b4810209424ad205040a015e6c14100c04fd2051f03013f4814103404fd002050a013f4814402804fd205040a015a7014100c0559 15)
def ZpG : List Nat := [1,3964,2243,343,3697,12235392,357,2949573,2277,514,11935808,2293]
set_option maxHeartbeats 0 in
lemma ZpH : Zc Zf Zhj := capStepP ZpG (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 65 (unW 0x15f1ed698df370001ff44f46f4bf0fc6df698dfed9b8df97cdf9b8df254dfc801ef04a0001ff4c297cdf9f3df97cdf02cbfc801ef9c63f020062ffdb10dfec6df31e88dfdc8df69af15f9af9c63af61bdf354df754df6e09df039df3dc8df3af1219df3af354df364a0001ff 14))) (by decide +kernel)
def Zhk : List Zh := Zk Ze 256 6 (unB 48 0x8141020f8250814101cf82508141004f82508102004f825081410ca40253008140494252c08100494253c08100494256808103404a16814102804a114100c046ca18c100c0424a158100c0424a1307c0c0424a13010340424a1 15)
def ZpI : List Nat := [1,3047,2,929920,2998660,357,10367104,341,986,3693,2763,36]
set_option maxHeartbeats 0 in
lemma ZpJ : Zc Zf Zhk := capStepP ZpI (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 37 (unW 0x15901ef11d00fc6dfb50001ff0291df7a0001ff750001ff0d801ef9a0001ff850001ff04af3fc6dfa7cdf8b8df3af8b1dfb3fdc3dfccf4c0dc3df0960001ffdc3df790001ff9a0001ff1ed 10))) (by decide +kernel)
def Zhl : List Zh := Zk Ze 256 6 (unB 48 0x81411403825081021403825081410c838250008192c882500093c1c8825e808181c882568081004882508401004882508104804882508141005102508102005102500081410f8250814111cf82508141028f82500081020f825 15)
def ZpK : List Nat := [262,929920,513,4087,15347840,2949508,804,514,3949,1624,3053,341]
set_option maxHeartbeats 0 in
lemma ZpL : Zc Zf Zhl := capStepP ZpK (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 58 (unW 0x1da901efec6df204c015f089f3df29901efcbfc801ef6209f3df2cbfc801ef72f021d44f03af03afcbf0b10dfd4f3d6df1ec6df61f600e50001ff110d0001ff0619df0115901eff2f8901effc6df7901ef6901effc6df 11))) (by decide +kernel)
def ZdX : List Zh := Zk Ze 256 6 (unB 48 0x81034c82508141034c82508bc1034c82508141134c82508141028c82508103420c8250814c00c98252c300c049825000814c03825e808141038250814c01038250008c0203825e808102038252c3010043825085810043825 15)
def ZkF : List Nat := [1,925760,3697,877,12235392,278,2949508,1884,2,3053,1609,841]
set_option maxHeartbeats 0 in
lemma ZkG : Zc Zf ZdX := capStepP ZkF (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 58 (unW 0x72fa93df0a7cdf1d01cbf379df0290df003d6df0061a01ef56f3d8df2031f20850001ff224a0001ff4c2231f020a01ef0060f901ef4c2e901ef3d901efc901ef22b901ef7dedfec6df00b1dfaa0001ff9f8df00 11))) (by decide +kernel)
def ZdY : List Zh := Zk Ze 256 6 (unB 48 0x810704804252c10284804250810844804252c30281c04250858281c04250810357c04250814100e44250008c00c6025e808100c602508c0100c602508111c0460253008280460253008140cc8250814c00cc8252c08100cc825 15)
def ZkH : List Nat := [521,925760,3697,272,12202112,12124548,812,971,2003,522,341,513]
set_option maxHeartbeats 0 in
lemma ZkI : Zc Zf ZdY := capStepP ZkH (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 53 (unW 0x97cdf37cdf3affd374df32f37cdf3af0298df0f801ef3af3af9f8df1d97cdf1d1f1df06022cbf21a01ef2a01ef97cdfdaf02654df1d00cbfcbf1d1f1df072f0d801ef6b1f11d046f1a01ef4b0001ff0 10))) (by decide +kernel)
def ZdZ : List Zh := Zk Ze 256 6 (unB 48 0x3008148404252c08108404253c0810840425680810840425084010840425081035000425081034d004250810292004252c30282004253008842004252c100ccc04258c100ccc0425081034cc0425081034a404258c100c480425 15)
def ZkJ : List Nat := [521,3964,12202112,11862404,337,1621,9723968,3047,2178,2,513,357]
set_option maxHeartbeats 0 in
lemma ZkK : Zc Zf ZdZ := capStepP ZkJ (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 10 (unW 0x15f66a54df44f9cdc8df8b0001ff00 2))) (by decide +kernel)
def Zea : List Zh := Zk Ze 256 6 (unB 48 0x815182804250814c02804252c30102804252d5c102804252c5c102804252c68102804253c6810280425d808102804250914102804250858102804250a54102804252c40102804253c40102804252c0811540425003008840425 15)
def ZkL : List Nat := [9,4092,15347840,2991108,869,788,925760,3829,514,833,2178,804]
set_option maxHeartbeats 0 in
lemma ZkM : Zc Zf Zea := capStepP ZkL (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 21 (unW 0xe6f01d2cf1a01ef0298df0ed619dfed63e0634af03d1df09a0001ff 4))) (by decide +kernel)
def Zeb : List Zh := Zk Ze 256 6 (unB 46 0x81412fc0425c02054d01096c081134042520546be0109481412f4042520530bc0109402c3028042500c0f0a01096c3008280425c0f020a01096c3014280425c0f050a010948b814280425c02160a0109481530280425 15)
def ZkN : List Nat := [1,4092,15347840,788,983,2698,10248256,2,357,925760,3829,1619]
set_option maxHeartbeats 0 in
lemma ZkO : Zc Zf Zeb := capStepP ZkN (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 33 (unW 0x15f0b1f0c3f01db10df4a01ef01d270001ff1a01ef077f3cff801ef32f3a01ef3f801ef106ed62ffd7b0001ff000b1df0 7))) (by decide +kernel)
def Zec : List Zh := Zk Ze 256 6 (unB 49 0xb0c040d0109460782068084b980810340425ce04081a0212ba02040d0109411702068084a094410340425045a081a02128216040d0109411b82068084a091810340425052c081a0212821604380109460102a38084a2c08111c0425 15)
def ZkP : List Nat := [9,4092,925760,14032960,3829,10,11853888,272,1621,3821,357,2236]
set_option maxHeartbeats 0 in
lemma ZkQ : Zc Zf Zec := capStepP ZkP (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 31 (unW 0x6072f01d44fad6df44fa54dfa54df56f02061e017f9af20a901ef77f0070001ff164afda0001fff44df 6))) (by decide +kernel)
def Zed : List Zh := Zk Ze 256 6 (unB 47 0xb0c5803010956183e060212b03c7c0c04251170f818084a2461f030109561808380212e80810700425108020e0084ab0c04200109560408400212bc081080042510b02100084ac022f0d010940048c1a02128008c0340425 15)
def ZkR : List Nat := [521,4092,15347840,11862404,292,3829,2,925760,321,1621,513,2293]
set_option maxHeartbeats 0 in
lemma ZkS : Zc Zf Zed := capStepP ZkR (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 33 (unW 0xe679fe6f73f0b1fa54df44f0ed0e02062f290df18b3df31f26a01ef8b3df0a54df1d1b0001ff002cbf5a01ef0 6))) (by decide +kernel)
def Zee : List Zh := Zk Ze 256 6 (unB 49 0xb2304030109731182018084a8c3c100c04251676080602128c360403010945ac82018084a8c68100c0425165c080602128b1604030109518b02018084a3c58100c0425053008060212a31004030109414b82018084a0a48100c0425 15)
def ZkT : List Nat := [521,15347840,11862404,357,925760,3829,2,513,841,4092,1621,556]
set_option maxHeartbeats 0 in
lemma ZkU : Zc Zf Zee := capStepP ZkT (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 16 (unW 0x56f3a01ef0060f801efa54dfd4f3e00c0001fff801ef0 3))) (by decide +kernel)
def Zef : List Zh := Zk Ze 256 6 (unB 48 0x30081428046d08141028046d2c100c20046d8c100c20046d08103420046d0810e020046d2c100c1c046d3c18e01c046d0814281c046d08100c04606d08141004386d3c181c04386d0814130004252c30bc0c04252d98100c0425 15)
def ZkV : List Nat := [1,925760,12202112,3047,2,3949,811072,292,3838,788,971,3655]
set_option maxHeartbeats 0 in
lemma ZkW : Zc Zf Zef := capStepP ZkV (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 23 (unW 0x6d801ef73f7d6dfb3fdbfc62ffc44f17fc3f77f7a01ef39af9f1df0270001fffc63f4b0001ff0 5))) (by decide +kernel)
def Zeg : List Zh := Zk Ze 256 6 (unB 48 0x814100c070900081428056d0814100c0705002c100c046d2c30100c046d003c100c046d2c08100c046d2c14100c046d8c14100c046d3c14100c046d2c58100c046d3c58100c046d08141080046d08141034046d081410e0046d 15)
def ZkX : List Nat := [521,15347840,3053,2,2243,3059,4092,10248256,321,1,1739,2698]
set_option maxHeartbeats 0 in
lemma ZkY : Zc Zf Zeg := capStepP ZkX (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 41 (unW 0xb1df0ecbf0b1df354df0cbf00b1df690df8a01ef1219dfb1fdb46f11b3f31f73fdd6df3311354df61b3fb3f6161b3f73f16db7c0001ff 7))) (by decide +kernel)
def Zeh : List Zh := Zk Ze 256 6 (unB 45 0x22e0521018028201b400a814100d280500a08069402d04034a12015028201e180a02c58281c060040a0c968280206084b4140102a783a0a02c5810043a0040a080288a0504080144401030400b2a02c30140496 15)
def ZkZ : List Nat := [1,12234880,341,1877,2243,2949508,522,357,2289,11935808,3706,3949]
set_option maxHeartbeats 0 in
lemma Zla : Zc Zf Zeh := capStepP ZkZ (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 90 (unW 0xd801ef2cf260001ff44f23dd6df44f2d74df44f21d0001ff37cdf44f237cdfa7cdf9f6df0b3dfe80df140001ff2cfe80df354df9b8df29b8df15f28c801ef291df29b8df2d47dfdc6df2d47df9b8dfc801ef291df9b8df97cdf291dfdc6df2d0001ff28c801ef291df040001ff070001ff9cfc000b1df1e06fc6df00dc6dfcbfcbf33af6033af0e88df0cb8dfd81df03afcbfd4bdfdc6df3afcbfec0001ff070001ff660001ffaa0001ff 22))) (by decide +kernel)
def Zei : List Zh := Zk Ze 256 6 (unB 45 0x54e0403016a708020180a02c581070060162c08400300b16040d018078b020680c02c5810e00601e2c08700300c36050a0180597028500c02c305828060162c08140300b0c05550180586029080c0303c148406 15)
def Zlb : List Nat := [521,3964,2,13250688,3059,2261,2243,11853888,11862404,556,1,2003]
set_option maxHeartbeats 0 in
lemma Zlc : Zc Zf Zei := capStepP Zlb (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 36 (unW 0x28c0001ffa54df2440001ffdb0001ff440001ffdb0001ff440001ffdbfb50001ffcb0001ff540001ff5a0001ffc50001ffba0001ff17f860001ff3b0001ff260001ffc60001ff3b0001ffe60001ff550001ffeb0001ff340001ffeb0001ffd60001fff50001ff5b0001ffe60001ffe50001ff3a0001ff68f960001ff8b0001ff 16))) (by decide +kernel)
def Zej : List Zh := Zk Ze 256 6 (unB 44 0xd858100c06015f0100c0581538100c05 3)
def Zld : List Nat := [1,12234880,3964,2,3943,2261,9723968,3053,556,983,2243,10105220]
set_option maxHeartbeats 0 in
lemma Zle : Zc Zf Zej := capStepP Zld (by decide +kernel) ZM (Zj 51 89 0 (Zb Zg 7 (unW 0x4cfdaf291df28d0001ffa54df2 2))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZvC : List Zh := ((((Zhc ++ Zhd) ++ (Zhe ++ (Zhf ++ Zhg))) ++ ((Zhh ++ (Zhi ++ Zhj)) ++ (Zhk ++ (Zhl ++ ZdX)))) ++ (((ZdY ++ (ZdZ ++ Zea)) ++ (Zeb ++ (Zec ++ Zed))) ++ ((Zee ++ (Zef ++ Zeg)) ++ (Zeh ++ (Zei ++ Zej)))))
set_option maxRecDepth 16384 in
lemma Zq : Zc Zf ZvC := (Za (Za (Za (Za Zpt Zpv) (Za Zpx (Za Zpz ZpB))) (Za (Za ZpD (Za ZpF ZpH)) (Za ZpJ (Za ZpL ZkG)))) (Za (Za (Za ZkI (Za ZkK ZkM)) (Za ZkO (Za ZkQ ZkS))) (Za (Za ZkU (Za ZkW ZkY)) (Za Zla (Za Zlc Zle)))))
def Zhm : List Zh := Zk Ze 256 7 (unB 54 0x3014100c20044d2041f030801134814102820044d20504031201134014100c48044d20504033c01137014100c1c044d0370603070113481410281c044d006033307011340180ca41c044d20504030119134814100c04984d0020504010e13400814100c05a5 15)
def ZpM : List Nat := [1,3047,357,2991108,12234880,11862404,4094,2,2226,1617,812,2633]
set_option maxHeartbeats 0 in
lemma ZpN : Zc Zf Zhm := capStepP ZpM (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 126 (unW 0x63b66de7df14f6c3b61f42adf26c14f20f87ffc930df27f14f27f6cb61df62360001ff650df26c26961df2de7df850dfd3f861df682f15fde7df6cdefdfdefdfb3fd3f86fb3fd3f806f13c1168f82fe8fd3f6cde7dfb3fde8dfb3f86f3b1106f13cde7dfb3fde01efb3f86f81106f13cdcf5e9dfe911efe50001ff6c2df4a0001ff9c27ff911ef2682f0e2de4df215f20e6c285f85f237f37f89f282f227f327f27f2e911ef220f6c1185f85f26c 22))) (by decide +kernel)
def Zhn : List Zh := Zk Ze 256 7 (unB 55 0x17050403011340340a08060226b00814100c044db810282018089ba020504030113440a2008060226801440100c044d102c982018089a2050458030113440a08720602268814107c0c044d00102820e0089a00205040d011356040a081402268008141028044d 15)
def ZpO : List Nat := [521,4092,2003,10105220,2,10371136,11862404,812,2149,3829,1,357]
set_option maxHeartbeats 0 in
lemma ZpP : Zc Zf Zhn := capStepP ZpO (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 141 (unW 0x87f83f8edd3f809fcabdf8d3f860001ffd3fd3f8820f6c3c188f88f837f23bfcabdf2e60001ff65f206f23c9cbdf9cbdf237f72f32f540df20f85f83fd3f78fd3f20f85f65f3c5811ef20fd71df85f46fd8fe0cdf2040df74adf220f6c3c6b71df29cbdf9cbdf237f9c390001ffebf660001ffb45df2811ef17fa90001ff39f20f85f20f85f9c79f42adffaf39f20f185f2e7fcabdf268f2220f6c285f85f2eaf297f17f2220f6c285f85f2eaf27f72f9c6c2811eff5f0e627f31fe2cdfe6f7c2df270001ff46f20f6c3c27f2811ef2811efd8feaf 27))) (by decide +kernel)
def Zho : List Zh := Zk Ze 256 7 (unB 54 0x814282004450027d0a080111403c1828200445f02060a0801116c14100c1c0445002050a0701114814100c0464452060a080119114814100c04604500206030872114008140c0498450020504010e1140081820049445b0c0504030113403014100c044d 15)
def ZpQ : List Nat := [1,2291,3697,10371296,10248256,12235392,2604,3054,3053,841,967,1739]
set_option maxHeartbeats 0 in
lemma ZpR : Zc Zf Zho := capStepP ZpQ (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 167 (unW 0x688f79fdb61f33f2f00b9df303011333a11ef88f11b45df0b9df30b1df2a11ef1a11ef891df115bfa5f5d2dfa5fed88f09fdbed3e0cdf8d7df0b9df37c9df0a5f0a11ef11309f689df63fa5f15f688f03034e01315f1db5e9dfa5f82f160001ff38f0a0001ff00c1fa8bdf16c1f120f8d7df0b9df30a5f0a11ef11fca8bdf0e0983df01061f0e00e3db3e0b4cdf015f0e033b911efb911ef303d50df03000b9df0b4cdfb45df0a5f0a11ef33061df030bfd31ffc32f0b79f0b62fdbfcfc94f0bdb0bfddb95fed5e2df0b6a50001ff9c0b3c8a0001ffed 27))) (by decide +kernel)
def Zhp : List Zh := Zk Ze 256 7 (unB 54 0x814e40c0445c02051f0301114008147c0c044500205042001117008141034044500205040d01114030081428044500002050a011140081410280445b05040308011148147c0c200445294060308011148141034200445002067b080111400819e8200445 15)
def ZpS : List Nat := [521,4092,2084,10371296,3047,10248256,12235392,321,2744,3053,1619,1]
set_option maxHeartbeats 0 in
lemma ZpT : Zc Zf Zhp := capStepP ZpS (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 146 (unW 0xd65df1d65df0110049f10d60001fffbf01a8bdf9c4df02cf2e014c77f0088f080f2e0330370001ffb911efe7f0aaf0039f2e09cb911efb911ef97f3d4f72f88f17f03303fcfdfc88f80f0f2ffd00db031f0070001ff0e056f3c3ff2f03fc303088f2e0333b87f6de7df3b03cf62fdefdfccf65f2a11ef187f039f6defdfb911efc1f14f88f0b9df1d8fc1f114f3cf13ea2df10891df11e82df0014f88f0b9df10c0001ff019c4df14f00a5f0a11ef11 22))) (by decide +kernel)
def Zhq : List Zh := Zk Ze 256 7 (unB 56 0x14100c04c58c14100c2004c50814100c2004c50014100c2004c558180c201c04c5000815d00c0445002c14100c04452c3014100c0445003c14100c04452c0814100c04453c0814100c044509cc14100c0445081458100c0445081440100c0445300814e40c0445 15)
def ZpU : List Nat := [521,4094,3047,10371136,2224,10371296,11821120,3949,2,1,2669,321]
set_option maxHeartbeats 0 in
lemma ZpV : Zc Zf Zhq := capStepP ZpU (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 127 (unW 0xce0ea0001ff650001ff004c0e00b0f5f0b1ff5f78f87f47fb1f62f78f081cdf2e078f009f15adf0e04a11ef4cba0001ff650001ff0b00d65dffc89f0a11ef32f132f88f47ffdebf11260001ff133027fa83dfa83df1fcdb88ffdfd72fc3fed6d50001ff09cfced0b0b1f72f79fed14f132f88f09f31f63ed3301130b86f0d65df047f614f14f1d65df78f47fc60001ff049f00c3f360001ff127ffbf0e0686f147f8b0001ff047f 21))) (by decide +kernel)
def Zhr : List Zh := Zk Ze 256 7 (unB 56 0x10180ca404550014100c4804550058180c1c0455081410281c04550814100c04985500081822683855026418201c3855000814100438550018a41c043855081018200494550818201c049455000814100c0581008c14100c04c58c0814100c04c5000814100c04c5 15)
def ZpW : List Nat := [1,2291,1617,10371136,3053,877,2,4094,2949508,3047,2084,12235392]
set_option maxHeartbeats 0 in
lemma ZpX : Zc Zf Zhr := capStepP ZpW (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 158 (unW 0x314f890dfb3f141adf314f114f112330b86f20b6cc61df1117fde8df1c3fb3f1de8dfde8dfb3f61e1de8df0e36c2df315f2a5f15bf25bf32a5f0b9c7df4d8df1a5f1a5f1212a5f5bf25bf12a5f645df9c7dfa5f1a5f19cbdf2320b220b29c26c285fde8df6de01ef3a5f3a5f119c7dfa5f1a5f119c4df366c2df14f5bf36c2dfa5f37f37f27f10b227f327f0b27f2120f6c11fc20f20f62f3e09c4df2e020f6c20f4c20f20f020ffd20f20f5d0001ff1e09c4df3e06c20f4c 24))) (by decide +kernel)
def Zhs : List Zh := Zk Ze 256 7 (unB 54 0x1a814100c0455c020504030115401440100c0455205041f03011540081410340455f0205040a01154008141028045502c040308011548101880200455205040a08011540301828200455c0f060a080115405c1828200455c02060a0801154010180ccc0455 15)
def ZpY : List Nat := [521,4092,10371136,1747,2,10105220,1739,11862404,877,3047,2226,2698]
set_option maxHeartbeats 0 in
lemma ZpZ : Zc Zf Zhs := capStepP ZpY (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 133 (unW 0x2182f47f47f0b2365f65f0ba4fa4f21182ffd6a4f1320b190df0ba4fa4f26ce71df0e162f42adfc3f82fd4fa4f20f1231f82f0b62f0b5e9df2220f6c185feaf27fdb62fdbdb327f82ff2ffc0b7c2df17f36c27f2811efeaf47f321e0cdfa4fa4f274adf120f6c3cdb20f3327f6c36ed3e0cdf37c9dfed20f6c3c66c3a5f309f15bfed5bfe0cdf37c9df120f6c3cf5f20f35e0001ffb3f1a4fa4f3106f13c 20))) (by decide +kernel)
def Zht : List Zh := Zk Ze 256 7 (unB 54 0x8b414100c0475205100403011d40081410a8047500205040d011d40081410280475205040301191d40081410043875002050403015a48101828200569002050403017e400814100c0559005040308016b403014100c0455c0f0504030115405c14100c0455 15)
def Zqa : List Nat := [1,2289,10371136,1747,4092,276,877,3949,11853888,1739,3047,2178]
set_option maxHeartbeats 0 in
lemma Zqb : Zc Zf Zht := capStepP Zqa (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 178 (unW 0x89f86f89fca11efe911ef89f0ca11ef00aaf059f022eafca11ef89f0ca11ef0aaf059f022eaf389f0ca11ef88f0aaf7c2df059f03c911efc911ef3eaf89fdcf65f89f0ca11ef00aaf0e059f02eafeaf221323f23f82f5e2df215faa11ef82f2aa11efeaf374adf89f23f6aa11ef34adf34adfba11ef23f23f20fb4cdf34adf0034adfba11ef82f0aa11ef20f3eaf74adf9a11ef2623f23f82f5e2dfcabdf2fcaa11ef82f2aa11ef9a11ef2eaf23f23f1023f023f6a11ef23f6a11ef23f8a11ef6a11ef03adf23f06a11ef7a11ef23f6a11ef19c3db82fdb82f0b30b663ed0b82f332e182f0b0e0001ff14f5a11ef1382f182f09f09f0b830b82f311 32))) (by decide +kernel)
def Zhu : List Zh := Zk Ze 256 7 (unB 57 0x2040318092b41028201930495a08100c209824ad00040a081c1256800204080e092b40010303910495a000814100c0579040a08060232bc800205040a01c4400102820180cda000814100c04fd040a200806027e8002060a08013f4001029781808ebd40814100c0475 15)
def Zqc : List Nat := [1,3964,262,2178,3047,12235392,877,2949508,2279,14032960,3949,2113]
set_option maxHeartbeats 0 in
lemma Zqd : Zc Zf Zhu := capStepP Zqc (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 212 (unW 0x47f1d0840001ff02223f82f282f8911ef9cdb8b0001ff2983df983df2023f00450001ff8911efda0001ffbbb10df23f78f61fec7dfac7df3bb1223f23f0645df62061f223f04cf4c29c0db9a0001ff2772223f83f23f645df4cf0d7df0d7df5cff811ef23f5b11ef2c7dff811ef29cdbf3207720d3fecf360001ff00d3fecf2a5f4b11efd811ef23f82f0811ef9c9c022a0001ff02023f23f5e9df47f263b11ef223f223fdcf47fe2cdff2f23f23f2b11ef88f47f62cdf01b11efe2cdf7c2df0023ff2f0b11ef23f23ffa11ef47f000baaf023f09f620f120f620f9cbdf47f9c4df663f2faaf3320f1386f20f120f47f9c03adf03adfc1f14f88f47f09f09f14f03adf320fce0001ffc1f314fb45df09f14f03adf342adf1120f89f0ea11ef47f21aaf12da11ef189f47f65ff911efe811ef 39))) (by decide +kernel)
def Zhv : List Zh := Zk Ze 256 7 (unB 55 0x2050403015c0940340a08060250e80814100c04a1d0103068380942c05040301092844083e06021250800810340424a110282050084942c04030801092844081410021250800814181d04ad001030403a095a002040d01092b440a0814021256881028200424ad 15)
def Zqe : List Nat := [2,12124548,812,2949508,3697,925760,1,3949,341,357,2214,36]
set_option maxHeartbeats 0 in
lemma Zqf : Zc Zf Zhv := capStepP Zqe (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 161 (unW 0x1dfcf85fe911ef6c147f29c2e911ef229cbdf9cbdf2237f247f47f15f6cfe811efab11ef681dfecffd0b9dfca9df5a9df0e661f1185feda0adf61f31f9a0df20f1c4dfd4f231df4c0db46f2d00001ff9b11ef120f85f20f297fee0001ff20fbfb20022656fc20001ff1fb39fbe0001ff015f83fde7df14f14f3c7dfa0adfed6bcfdf3c7df3f2ffb0da9df2ecf27fda9df7a0df28eaf0811ef27f4911ef85f61f226822da9df2248dfecf2c7df2248df27fda9df0811ef27f4911ef1c7df28b11ef85f561df8200800001ff00282f7b11ef5a9df8911ef0d4f2ef0001ff020e01d220001ff7b11ef8911efdafbe0001ff1f0001ffec7df83adfac7df3f2f 32))) (by decide +kernel)
def Zek : List Zh := Zk Ze 256 7 (unB 55 0x2062907010e09440a0c0ea01c128818201d4038250000102009104a002050401220940040810024412e808181c0488251080303809104a206120701220940040802304412800814100494250010204009284a20504080125094004081a02481288141028049025 15)
def Zlf : List Nat := [514,929920,11935808,877,3827,341,513,15347840,3949,967,3053,3832]
set_option maxHeartbeats 0 in
lemma Zlg : Zc Zf Zek := capStepP Zlf (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 113 (unW 0x83f3c20f0b63c1d0b0bd3f31f3c0bae0c90001ff20f20e0560001ff0a911ef0266e06c0e261f8e06c02227f61d06f6020fe8f0fcf20f0021d0e06c2029c3c95f3c003c03c00b4cdf3c0e06c5a0df261df0e8f3e7f3c3c83f003c03c5cfb4cdf3c5cf14f3c660001ff14f14feb0df0e0161df0021d1e06cc811ef00 16))) (by decide +kernel)
def Zel : List Zh := Zk Ze 256 7 (unB 56 0x8153c1c3825e80814181c382500093c201c3825e80818201c3825002c0810043825003c0810043825300814100438255c08141004382568081410043825081440100438250814bc1004382568081020043825084010200438250814104804382508dc181c043825 15)
def Zlh : List Nat := [513,11862404,10367104,2949508,10,3697,2243,357,967,3949,1739,1617]
set_option maxHeartbeats 0 in
lemma Zli : Zc Zf Zel := capStepP Zlh (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 122 (unW 0x22911efe6f28de4df4c0df202db11efdb11ef461df4c22e6f17f02cb11ef4911ef26232911efde4dfbb11ef9c7df22602a5f4911ef0790001ff0e20b2020de4df66c26c82f2debdfdebdf283f325cf20b25cfde4df960001ff282f229cd8f1e0c60001ff6c6c85f83f8d3f0e0d3f6c6c85f232f62e811ef20d4f6c85f09c2006cf4c2b1fbcfdfe811ef200200c0dffcf6c85f083f20fa5f1c4df 20))) (by decide +kernel)
def Zem : List Zh := Zk Ze 256 7 (unB 54 0x814100c05d825205040301c509400814100cc8252052f040332094008100c20c82520504030832094814100c1cc82520504030132097008140c049825b0204030126097c08100c04982500205040141094008102005042500205064b0e09400818212c3825 15)
def Zlj : List Nat := [812,1,967,2763,276,12202112,2949508,522,3964,11862404,3697,1739]
set_option maxHeartbeats 0 in
lemma Zlk : Zc Zf Zem := capStepP Zlj (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 146 (unW 0x1de911ef06c2df00b10df4c8911ef61ffc00b6fc0f5f04a0001ff060001ff16cfb10df6cf06db23f6cf10b3183f5cf335cf5a11ef197f1083f65f6cf01d6c2df79f0206cf6cfc90001ff06c2df0460001ff85f6cf510001ff0dcf6c2df0b31df676adf378fdcf6c2df5cf3e6f201e21e0724ce811ef85f4c85f85f850001ff0e29811ef0e2c811ef0c811ef724ce811ef85f85f2c7dffb11ef22defdfdefdf20c3f285c0df20defdf2eb11efeb11ef22661df4c2de01efde01ef1e2cc0df230de01ef02eb11ef22561df4c2 26))) (by decide +kernel)
def Zen : List Zh := Zk Ze 256 7 (unB 56 0x8103420046425081028200464250008180d2c602500093c0c1c6025e808180c1c60253008100c0460255c08100c0460256808100c0460250840100c04602508bc100c0460250008103404602500081028046025081410280460250810282004602508100c48046025 15)
def Zll : List Nat := [521,925760,3047,327,10367104,267268,877,3949,1617,2734,1884,3054]
set_option maxHeartbeats 0 in
lemma Zlm : Zc Zf Zen := capStepP Zll (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 143 (unW 0xb37fdcf21d0b3c7df99f0b37fdcf395f3c0b3c7df2ecfa90001ff28660001ff022eb11ef282f6911efecffaf28a83df660001ff0223f20f9df223f82f0c11efecffaf860001ff020f10001ff0a4f3c1daf0001ff006c6c0a4f5cf5cf806c6c1da4f3c3c2606f0a4f203c660001ff6c85f01d2a4f3c03c0e00b0e021d3e06c82f85f220e50001ff88f00b0e01a0001ff3c3c03c0e06c82fc90001ff1d3c23f0023f07b11ef023f005cf83adfa4f020c0df03c6c83adf 23))) (by decide +kernel)
def Zeo : List Zh := Zk Ze 256 7 (unB 54 0x81870481c04252040d120701094814100d7c042520403085f01094818341d7c042500204030152094814100c05b0252050403015d094814100c05402520403080150096c08100c046425245040301190940081034046425205040d01190948141028046425 15)
def Zln : List Nat := [276,10367104,929920,3697,1,11862404,812,1884,1877,2,2746,321]
set_option maxHeartbeats 0 in
lemma Zlo : Zc Zf Zeo := capStepP Zln (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 86 (unW 0xde01efdefdffcf79fe6ddf1c4dfdefdffcf59f78f95f0e6ddf65f15f3ce811ef3c3ce811efdefdf3bfdefdf1f9dfde9df1d22983df25e2df25e2df3c3c03c0026c82f223c3c03c3c1d085f05cf5cf85f1d1d63c3ce811ef660001ffec7df3c3c0dcf0de9df01c11ef2e085fa911ef560001ff221d85f017f3c501df7b11ef 16))) (by decide +kernel)
def Zep : List Zh := Zk Ze 256 7 (unB 57 0x27f0d07010940012786838084b9c0818341c042574040c1a0e02128251060d07010941168306838084a08dc18341c0425040a088e0e02128c02050a07010941029785038084a2c0810281c04251e0408140e021282060d400701094103069a038084a081834a41c0425 15)
def Zlp : List Nat := [521,4094,13508672,2949508,276,3697,925760,812,3949,514,3053,321]
set_option maxHeartbeats 0 in
lemma Zlq : Zc Zf Zep := capStepP Zlp (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 85 (unW 0x20b86285e2df29b11efd811ef85f0b9dffd0001ff2065f65f520001ff008d7df2d811ef82f7b11ef082f09f68d7df06fbd0001ff65f65f720001ff0209f6db009f1e0001ff1c4df109811ef78f650001ff7b11ef7b11ef19c15f083f78f6c7b11ef0d811ef47f7b11ef0360001ff083f77f78fe2adfd3f309f83f347f348df6fcfb1f047f8e0df1c4df82f 18))) (by decide +kernel)
def Zer : List Zh := Zk Ze 256 7 (unB 55 0x205040a12010944081a10240212ac08100cf004251028201a98084a002040d4201096e040c1a840212881410290804250010306c00084a002060d4b0109561808060e02128858100c1c0425d01030e038084a210061c0701097404081a0e0212884010341c0425 15)
def Zlr : List Nat := [521,4094,925760,3697,13508672,272,2949508,812,2,3949,3053,1884]
set_option maxHeartbeats 0 in
lemma Zls : Zc Zf Zer := capStepP Zlr (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 97 (unW 0x6d50001ffa40001fffcf6c7b11efe911ef278ffcf6c3c7df20fe911efde7df00be90001ff78fa4f20fca9dfaaf1083f78fa4f85f6c0d4f84e087b11efaaf2d65dfd811ef681df8083f78f7b11ef2628220fd811ef85f20f6a9df0ed0001ff0865f260001ff002d811ef7b11ef82f082f00b678fa4fca9df010730001ff83f78fa4f20f1c4df27f606fe6f20ffc006fc11df020f 19))) (by decide +kernel)
def Zes : List Zh := Zk Ze 256 7 (unB 55 0xc02050a08010956040814100212bc081028200425d010205040084a210040a08010940040842100212881410842004251028201998084a205040329010940160806240212803c100c4804255810201890084a2041f031201094004081a24021288141034480425 15)
def Zlt : List Nat := [521,4092,12202112,341,983,925760,10248256,2,3697,3949,812,1]
set_option maxHeartbeats 0 in
lemma Zlu : Zc Zf Zes := capStepP Zlt (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 81 (unW 0x6460001fffaf72f0760001ff309f33c3c32f65fbcfdf397f03c56f095f56f4e010db608fc09cbdf2c20001ff3d0001fffcf0b37f25e2df3c229cbdf09f33fcf0b37f25e2df3c129cfcffc630001ffac0001ff24f3cfcff20df740001ffdd0001ff0fcf7fcf037f0c0df01d2a911ef98f2fcf 15))) (by decide +kernel)
def Zet : List Zh := Zk Ze 256 7 (unB 55 0xc021f0308010940040838100212800810802004251028210040084a002042a0801095804081a100212dc081034200425d010206840084a210040d080109445e081a1002128008111c2004251028223840084a002044d080109440a089a10021280300828200425 15)
def Zlv : List Nat := [521,925760,4092,12202112,3047,341,2991108,292,2,1619,3949,1739]
set_option maxHeartbeats 0 in
lemma Zlw : Zc Zf Zet := capStepP Zlv (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 103 (unW 0xd30001ff29c0001ffa4f6c6c94f02f30001ff4e06c6c1017adf88f0bb0001ff3c03c6c13c094f023c03c6c13c0fc2840001ff9b0001ffdefdf6c6c2d8f8d3f6c6c0cc265f220cc6c002ccfa5f101a911effd162fa911efb811efa911ef0d20001ff19cbdfa83df013ca4fa4f03c6c13c0a4f88fdb2e0001ff33c99f33c6c5f0001ff13c 17))) (by decide +kernel)
def Zeu : List Zh := Zk Ze 256 7 (unB 56 0x81410289c04250814100d0004250814100cd004250008100d2004250009180c2004250008c00c2004252c30100c200425008c100c20042500ec100c2004258c08100c200425e808100c2004258c14100c200425ec14100c2004250858100c2004250a70100c200425 15)
def Zlx : List Nat := [521,12202112,11862404,357,3697,12124548,2,2698,983,1,1739,341]
set_option maxHeartbeats 0 in
lemma Zly : Zc Zf Zeu := capStepP Zlx (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 124 (unW 0x59f3c0d3f6c81659f83f83f6c6c259f603cfcf6c6c2a0001ff13c3c83f3c78f5cf09f23c5cf5e9df13c3c313c3c83f3c5cf23c5cf6c13c326911ef6911ef2911ef6911ef1911ef3f50001fff2f26911ef8d7df8d7df1911ef0911ef26911ef2099f37fdbb20001ffde7df006d0001ffc20001ff4e06c6c4c015adf09f010e83f3c11ef83f02c11ef83f6c100283f7d0001ffc90001ff6c3c3c259f510001ffec7dff811efbcfdfac7df1e0631df083f6c3c3c 23))) (by decide +kernel)
def Zev : List Zh := Zk Ze 256 7 (unB 57 0xb0205040a010946010282050084b5c0814102804251e040a08140212970205040a01094d010282050084a08781410280425053a0a08140212820510040a010941029782050084a081411dc280425040a088e1402128000020421010940010282108084a000810349c0425 15)
def Zlz : List Nat := [9,4092,925760,14032960,341,3829,812,15347840,514,1617,2763,794]
set_option maxHeartbeats 0 in
lemma ZlA : Zc Zf Zev := capStepP Zlz (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 89 (unW 0x70001ff49f056f6c3c56f72f3c006c6c3c56f63f80f765df06c6cfb0070001ff49f370001ff6c83f83f680f006c6c3ce8f2c0001ff65f730001ff0e0270001ffd8fe90001ff6c03c0ccf3c0e03c0540001fffd9e09c0001ff20f530001ff00a911ef0e0fc73f32f3e06ca20dfecf02fe0df0d3f012e04c11ef1a911ef00 16))) (by decide +kernel)
def Zew : List Zh := Zk Ze 256 7 (unB 55 0x1a02040d010940043c081a0212b0081410340425b810282068084ba0205040d0109400420081a0212881440103404250011782068084a2052f040d010940040a088e0212800814113404251029782268084a00c02050a010940160408140212803c0810280425 15)
def ZlB : List Nat := [521,4092,925760,3829,341,15347840,812,2,2990468,3821,1619,2661]
set_option maxHeartbeats 0 in
lemma ZlC : Zc Zf Zew := capStepP ZlB (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 157 (unW 0xea0001ff070f20df0b0001ff065f65f1d37f4af06f610001ff9b11ef260e027f04c11ef4c11ef024c11ef76adf246fda0001ff00c50001ff6c6c273f806c6ccc265f2ca0001ff0f20df700b0001ff37f01d120001ff20f20f298f20f20f26c63f270001ffec0001ff4e0db9c0e01681df6cfda11ef76adf020240001ff6cf9c9b0001ff2e0f90001ff631f620001ff1109ceb0001ff09cbdf0e0a83df00a4fa4f06c6ca20df6c00e40001ffa4f6cf56fdbdb390001ff88f6a90001ff099f7a0001ffc3f0e6c510001ff72f6c0db63fe6f079f0ec0001ff1d5e2df430001ff6c3cf6c72f83fdb8d0001ff3f2f5e2df430001ff3c14fef0df14f1 32))) (by decide +kernel)
def Zex : List Zh := Zk Ze 256 7 (unB 55 0xb02041f0301095e04083e060212e808107c0c0425108020f818084a00b02041c010940000408380212800814107004256010282100084a002050420010940040a08540212802c08103404250060102068084a06d02040d0109401e04081a0212805c0810340425 15)
def ZlD : List Nat := [521,4092,15347840,11862404,3829,2,9723968,357,2178,1617,812,276]
set_option maxHeartbeats 0 in
lemma ZlE : Zc Zf Zex := capStepP ZlD (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 137 (unW 0x2070001ffcc0001ff0540001ffa4f239f283fbc0001ff930001ffa4f13c3c8c0001ff440001ff65fa4f06f82ff5f3c0001ff24f3c540001ffa4f205b0001ffc40001ff02e2be06200a911ef1e02fd7e023c62f60080f560001ff3c3c088f3c1e03c001a0001ff23c3c03c1e03c00220ea0001ff61f02e20b11ef2e0650001ff1e034adf005f0001ff2600001fffda911ef0e04a4df6c11ef5c11ef0e0de4df072f20dfed20ea0001ff20450001ff0220221000b11ef3e034adf0f11df28d811efa911ef 25))) (by decide +kernel)
def Zey : List Zh := Zk Ze 256 7 (unB 54 0x81458100c04252053704030109402c40100c042500f10040301096c0840100c04252054c040301096c08bc100c04252054604030109481670100c042520596040301094814c0100c0425b0204580301096c0810e40c042500c021f0301097008147c0c0425 15)
def ZlF : List Nat := [521,15347840,4092,983,11862404,812,2,929920,1,3829,841,357]
set_option maxHeartbeats 0 in
lemma ZlG : Zc Zf Zey := capStepP ZlF (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 108 (unW 0xe90001ff0606c80060001ff78f6c59f0c0001ff9cbdf2626c3c26c274adf59f39cbdf09fe40001ff214f3c26c114f17f6c3cea0001ff0e0350001ff6c39f9c3c1b0001ff09b0001ffb20001ffb45df6a9df3c03c49ffbf0d60001ff6c85f3c065f3c23c2fbf6c3c03c0e0dbf97fb10dffdc10001ff06cf6cf239f9c0001ff0682f82f082f0a83df0a8bdfac0001ff2e01ca0df3c4c2bb0001ff05f0df6c6c 20))) (by decide +kernel)
def Zez : List Zh := Zk Ze 256 7 (unB 57 0xb0c050403010940118282018084a303c14100c042500760a08060212e602050403010951810282018084aec0814100c0425ce040a08060212d90205040301095d010282018084a08b814100c042504a20a08060212822d050403010946010b02018084a000858100c0425 15)
def ZlH : List Nat := [521,11862404,15347840,4092,983,2,925760,1,292,3829,841,2698]
set_option maxHeartbeats 0 in
lemma ZlI : Zc Zf Zez := capStepP ZlH (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 130 (unW 0x72fe7f3bf940001ff6c63f68e06c6c4c6c0b1fede7f3bfb40001ff6c73f83f83f009f83f1e083f006c6c4c6c24f1a0001ff00c0001ff020001ff1224f97f17f006c6c283fe90001ff83f78f06c6c83f8d3f78f4bfec7df83cf5f0cf006c6c3c3c20c0001ff65f65f77f510001ff02ab11efe6f3c24f4af0d8f3cf6c6cf883f83fd3f178f6d3f6c6cf203c68f6c6c000a0001ff0f40001ff001a0001ff3c3c03c0faf02b0001ff3c1dc90001ffaf0001ff3c24f 23))) (by decide +kernel)
def ZeA : List Zh := Zk Ze 256 7 (unB 54 0x8c100c042500c0f04030109402c5c100c042500f1704030109402c68100c042500f1a040301096c3008100c04250230204030109703c08100c0425b17020403010940d808100c0425b1a02040301097c6808100c04250028104030109400914100c0425 15)
def ZlJ : List Nat := [521,11862404,15347840,2998660,357,3829,4092,2,1,1617,2149,812]
set_option maxHeartbeats 0 in
lemma ZlK : Zc Zf ZeA := capStepP ZlJ (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 163 (unW 0xce0f31df20f220001ff004c1e083f83f1de7df10b11ef397f3ed3316c37f14f1ed83f883f99f80b11efedd3f37f837fd3ff30001ffd3f37fd3f86c86c1883f183fd3f10b11ef35bf5bf35bf5bf337fb48df36c11259f2c0001ff59f259f637f65f0e259f159f1650001ff65f259f120e00cf150001ff6c6cae020fa31df20f20f700001ff4c83f83f0cfe40001ff6c14f83f1d3f0d3f6c6c0fb0001ff020de4df250001ff27c11ef26c26c2fa0001ff65f23c65f1159f0b11ef83f0059f14f3c14f6c114f237f37f0020cf0df2237f6c2 27))) (by decide +kernel)
def ZeB : List Zh := Zk Ze 256 7 (unB 56 0x814100c046d081458100c046d0008100c20046d0814100c20046d0858100c20046d0814100c1c046d003c180c1c046d3c58180c1c046d8c180c201c046d0818e0201c046d0818201c04386d300814bc0c0425000815180c0425000814c00c0425002c30100c0425 15)
def ZlL : List Nat := [1,925760,3047,2,12202112,3949,4094,6053952,321,812,1617,3053]
set_option maxHeartbeats 0 in
lemma ZlM : Zc Zf ZeB := capStepP ZlL (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 125 (unW 0xfc632f4c11ef9cbdf9c4dffc72f37f6541dffa0df124f61f32f17f9cbdf397f114c11ef9c4df37f31e1db79f63fdb17fc3f24fdbe60001ff4c11efb3f19c4df149fb3f137fb3f73f06f1e1b3f68fb1f1b3ffd61f32fdb3b911ef3c0cf2d65df0390001ff8b0001ffd20001ff1123c3c63f3cfbf2f20dfd60001ff3c1e26911ef6911ef06911ef49f20fa0001ff65f6911ef32f22c3ff00001fff20df1e26cf6cf2095f031f88ffc0bc90001ff0be6f2b0001ffed37f5e2df32f900001ff3c9c241dfed 25))) (by decide +kernel)
def ZeC : List Zh := Zk Ze 256 7 (unB 54 0x1821a01c043900205100401228008401020048a00205041201228008401004608a0000c02050125802c081410049600f0205040125800814401004960020504030183400814100c0609002050403015b4008182820056d205040301195b700814100c046d 15)
def ZlN : List Nat := [1,2291,3697,12235392,2243,327,321,812,6053952,3966,3949,967]
set_option maxHeartbeats 0 in
lemma ZlO : Zc Zf ZeC := capStepP ZlN (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 149 (unW 0x206f106f86f286f23f23f06f23f2a5f64adf174adf06f1123fb4ddf06f09f09fde4dfecf66811ef86f06811ef9c11ef86f03e0001ff6811ef0fcf6811ef4e9df74adf0920001ff33c4b0df23ff51df023f099f082fb4cdfb45df0000001ff3b0df6811ef86f23ff51df23f0dcf0b50001ff2b0df6811ef14f14f23f323f0dcf78f3c6811ef86f30b45df3c2df082fb45df0082fd3f0e911ef82fd3f2b45df3c2df082fb45df0082f00e911ef82f12109c4df015f0082f006811ef13014f88f14f82ffc03b45df03adf082f6811ef8c11ef1b45df1ddcf16811ef4c11ef72fd65dffcf41df 29))) (by decide +kernel)
def ZeD : List Zh := Zk Ze 256 7 (unB 47 0x210040d011898040a1402310840102804625860281809342054907014156180a08021d08b41410043a1028b0200874f022c04010e840a6e08021d2c084010043a102821a008742053d07010e5e2c0c0e021d50f4201c0439 15)
def ZlP : List Nat := [2,3053,1,13250688,1877,2279,2243,11853888,1739,3047,357,1859648]
set_option maxHeartbeats 0 in
lemma ZlQ : Zc Zf ZeD := capStepP ZlP (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 108 (unW 0x4e9df74adf020f20f700001ffbd0df89f689df82f7c2df38f7c2df471df042adf4e9df7c2df74adf020f550001ff010001ff0d0df99f689dff51df2defdfa911ef1c7df820b2d811efd3f2d3f2d811efd3f27f4c550001ff510001ffac0df0fd99f82ff51df3c189df0400001ff260001ff361df038f020f03c38f70adf20f83f6a11ef87f038f020f3c70adf20f3c189df00e1a5f10b2a5f11de4df2e80df441dfde7df3de8df3c3c82f2a5f1182f147fdebdf09f 23))) (by decide +kernel)
def ZeE : List Zh := Zk Ze 256 7 (unB 55 0x205160a0701809c0c06100e028050f470201c05a0301844f0380a00603089e0701400a0c06d00e028814180d281c050028301a50380b40603084a0701400c0610940e0294180d28481c0500108020180a9400c02050a011980042c080602310008dc100c0462 15)
def ZlR : List Nat := [2,11853888,3047,1,2014,10105220,3949,2194,11862404,1617,2178,3019]
set_option maxHeartbeats 0 in
lemma ZlS : Zc Zf ZeE := capStepP ZlR (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 114 (unW 0x6cb10001ff060001ffeafd4f020fd3f89f3e65df12206f2a5f0b94f47f47fa5f0ba5f1cabdf1a5f82f5e2dfa5f65f25e9df47f65f21206f265f25bf15bf47f06f6215bf2d3f68f7df2d3f1d3f06f628d3f247f21206f2d3f961dfe6ddf6c6c189df5e9df74adf5e9df20f20f460df6c3cac11ef6c89f20fe65df5e9df20f6c740001ff0eeaf82f189df4e9dff71df120f20f6a11ef6a11ef0eeaf189df4e9df15adf020f20f 21))) (by decide +kernel)
def ZeF : List Zh := Zk Ze 256 7 (unB 53 0xb041f03120180102820e0900c02c14102848060040a0842240300204436112018058b02018380c06814f40c1c0500af80c060e02a054e06030701402a703018380b53840180c1c050040a7a380e02802053d0d07014078b031c0380c02c3014281c06 15)
def ZlT : List Nat := [521,327,3047,13250688,4094,3949,357,10105220,522,1617,11853888,2247]
set_option maxHeartbeats 0 in
lemma ZlU : Zc Zf ZeF := capStepP ZlT (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 130 (unW 0xa30df89f20f23f42adfb3fa4f6c6e0df20f930df5e0df23f23f59f371df6c4e0df99fd61df6c020f830df260001ff20f20f960001ff37f20fa4f11d3f0b1df94f8b3df210b1df65f65f0b5e9df65fa4fa4f206f15bfca3df247f5bf06f62165f5bfa4fa4f2d3fecf6a4f06f1d3fca3df2d3f06f62865fd3fa4fa4f2d3fecfb71dfa4f11a5f94fcabdf1ecfecf1a5fe84df0b5e9df65f211a5f94fecfecf1a5fe84df0b5e9df65f2f80df350001ff20f20f89f571df250001ff200001ff3e0df0761df37f99f99f099df 26))) (by decide +kernel)
def ZeG : List Zh := Zk Ze 256 7 (unB 48 0x8141034d00608141028d0060814102920062c58100c20068c58100c2006085810342006085810e020062c30142820063008148420062c14100ccc068c14100ccc0608141034cc0608141034a40610180c21a0058c14100c4806 15)
def ZlV : List Nat := [521,4092,2,3697,13250688,2226,2178,11853888,3047,3053,6053952,1]
set_option maxHeartbeats 0 in
lemma ZlW : Zc Zf ZeG := capStepP ZlV (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 67 (unW 0x620f47f20f3c20f99f47f20f3ee0df0b5e9df27f78fd30dfd41df0b680df6b3f0450001ffda0001ff0550001ff571df0550001ff760dfde0df27f660dfce0df27fe61dfb30df6e0001ffb10001ff6608e0df0314f86f06fc61df2106fca3df06f27f14f114f06f86f14f274adf06f65fd10001ff7e0df 15))) (by decide +kernel)
def ZeH : List Zh := Zk Ze 256 7 (unB 46 0x9141410280620516040a01bc08b010280620595040a018814dc102806b0210040a01ac1440102806f0510040a018814127c2806b0205045501803008148406b0205042101bc081410840620510042101881410350006 15)
def ZlX : List Nat := [1884,9,514,3829,2243,5529664,2291,2247,10104960,11821120,1619,341]
set_option maxHeartbeats 0 in
lemma ZlY : Zc Zf ZeH := capStepP ZlX (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 78 (unW 0x720001ff60b37f99f0dcfd20001ffd50001ff7f0001ff089f320f03c6c20f89faf0df0320f083f87f0320f65f3c20f040df600001ff371dfdcf910001ff8f0df3dcf3ce2cdf3e6ddff30df700001ff071dfdcf9c960df6600001ff20ff61df20f0e6ddf99f82f0e30df500001fff61dfdcfd10001ff500001ff1df0001ffdcf400001ffdf0001ffe6ddf0f0df20f59f20fecf65f 19))) (by decide +kernel)
def ZeI : List Zh := Zk Ze 256 7 (unB 49 0xc0f050a01858601028500c303c0814280600045c0a14030c0205160a01860102880500c08b81440280600040a9814030b0c05040a0185ab82820500c2c5c141028066c040a081403540205040a01811682820500c0b1814102806 15)
def ZlZ : List Nat := [9,3964,2734,3829,514,5529664,2178,841,10104960,1617,341,2149]
set_option maxHeartbeats 0 in
lemma Zma : Zc Zf ZeI := capStepP ZlZ (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 101 (unW 0xc50001ff36700001fffda10001ff03ed14f88fe61df3c9df3650001fff60dfb01df689df0c50001ff800001ffbe0001ff14f14f810001ff33c410001ff059f32f88fd61df59f3c60df730001ffd50001ff89f271df00d40001ff3c689df910001ff3c86f3c820001ffd51df30b00b88f03c9df0a50001ffa60df110001ff6811ef0171df99f340df101df6811ef0b086feda0adf240df5e0001ff6811ef087f99fede10001ff900001ff6811ef074adf471df0ae0001ff5cf6811ef14f14f33c6811ef99f33c6811ef3 26))) (by decide +kernel)
def ZeJ : List Zh := Zk Ze 256 7 (unB 46 0x8144010800622d05042a0188144010a8062051004a001ac3014103406c0f05040d0188b81410340625105040d0188b41410340620516040d018814dc103406b0210040d0188784010340620516043801802c30142806 15)
def Zmb : List Nat := [9,3964,4077,514,5529664,983,2698,2224,13250688,3829,11821120,321]
set_option maxHeartbeats 0 in
lemma Zmc : Zc Zf ZeJ := capStepP Zmb (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 74 (unW 0x3c86f3c3c86f3c86f450001ff670dfa20001ff063f99f82f0bf61df060001ff590dfa20001ff063fde7df82f0be61df300001ff030001ff59fd65df01d0001ff659fd3fd3f78fd3f6940001ff4cffd0001ff00fc87f078fbc11efca11ef0e89f640001ffa50001ff671df09c550001ff6170dffd710001ff27f027fdb99f699fe0cdf77f3c9df7c2df7c9dff51df 18))) (by decide +kernel)
def ZeK : List Zh := Zk Ze 256 7 (unB 48 0xd80840100c068c1440100c0608165c100c062c3015600c062c30147c0c06303c147c0c0608b8147c0c062c40107c0c062c30141070062c08401070060814401070062c30141080062c08141080063c0814108006081458108006 15)
def Zmd : List Nat := [521,3964,983,2,3821,9723968,2084,2243,10104960,3829,6053952,513]
set_option maxHeartbeats 0 in
lemma Zme : Zc Zf ZeK := capStepP Zmd (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 68 (unW 0x9a11ef20f880df686f20f550001ffe51df00150001fff70df140001ff0b99f071df350001ffc70df140001fff61df460001ff790df140001ffe61df1a0df140001ff42adf89f20fd61df642adfb3f86f350001ffa70df230001ff0c3f99f0b6c0001ffbc11efa21df86f20f350001ff970df030001ff0971df99fedb40df821df86f0690df614f14f78f450001ff4cf971df020f0 19))) (by decide +kernel)
def ZeL : List Zh := Zk Ze 256 7 (unB 48 0x2c8c14100c068c3c14100c062cec14100c0630d814100c062d6414100c062cb814100c06002c58100c062c3058100c06003c58100c062c0858100c062c1458100c068c1458100c063c1458100c06081660100c06 14)
def Zmf : List Nat := [1,3964,983,2,3821,10104960,357,2243,11821120,2198,321,2633]
set_option maxHeartbeats 0 in
lemma Zmg : Zc Zf ZeL := capStepP Zmf (by decide +kernel) Zq (Zj 51 333 0 (Zb Zg 89 (unW 0xd40001ffc80df041dfb3f039fa90dfe31df1187f78f850df6a11efd31df87f0560001ffc90dfd30001ff0e6f99f82f82f471df750dfaa11efb31df082f430001ff2a0df640001ffb3f42adf371df73f550dfb1fa50001fffd94f31fe7f37f361df450001ff080df160001ff82fb1f271df890df132fe50001ffb3f14f09f94f571df337f3350df6c851df765df82f250df160001fff50001ff871df980df160001ff651dfb3f0990df160001ffe50001ffb3f2c0001ff6c4cfc51df00 24))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZvD : List Zh := (((((Zhm ++ Zhn) ++ (Zho ++ Zhp)) ++ ((Zhq ++ Zhr) ++ (Zhs ++ (Zht ++ Zhu)))) ++ (((Zhv ++ Zek) ++ (Zel ++ Zem)) ++ ((Zen ++ Zeo) ++ (Zep ++ (Zer ++ Zes))))) ++ ((((Zet ++ Zeu) ++ (Zev ++ Zew)) ++ ((Zex ++ Zey) ++ (Zez ++ (ZeA ++ ZeB)))) ++ (((ZeC ++ ZeD) ++ (ZeE ++ (ZeF ++ ZeG))) ++ ((ZeH ++ ZeI) ++ (ZeJ ++ (ZeK ++ ZeL))))))
set_option maxRecDepth 16384 in
lemma Zp : Zc Zf ZvD := (Za (Za (Za (Za (Za ZpN ZpP) (Za ZpR ZpT)) (Za (Za ZpV ZpX) (Za ZpZ (Za Zqb Zqd)))) (Za (Za (Za Zqf Zlg) (Za Zli Zlk)) (Za (Za Zlm Zlo) (Za Zlq (Za Zls Zlu))))) (Za (Za (Za (Za Zlw Zly) (Za ZlA ZlC)) (Za (Za ZlE ZlG) (Za ZlI (Za ZlK ZlM)))) (Za (Za (Za ZlO ZlQ) (Za ZlS (Za ZlU ZlW))) (Za (Za ZlY Zma) (Za Zmc (Za Zme Zmg))))))
def Zhw : List Zh := Zk Ze 256 8 (unB 63 0x2060d08070113680c06106a0e022680180c20d41c044d102830189038089a005060312070113680c0610240e022680180c20481c044d102830183808c89a002050607010e1340280c100e021c26800818201c04384d0010203018400b4a00205060307016940280c06100e02d28008180c201c05a5 15)
def Zqg : List Nat := [1,11862404,3697,357,2949508,12235392,3949,967,4094,2084,2226,2]
set_option maxHeartbeats 0 in
lemma Zqh : Zc Zf Zhw := capStepP Zqg (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 284 (unW 0x293f10ff0f8a21ef0e282c2fbb243f240f1133f33f15b1b21b1bf0f2b9df162f0f210f10f2b9df2112f0fbb40f10821ef17d1b0f1df127d7df0f1c8a21ef1ce3fe30df1ee1dff0f2f0f1c21c10f10fe3f1d30df288f0f1c2bb1b0e127dfc61f27d7df0f2d9df162f0f210f10fe3f2112f0fbb40f10821ef17d1bbe1df127d7d1cdbb9f43f1c1a9f221c8430df282bb221c225f21c21bdb221b1b233f33f0e23b22bb0e225f27d1df220e1b233f33f2293f22822bb0e225f240f110e1b233f33f2e0f22c10f30f330f2ce0f115f22bb30f2c27da9f21e125b1b21be0f21c10f21ce0f215f2330fbb1c230f7da9f25b1b1e1221b10fe0f2e0f230f2bb230f7d9d1e125b1b221b293f10fe0f2e0f230f1bb230f7da9f240f0e15b1b221b 36))) (by decide +kernel)
def Zhx : List Zh := Zk Ze 256 8 (unB 63 0x1a0506030701136e040a0c060e0226e80814180c1c044d102880301838089a00510060307011340040a0c380e022680081418341c044d00a1e8184038089a00c060308070113418e0c06100e0226805c180c201c044d00d030184038089a01006030807011340280c38100e022680081870201c044d 15)
def Zqi : List Nat := [521,11862404,3697,4094,292,10105220,12234880,3949,967,2,2226,2669]
set_option maxHeartbeats 0 in
lemma Zqj : Zc Zf Zhx := capStepP Zqi (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 306 (unW 0x221c10f21c8f40df288d50f1cebeb238f2adf1df0e27d7d11c1c6d6eb1b5b11c1c650feba11c1cb40dfeb5bbf1df121cbecdf210f1c18a40df28f7f8d1cebeb25b1ba69f1df20e127d7d221c10f21c8540df288d1c225b1b22d0e21b1b221c10f1c8ec440df288d43f1c225b1b2ad2233f33f21b1b0821ef210f0821efa1821ef8d50febeb240f10821ef1e1a1a112210f3b63b1eded3b3b8debeb3b3b11b34f11821ef3b5b1ba3b1b66f10f12128d50febeb240f10821ef138f1a7d7d3b93f10f6d730df118ed118debeb8181b40f1aa21ef15b1ba81b66f193f10f12828d50febeb2d82df1e721ef238f2a7d7d293f10f93f112d6adfbecdf1deadf2feadf18d93febeb2f7f61240f10821ef15b1ba7d7d10f223b28d222f1df0e25b1b21b1b293f10f22828d2240f0e15b1b21b1b 38))) (by decide +kernel)
def Zhy : List Zh := Zk Ze 256 8 (unB 63 0x1406030833070111680c06106a0e0222d0180c20481c0445102030184008c88a0020603080126114004080c10021c22805018201c043845001030403808708b4060308070124114016040a0806022680000814100c044d001028201840089a00205040307011340040a7a060e0226805c14180c1c044d 15)
def Zqk : List Nat := [1,3047,2149,3053,11853888,10371296,4094,1617,2291,10367104,276,812]
set_option maxHeartbeats 0 in
lemma Zql : Zc Zf Zhy := capStepP Zqk (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 346 (unW 0x3b67f067f5b035ff0f67f67f5b035ff0fac11ef67f5b035f9cfd12c5b35f02c76cdf2c35bdb03a8f000bf664df00ec100bf9c0070f1035f335b341f1b3002c35b70f06031e016f0ec82ddfe6f002ca8f0335f35f35b333b5bac8df067f0067f70f0e0d6adf0ec0082ddfbd67fa8f0035f35f3b5b0e3b034f35bb5f0ac11ef000bf70f0e00bf0ec0082ddf34fa8f0035f15b0e3ec67fece53df3b67f035ff0f8a21ef225c5c79fe8f5c2db2fbbba7f256f228dec0e25c22f0fa9cf5ffcb1f625cdbedbbfba7f2dbfbed97ffb8d262ec2262560001fffbfcfca25c72f2fbed0e2deadf1265c5c6bb51ddf2db29cdb225c65c2fb8d16f1e215c22f0fa8b5fb5fdb8bba7f8575df960001fffcd40df8828ed88decea3df8288a1882f0fa1b5fb5f1a2bba7f2575df15cc2f0e5c15c8decea3df50f25cdf1df1240f1a1e15c15c1224bf18b5fb5fedbba7f8575dff0f80cfed888decea3df0e8a0e188 44))) (by decide +kernel)
def Zhz : List Zh := Zk Ze 256 8 (unB 63 0x20406200801114018040c141002228000081828200445001020305040088a0020603083c011140280c06114202228008180c22840445001028201838088a0147d030807011140160c06100e0222803c180c201c044500a031004038088a00206200807011140040c14100e0222d0180f20201c0445 15)
def Zqm : List Nat := [521,2149,10371296,3047,4094,6053952,2746,3053,1617,12235392,2734,3949]
set_option maxHeartbeats 0 in
lemma Zqn : Zc Zf Zhz := capStepP Zqm (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 327 (unW 0x2cf3f80f0016f35b0fc0302c0bb11f00e35bc1f2cf3f0bf35b5b335be6fc1f3032c311f11f0335b80f80f2c0f3f80f000bf0668f5b372f80fb1f80f0f2f0031f2c0e068f003bb11f0062fc1fd4ff2f5b33033002cf3f16f35b30e6f03002c0bb11f00e35b02c76cdf0bf15bb5f0ca21efa8f11e4f0112cebeb0ec1bb11f0115b3f3fbdd6adf3b5bc1f0c1f03bebeb3bf6ff6f3b03b3b5b3b34ff3f0bf35bc1f1101ebeb3f6ff6f3383dfba21ef0135b65b10f3f015f003031e0ebeb0e0bb11f05b1330821ef0f3fbdd6adf15b5b1e150febeb3b10821ef0e15b13b3bf3f3bd6adfed3bed3b3bebeb3b3b111e3b34ff3f0bfed1311ebeb3101133f3fbdd6adf3b5b5e03b3b5b3b034ff3f0bf35b4e0bb11f0115b3034ff3f0bf35b7a0001ff033002c00bf003034f0e0bb11f0115b313b05bebf6f8721ef3b 40))) (by decide +kernel)
def ZhA : List Zh := Zk Ze 256 8 (unB 62 0x810180c2005810020506030701604050180c201c0581002060807010e604050180c201c06890020603080701a240300814100c0445000020504030111400814100c200445002047d030801114009d0180c20044500f0406030801117c0810180c200445c023906030801114008e4180c200445 15)
def Zqo : List Nat := [1,2149,3957,10371296,4094,10371136,3053,2226,11853888,967,2734,1739]
set_option maxHeartbeats 0 in
lemma Zqp : Zc Zf ZhA := capStepP Zqo (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 372 (unW 0x30f210f30f330fbb70f115f216d30f22e16d176fbb70fb5fb5f293f10f2975df93f30f177f2193f30f2b3df93f230f2e193f6d176f10f67fbb70f67f267f6d30f267f30f167f230f1e16d11a3f2bb70f93f293f30f240f1121130f25f70f6d30f140f140f1176f76f16d25f8d67f8df7f6821ef1ac8df267f6d3b5c5c8d267f5c5c8d7821ef67f25c7821ef0e126821ef5ca3f22b3df2b3df8d25f8d59cdf8df7f6821ef1ea3df22b3df6d15c5c8d22b3df5c5c8d7821ef2b3df25c7821ef0e16821ef5c76f35b5bd4fb1fdbdb3630f3fdb39f380f00e305b3376ffcfddb3db03fc0f3f4c04cdb006e8f80f00db0db0600260001ff0e05bf5f3390001ff380f4c0076f361e4fdb0f3ffc4bf380fdb49f0e3b5f0ca21ef4c4a8df06d33030110e376f0e10f3f61f3115b15b5b16d350f3f721eff721ef040f35f1e135f5b35f5b135f31c1ff3f860001ff0e15b12a0001ffc1f16d56f133040f35f17bf7bf130f30f5b5c1edf3f6d860001ff3ed13bfed36d330135f35f133bb16bf6d960001fff0ffd35f05b635f006bf16bf5b1e6f016d1000b0001ff40f35f115b5c 52))) (by decide +kernel)
def ZhB : List Zh := Zk Ze 256 8 (unB 60 0x8101828201c0455000180ca41c0455014180c481c0455810180c200498558180c201c04985500810182004385500814181c04385505018201c04385505c18201c0438551a818201c04385581018201c0438559e018201c04385501820481c04385581822101c04385500818201c38568d 15)
def Zqq : List Nat := [1,2949508,357,12234880,1747,11862404,2291,2,3949,3047,2604,1739]
set_option maxHeartbeats 0 in
lemma Zqr : Zc Zf ZhB := capStepP Zqq (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 265 (unW 0x39c32c6d50f50f1b1b1161f1e172f0e16d0e1f6f340fb3f664df156f150f1150f7e15b15b150f1f0f2f0f93f293f10f1b80df216d150ff0ff6f93f664df2b4edfbb50f1b0e1c7f117d7d50f331f3a3df316f630fc721ef93f33a3df340f62f230fc721ef322db0e2bb2216f225f61f21b21b1b233f2293f8580df282bb2293f225f293f6d21bdb211b1b233f12322bb20bf2225fbd6d17d1df210e1b233f340fdb118311bb340f0e125f0e6d111b11b11b66f182ddf193f1212bb1bb240f1125fbd6d117d7d1c9f3832c22280df6d1b1b25f225f2b5df33f0e211240f1f0f1bb1f0f25f6d11b6d1df117d7d1c9f25f40f14a5dfc721ef2121225f6d2e19c12214d0001ff121 33))) (by decide +kernel)
def ZhC : List Zh := Zk Ze 256 8 (unB 62 0x3c0810182820045500204060a0801154010180c204804550020603089a0115400814100c1c045501705060307011541a814180c1c045500510060307011540081418341c045500c0603080701154264180c201c045502c06030807011540081870201c0455002060d0807011540081828201c0455 15)
def Zqs : List Nat := [521,12234880,357,3957,11862404,10105220,4094,276,2,2291,1747,3949]
set_option maxHeartbeats 0 in
lemma Zqt : Zc Zf ZhC := capStepP Zqs (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 393 (unW 0x30ff5f2c31f30f2c1bfc56f3fb2cf2f2cbd330fecfcfb95fb0ddfbb41f16f46f43f330f1b30f2cfb2c5b1ba1b32cbd117f21becdf3490df2110f16febeb2f7fbb7d2c12c5b1ba502df117d210fbd12a7f32ec50f50fbb50f61f1243f7b8df9b9df140f140f626df13721ef27b8dfc721ef7b8df13ec1ec10f34f8d60001ff15f0e122c1ec11bbebeb82115b1b34f11b11b1b11b0e1ed10f6da7f8bdec1ec6ed11bb43febeb8111b5b1ba1e11b66f2110fbda7f2bd1ecdb2150f50fbb43febeb238f1a0e17d7d2becdf210fbd11990df21f7fbbebeb25b1bacf1df2e17d7d2210fbd8ec790df28bb43f225b1b1ad2133f1b1b10f3bd0e1eda7f31ec1ecbb0bfebeb343f111b34f134f5b1ba11b66f210fbdbd12a7f12ec50f50fbb50f270001ff1243f5d01ef9b9df140f140f82edf1a0e7d110f0ebd1212ca21efbecdf131f211bb2ebeb2f7f3e15b1ba7d7d210fbd12a7f12ecbb243f140f140f5b1b11b1b210fbd12212ecbb243f140f140f33f5b1b11b1bfbf2f34fbd1fbb0ddfe8f11fbfb30fecbbfc0001ff43f41f140f140f5b1ba30f1b30f1b 51))) (by decide +kernel)
def ZhD : List Zh := Zk Ze 256 8 (unB 62 0x8180c201c05f90020506030701564008180c201c055903b04060308016b400810180c2005ad00004060308016b4000180c201c05ad00f02050403011540000814100c0455002050403080115403010180c200455c0f040603080115405c10180c20045506a040603080115700810180c200455 15)
def Zqu : List Nat := [521,12234880,2149,3053,3957,1739,1595680,4094,2,2226,6053952,1747]
set_option maxHeartbeats 0 in
lemma Zqv : Zc Zf ZhD := capStepP Zqu (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 365 (unW 0x82ddfbd5b5b66f1c093fa8f66f040f70f66febeb0ec40f35bf7f6821ef2b5fb5f21c25fa7f2575dfbdbd1c8c2f6281c8decea3df1cebeb26821ef1c11cea3df2240f25f574dfbdf7f6821ef21c293fa7f8240fc2f8d2b3dfebeb2ec140f26821ef0100e10bd15b5b1f0f96f96f1a8f01ebeb0ec5b0100e10bd15b5b1c2f96f96f1a8f01ebeb0ec15b1001bd0f0f0196f96fdb01a8f111e01ebeb0e0ec11010115b0e101bd11c96f67f11a8f110140f0e1f0f11001ebeb011ec4e15b3e121121b1f1110f262f218debeb212d4f1fddb12610f0e1dbfb1e8ffb8d210e2fc1ebeb4bffb63f112120e1213110f2b1f1f5f1120e18debeb220e110f3fd3edbd2cf31f0f1e7fed3a7f8d3ebeb3ec11eda11370001ff1e7feb3132821ef10f6dfc31bd070001ff11f0f16ed1a7f8d3ebeb3ec0e1a130f1110fbd3bdf0fa1c2f72f21a7f8d50febeb2ec7d138f1a7d6bf31fdaf1f0f7e0001ffeb 43))) (by decide +kernel)
def ZhE : List Zh := Zk Ze 256 8 (unB 65 0x205060d07011d7a8103018403808ea000818a8201c047500040c1a100e023a8002060a0807011d410283018903808ea0810180c20046475040a0c060e02323a8002040608010e1d400102830380870ea000818201c0438750004080c061002b4800205060307015a400a0301840380ad2000810180c2005f9 15)
def Zqw : List Nat := [1,2279,3957,10371136,3053,357,2291,4094,262,11853888,10104964,276]
set_option maxHeartbeats 0 in
lemma Zqx : Zc Zf ZhE := capStepP Zqw (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 346 (unW 0x7db5fb5f010fbd575dfbde0f0db00bdbbea3df07d07b7b0e276fbdbd50f0bfb621efec010fbd975dfbd7d070f6de0f0bd0bb07d40f7b110276f010fbd975dfbd7d006de0f0bd0bb07d40f7b110276f0f3fbd34fbd7d070f6de0f3e0f0bd0bd0bb041f7d40f7b19721ef9721ef10376ff0fac11efbdb5fbd37ba9fbbbb15fb9f2cbd7b50fb5fbd6b9fda3dfb5fbd7b50fe0f02c7d015f020bb0016f025fbd02cbd70f6d7d27b7b2076f76f227db5fb5f0e0f0db0e0bb0da3df0ea3df025fbd70f0b5fbdbd7d07b7b2276f76f2207d0e0f0e0bb0e025fbd34fbd70f6dbd7d40f7b10276f76f22322c25fbd9c2cbdf7f6821ef1ecec5c15f21a7f6d7821ef16f2ec7821ef2c12c6d6821ef76ff7f6821ef1b5fb5f225fbda7f2575dfbd15c5cecdb21bd7821efec2b3df27821ef6821ef12b3df6d76f25fbd67fbdf7f6821ef167f267fa7f6d1267fbd5c5cec7821ef0bf2ec7821ef0e16d6821efa3f66f8821ef02c2c66f82ddfbdbd66f02cbd7821ef5b5b66f5b5b5cee0001ff03a8f6d66f8821ef16f0ec7821ef35f35f335b76f 50))) (by decide +kernel)
def ZhF : List Zh := Zk Ze 256 8 (unB 65 0x205040308011d400102520184008ea0008bc180c200475ea04080c0610023a822d04060308011d400102031504008ea000810182820047500040c061078023a800205060342011d400103018421008ea000816900c1c0475ea040a0c060e023a822d05060307011d410288030183808ea00081418a81c0475 15)
def Zqy : List Nat := [521,2633,1877,4094,11862404,10104964,13508672,292,2226,3047,262,3949]
set_option maxHeartbeats 0 in
lemma Zqz : Zc Zf ZhF := capStepP Zqy (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 301 (unW 0x2ce0f60f202c232321c0ea21ef24a8df06d2cebeb2021b1133f33f21b1b076fe0f2c1032cc2f101170f6d2c50febeb270f2e1fa21effa21ef0222c12cc2f162170f6d12cebeb270f5c17bf7bf1362dfd9fa821ef5c2cc2fc2f650febc721efb621efec2cc2fc2fdbeb1b33f5be0f02c10f02cc2f0db0270f6d2c070f1b2233f33f25b1b076fe0f3e0f02cf3f2cc2f0f5f0370f6d41f2c070f1b339721ef9721ef35b1b076f02c2c10bdf1c0ea21ef765df6d160f016d2cebeb00a3df5c17bf7bf15b1b0d9fd9f25cc2f21c70f21c015f2370f1cebeb2f6f5ca821ef27bf7bf25c293fc2f270f6d11ebeb270ff6f5c17bf7bf2362dfd9fa821ef5cc2f1c54f070f21ce0f161170f50f50f1cebeb2154f0e122c2fc2f1c650febc721efb621efc2fc2f1c6eb1b33ff0f1c6ebe0f33fc2f01c10f70f01ce0f05f0001ff0070f1c01b0233f33f2276f 41))) (by decide +kernel)
def ZeM : List Zh := Zk Ze 256 8 (unB 60 0x814100c0424ad008100c200424ad00818341c0424ad008180c1c6024ad00814181c3824ad00818201c3824ad00814180c1c0579008180c201c0579814180c1c04657900810180c20066d00810180c2004fd008180c201c04fd8b0180c201c04fd0000814100c04750087814100c0475 15)
def Zmh : List Nat := [292,3047,1,3053,15347840,3964,2949573,2633,2,1617,3949,11935808]
set_option maxHeartbeats 0 in
lemma Zmi : Zc Zf ZeM := capStepP Zmh (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 418 (unW 0x2e0f0620db50f622db6b0dff20df22025721ef5721ef2660001ff20aa0001ffa5f207720e0ffc2d1f64f50fdb5b0dff20df2f6ff6f64fc621ef2921ef276f7a8dfc621ef2d4f1951df3217120e01c10f1ce0f72f000e50f1c510001ff0050f254fec28adf5721ef061f246f0200f0001ff02021c1ce0f31f288d1c430001ff02254f2ec5721ef9c9c22664df664df2cc0001ff820221ce0f0db2879f201c2204cf4c29c061f223b0001ff82772293f0e2e0f46f28093f02276f0a50001ff4c29c62f2204b0001ff8277243fe0f21c10f43f243f1ce0f43f6288d0921ef1c250fe0f12293f10f93f43fe0f2ecadf43fe0fe4bdf205bdf43f8d93f20921ef50fe0f111b43fdbb9f43f1cd821ef16f16f9d2c02c16fc2fc821effc012cc2f2c16f0c2f2c7b2c16fc2fe0f116f16fc1f2c7d61f3f2f2c16fc2fc2f35b70f5b5b132fc1f35b5b2ca8f5be0f32c16f35bc2fe0f135f35f135b70ff0bdfc1f34f7df0bdfc2fc2f15bc1f5b5b34fa8f5be0f12c334f170f5b15be0ff0bdf35bc2f50f1e0f40f35f115b70f3c1fbdf0fc1f5b5b135b35fc2f2dbe0f330f02baf60f9821ef04c02c2f6c2f0030f630f0060c2f2030f0056f09c200db345f4c0022dbc2fe0f30fbaf29821ef25f0001ff20c2f2c2f30f330f02c2f30f2022 60))) (by decide +kernel)
def ZeN : List Zh := Zk Ze 256 8 (unB 63 0x2060701220940040a0c0e024412800818201c0488250010303808c1104a0020504030124094004080610024812e808180c1c049025001030683809204a205060307015c0940340a0c060e0250e80814180c1c04a100d03018403809420020504030109284004080610021250800818341c0424a1 15)
def Zmj : List Nat := [262,521,3047,929920,3949,11853888,15347840,877,1617,3053,3834,276]
set_option maxHeartbeats 0 in
lemma Zmk : Zc Zf ZeN := capStepP Zmj (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 325 (unW 0x2e0fc01fe00cf254f05c0e0460001ff05af0262f005c5c0fd6e025c220262f01c00fd0e05c5c7e0205c220fd2e021d1e054f5c202264f64f5c5c064f620664f2ebeb2261f20205c203164f64f5cd1f5c64f64febeb2ba8df164f1120e15c10064ff6febaa238f43f0db0e021d3e054f15c0bb1d5c6eba9fa1984df38f238f882edf5c5c38fdb2850f50fbb82edf38febeb2e27d22a9c5cdb50feb7921ef138fa238f38fd82df984df38f18a01ef28211ef82edf5c5c38f50f50fbbebeb250f50f82edf38f11eca9f117d12aa26a5c5c6bba62f20dff5fbba2ebeb266c0df25c15c22fb228a0001ff391df207720e1f0226bbfb0df1aa1a5cd1f5ca64fbbebeb250f50fa64f8a01ef122c2c5c1ac621efa51df31170e1fb11e1f0112bb862f28bb238f320001ff6921ef40f154f5af5c85c246f22fbfb2a21df820e022 40))) (by decide +kernel)
def ZeO : List Zh := Zk Ze 256 8 (unB 63 0x2050408010e0940040a080e021c12800815241c043825005810303808704a00f020607010e096e040a0c0e021c12e80814181c043825102880303808704a002040807010e09400492100e021c12dc0818201c043825d01030403808704a210060807010e09440a0c240e021c12881820481c043825 15)
def Zml : List Nat := [513,11862404,3697,341,925760,15347840,804,522,967,3949,784,2669]
set_option maxHeartbeats 0 in
lemma Zmm : Zc Zf ZeO := capStepP Zml (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 305 (unW 0x26202b1f202e1f2022e1f20225f2b1f20c60001ff201e1b01b233f33f28aa0e0fd0df0a2d1fd1f0d1f0a0a00e1f0e025fa3e01b81b81b1b01b833f33f82aa0aa54f82a2a54f2225fa54f254f17b7b21e1df4c22a08628a2a2b9f28d22a02025f5b1ba21b1e21a2a0863f28a2a2b9f28d293f2a6d6d025fa5b1ba21b122a56f8060a6d01b1b33fa272f31fadaf2b621ef2e8fa056f1b33f8aad1f130a2ad1f0d1f0093fa0a8bfe1f0e025f0a8bf0034f11b1ba31b1b034f834f34f81aa11a54f193f193fa1a8bf125fa8bf40f172dffa21efa40f6a8df26a8df6a8df2a73f8300a6d1b1b33faa232fd4fa2b621ef20a60a1b5b33f2c3fa0fc0dfe3f1ba9f33f23a0e3f1b5ba9f33f 33))) (by decide +kernel)
def ZeP : List Zh := Zk Ze 256 8 (unB 63 0x2040308011809400408060e023012dc08180c1c046025d01030183808c04a21006030701180940040c1a0e02301288180c481c04602510283018380bb04a0020504030126094004080610024c128814100c2004982500102830380a084a0020608070141094000040a08021c128000081020043825 15)
def Zmn : List Nat := [1,925760,3047,262,11853888,3949,10367104,812,522,1617,276,3053]
set_option maxHeartbeats 0 in
lemma Zmo : Zc Zf ZeP := capStepP Zmn (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 336 (unW 0x624a0001ff202022664df2e1f2028d28d1201450001ff0272264f122020015f2e0664df0e1f0e08d88daa0a0e0aa2d1fd1f054f03f808a60a180140fca0001ff1daa2550001ff38f0bf98adfca0001ff020a650001ff40f0fd4e08d28d1d5e040f7b54f2207a0001ff02a50001ff0a40f1d63f50f7b9cade0dfa0a2e0a0a03a3df00b21ef664df01a1df0a2a1e049f004c440001ff63f030f90001ffaad1fa64f03a3df00b21ef664df0a0a64f31149f00a264f64f164f4cac60001ff31003a3df020160001ff2025af25af0ae0df2825af25af0e20e0724cb621ef1e1df228550001ff1e25af21c5af2ca0001ff285af0225af25af225af0724cb621efe98df225af8b50001ff2231f2a62f97f0a200e1f0e1fae1fa0e1f2e1f0025f4c0a2632f0e02cf0db2dbf00c40001ff263f4c03049f2a3a2d1f0e1f0e1fe1f00ae1fa064f225f4c0039f0a264f0dbf230a00c40001ff29e0df4c0 43))) (by decide +kernel)
def ZeQ : List Zh := Zk Ze 256 8 (unB 62 0x8180c1c058825205060307015d094814180c1c054025206030807015009400814100c0464250020403080119094814100c200464252050403070119096c08180c1c046425245060307011909400818341c046425205060d07011909481834201c046425000020403011809400814100c046025 15)
def Zmp : List Nat := [782,10367104,292,3697,3949,929920,1,2949508,276,1754,2,967]
set_option maxHeartbeats 0 in
lemma Zmq : Zc Zf ZeQ := capStepP Zmp (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 237 (unW 0x210fa2f64f28bf1b21ef241f8d18d26d16d41f11b40f7b8bfa7fa7f1ec063a3df16da2f7b33f1d5b0001ff1dc40001ffa2f7bb621ef5b0001ffc40001ffa2f40fb621efdb010f660501dfe921efe1fe1faa1df2390001ff5f0df591df0701b1b33f33fa6fe7f210f820001ff1d1f64fe921efe1f50f64f30e1bc0001ff0e12c1b2c2c197f1cb0001ff50f212a10001ff33f10d1f85a0001ff033f1b0a2f6b9fa2f0bf98adf06a2fecadfacadf010fa2f46f00e921ef041f1e0a2f0a2f05b40f7b54f33f5b63f2db21da2f7b33f1c31f50f21da2f40f33f32f010f03f009f0df0e1f0e1fe1f00664df0e1f08dea1df8d21d200232f0150001ff0db1b22c0001ffec0a7fa7f03f03f00d30001ff202db2010f2db20fc2e1f202664df28d28d2a0001ff2023d0df021b1b33f33f220 38))) (by decide +kernel)
def ZeR : List Zh := Zk Ze 256 8 (unB 62 0x8141028201c04250020603290701094814180ca41c0425205040312070109402c180c481c042500f0603120701096c08180c481c0425002060d1207010948141834481c04252060d08120701094814180d4c1c0425002060d420701094814180c1d7c04252060308075f01094008180c1c054825 15)
def Zmr : List Nat := [521,11862404,3697,341,929920,15347840,4094,2,3949,812,3047,1]
set_option maxHeartbeats 0 in
lemma Zms : Zc Zf ZeR := capStepP Zmr (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 234 (unW 0x1c30e51df0d9f1b24fc9fbd011a24faa17dd1f24fd1fa11c340001ffa15b5b154f170fa9fa5b5b8c50001ff0dbf1ba9f81530001ff7dd1fd1fdbf01bd9f1bc9f22bb7d62881c28d5b1ba12eca9f21bf7f21c9f6d2bb7d3a0001ff21193f28d5b1ba11eca9f21bf7fe50001ffbddb5b1beccc6afbdcc0707d1a0001ffcc73f7c0001ff01cd10001ff01d5b5b254f5afeca9f98f5b5b2db1ba9f21cdb1b5ba9f0a16d1e7f1b0bddaf854f054f0e09ce90001ff0e01c00f6ff6f00854f5af362dfd9fa821ef44bdf61f6abd50f50f7bb621ef50f1cdbbdaa50f50fecadfb621ef43f50f2bde01df28221c228d28da21ca1ca002a11b54f2ec43f243f43faa 32))) (by decide +kernel)
def ZeS : List Zh := Zk Ze 256 8 (unB 65 0x20506033407010940010301a4038084a6808100c201c04250004fe06100e021280024f03080701097381030184038084ae808180c201c042500040c38100e02128002062a080701094001020684038084a00092434201c04252e040c1a100e02129a02060d080701094108030684038084a00081028201c0425 15)
def Zmt : List Nat := [521,4094,13508672,276,3697,925760,11862404,812,967,2,3949,337]
set_option maxHeartbeats 0 in
lemma Zmu : Zc Zf ZeS := capStepP Zmt (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 297 (unW 0x2930001ff0ae3f6eb1b33f2bb1e0fae0f2a1a6d16de0f621a18debeb2a1e0f1b1accdfaccdf1a5b1ba76faa831ad1f50feb8211ef71bdfec2bb1aa12a1a11621a18debeb2a121b11b59cdf59cdf15b1ba0bf20ea1a8bf5f0001ff23af621ef50f50f010001ff6af2af6ff6f8bff6f6a8df14b21ef6a8df6a8df26a9dffa21efa24b21ef6da183f6feb1b621ef70faa21f0001ff50f50f050001fff6f02b621efec02540001ff00100fc4e01b133f33f15b1b076f02a0a1a09b0001ff00a00a01b133f33f15b1ba76f08940001ff001004bf0e0bc0001ff26e01b1029df33f15b1b080f0bdf154f54f1254f1154f50f2054f40f572df3b21ef1172dffa21ef2b21ef40f6d2b40001ff8601b1b33f5b0cc2650f2b621efec20cc0b0001ff1b33f5b3f3f711dfaad1f1a8bf30e0a3ad1f0d1f2b3df0a8bf0034f134f34f15b1ba30f0bdf 41))) (by decide +kernel)
def ZeT : List Zh := Zk Ze 256 8 (unB 63 0x205040d07010940040a921a0e0212802c0818341c0425036810306838084a00f02060d070109402e040c1a0e021280680818341c04250010f0306838084b70205060d07010974040a0c1a0e021280084018341c0425102880306838084a00205040a07010940040c1a4e0e02128814180d001c0425 15)
def Zmv : List Nat := [521,4090,11862404,15347840,276,3697,925760,3949,812,967,522,329]
set_option maxHeartbeats 0 in
lemma Zmw : Zc Zf ZeT := capStepP Zmv (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 267 (unW 0x8a20001ff2e061f0f5f28e01b81b781b1b01b254f0e0254f8054f50f2117b7b2bb208db28028d21b221b22ec43f0e0185df3a21ef2a21efe3f0e0600e3f0025f0726af54fed21c10226d6d0bb208628028d201b221b11ec43f1e06d6d00dd0001ff2e0e0f00daf2854f5af97f98f098f706af420001ff08d0001ff98f3d0001ff050f50f1de0f97f38f820001ff6921ef54f5afec43f2220001ff0fd0001ff0030f0e030f1a21ef1a21ef025af21a21ef44bdf2320001ff86d061b1bcc2ad0001ff50f2cccc06af70720001ff04d0001ffcc3d0001ffe0f01d0d0df298f54f5af2ed0001ff1b61fa130001ffa0e0f3fa0e0db0aec0001ffd1fd1f0d1f00a0ea3df0e01b61f1b070001ffd8f1b1b01b02630001ff01c01009c0001ff0030f0e030f1a21ef15af01a21ef021a21ef44bdf8930001ffa11d51dfeb1bd9f 40))) (by decide +kernel)
def ZeU : List Zh := Zk Ze 256 8 (unB 65 0x24506030701097381028301838084ae80814180c1c042504a20a0c060e0212822d05060307010940011b8301838084a0814dc180c1c04250016200c060e0212800f1006030701094581080301838084a002c0818701c04250000040c380e0212800205061c0701094001028315038084a00000810341c0425 15)
def Zmx : List Nat := [521,11862404,15347840,3697,341,929920,3838,2,877,3693,967,321]
set_option maxHeartbeats 0 in
lemma Zmy : Zc Zf ZeU := capStepP Zmx (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 235 (unW 0x2a2a020a1aa1df28a21cebeb21ba1243f43f186d021df2a1dff6feb8aa2f11df0a1df50ffaf1c740001ff027921ef7d8a16d000001ff1e91dfeb1b7b27d0a000001ffd91dfeb1b7b011a24f24fac9fa6d6d17da1d1f24fd1fa11cebebc30001ff1a54f180300001ff6d6eb1b2c9f2bb7d8628bb1cebeb21ba2121bf7f212c9f6dbb7d12f0001ff21bb93febeb21ba2111bf7ff00001ff95feb1b2bb20862802bb1c21b221b22ec43f6e00e0001ff6e01c3e06254f05af3e02020001ff4e0fc1e01c01b221b1b2a0a0e0a031f00a01c01b221b1b4e09d0001ff7e01c5e017f854f005af0d21df2e0 29))) (by decide +kernel)
def ZeV : List Zh := Zk Ze 256 8 (unB 63 0x205100403070109440a5e08060e0212802c09240c1c0425d0102a481838084a002057f0307010940040a9e060e0212802c5c180c1c04250078b8301838084a00b1a0603070109401e340c060e0212ac5c08180c1c042501b010301838084a0540206030701095634040c060e0212bc6808180c1c0425 15)
def Zmz : List Nat := [521,11862404,15347840,341,3697,2949508,357,4094,2,3949,967,1]
set_option maxHeartbeats 0 in
lemma ZmA : Zc Zf ZeV := capStepP Zmz (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 269 (unW 0x81500001ffe0f7dd1fe91df01b1b7d0e0f100aa0001ffe0fd1fd40001ffd9fd9f2154f254f10f54f1154fbb50f50f1c212110bfecadf254f50f1c11e2010f221df26af81bb1df28bb21c221b11b21b1b27d7d010f121df20e0ff621efab1df2850f50fbbfaf2250f50f1c6e0df6af2f6f7d2120e7b2081ede0f8e0f10f6d7cf8d821ef6ed88e0fbb1c881b81b188ec43f01181ed6d6de0f10f6d7cf1d821ef6ed11e0fbb93f811b81b118ec43f227d27d10f7d8628e0f50f50fbb1c1e2ec43f12116d6d7d10f7d8fd28e0f50f50fbb93f2112ec43f106d161b1b21c202025f18ea1df28291c21b21b54f2ec43f21c26d6d125f1164f28bf191c21b21b8bf1ec43f621df650f26dca1df50f1 34))) (by decide +kernel)
def ZeW : List Zh := Zk Ze 256 8 (unB 63 0x20403083c0109440a080610780212800814100d080425b81028301a10084a0020403084201096e040c0610840212800814180e000425001030184400084a0020506034b010940040c0610960212800814bc0c1c0425005810201838084a00f02040307010958040a08060e0212e80814100c1c0425 15)
def ZmB : List Nat := [521,357,12202112,3697,2949508,341,12124548,522,2698,967,3949,1]
set_option maxHeartbeats 0 in
lemma ZmC : Zc Zf ZeW := capStepP ZmB (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 329 (unW 0x15c05c1d1f1cd1f10a21efd1ffd2e100f921efd1f012c40f1b110a20df2c105c1c5a0001ff33f80db80900001ff6f0001ff8d1f0d1fa20df070880f6ff6f88d9f8d9f85cdb26bf11f6f285b21ef38d1f8bf31e100d1f1d1f38bf0f6ff6f334f6b21ef834f5c816bf11f6f1134f22a21df26afa2f30f11e0001ff285c2f6f1c241f1b5b21ef5b21ef1230f1b30f1b21211a2f1b0001ff215c30f1f6f93f2141f1b40f5b21ef1130f1b30f1b22921df20a2f30f0ab1df285ca90001ff22f6f1cf00001ff6af241ff6f25b21ef5b21ef2230f230fd9fd9f2e20a2f2f0001ff235c30f0f6f93ff30001ff6af2f6ff6f241ff6f240f5b21ef2230f230fd9fd9f2100154f854f11254f5c54f1c11c8211d9fd9f1d9f08077f08010f811df2d1f8d1fb1ffa1df88ed88bb1c8281b81b1ec88ecec243f1c1d1f36d6d8bf10f711df1d1f1d1f5b1df2e18bfbb93f82134f834f1ec18ecec134f9ce7fac8df0e079fd821efd1f0e1b8b20df200001ff2a1df07dd1f8a9f 47))) (by decide +kernel)
def ZeX : List Zh := Zk Ze 256 8 (unB 60 0x8bc100c200425814bc100c20042500810e40c20042581410e40c200425008107c0c200425814107c0c200425000081034200425008141034200425000081028200425008141028200425008100c9c20042500814100c480425008100c20480425814100c2048042500814100cf00425 15)
def ZmD : List Nat := [521,925760,12202112,3047,4092,2,812,11862404,1617,1,341,1739]
set_option maxHeartbeats 0 in
lemma ZmE : Zc Zf ZeX := capStepP ZmD (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 346 (unW 0x1e12d0001ff117bf31ad1fd1f1aa1d1fa64f1b20001ff1323a64f40f2821ef11a01fd2d0001ff020f0dfd9f00e1aad1fbd0001ff11aa1a64f010a64f1b611a2102033f46fdba90001ff017bf01130001ff006d0001ff160001ff60f020702d1f015e00e1b114c01b23bf0070001ff20d9f95f0f20df00d30001ff0bc0001ff2fc530001ff7f0001ff200720e02b0001ff0e072f0e0200001ff2db1b29c1b07700e4bdf022e8f2072f239f2020022021b1b201b350001ff30f3ff2f00b0001ffbb0001ffa3a3d1f0af2f64f007b0001ff0e0f00001ff0a064f3ef0001fffb0df31b0541dff2f0a00ab0dffc73f31f30f3ff2f6050001ff09b0001ffa40001fffd0ce0001ff00ca0001ffdb0500001ff1b1be8f01b31123e1aaf63df7b21ef1a8bf30f201a8bf11b101b1b1adb62aa6c9fa66cc210001fff91df070e0fa0cf4af0210001ff1b1b21bcc98f1bc9f332f11ad1fa64f30e1e0f3a64f0111b1a98f2621b900001ffd1fb5f1c1cd1f0d1f0e07bf0fc3a1df1e0d1f0ea3df0e01b1c1b1c4ca20df1b 49))) (by decide +kernel)
def ZeY : List Zh := Zk Ze 256 8 (unB 63 0x2040d01094000040a081a02128000081410280425001028201938084a00b0204030801094018040806100212803c08100c20042500b810201840084a01a02040308010940043c0806100212b00814100c200425b81028201840084ba020504030801094004200806100212881440100c200425 15)
def ZmF : List Nat := [521,11862404,12202112,4092,3697,925760,2,1877,812,1,276,1739]
set_option maxHeartbeats 0 in
lemma ZmG : Zc Zf ZeY := capStepP ZmF (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 402 (unW 0x60e90001ff00ad0001ff003b0001ff0e04d0df0c71df5b2c0df571df5b05af75b0cb0dfc3f2673f9c0faf200f20df00ad0001ff0097f007a0001ff20e03d0df0fd1b231f1b0771b02db72fa68ffd31f0a73f00f3f31f0a31f6bd0001ff0e097fa06ba0001ff41f0e0dc0df0861df1b1c0df39f1b04af261df01b0bb0df2aa60f20a620db2fda2a72121c0120a22021b11b201b1b01b20c3f195f20bb72f2db32f22260001ff2fb028d0e21b121b1b22e4bdf197f30f3fa00001ff380faa2d1fd1f1b1f0b1df3aab5fd1f1a64f03e0f33a64f11b1b1200001ff11b80fa21316d6d1bb72f100001ff1120e1018d2210121b1230e1f3f3aa1d1fd1f18f0001ff11aa1cd1f1a8bf01e0f3a8bf31b1b0e11b1a0e10c9fa00001ffaa0aa1b1fca1df2aad1fa64f050f50ffa0001ffe0f010001ffa64f8a01ef12a9f98fae4bdf211f5f2032a1cd1f1a64f022a64f1b1b111b2a256f63ffcdbc3fb1f2210001ffed0001ffb5f1b1b21814af2070001ff81c1b1b1297f0cc250f231c9f11520001ff791df11a711aa1ad1fa64fe0f01310001ffa64f198f1b1a2741df22cc1b 52))) (by decide +kernel)
def ZeZ : List Zh := Zk Ze 256 8 (unB 60 0x8180c201c046d858180c201c046d0002c08100c04250003c08100c042502c0814100c04250300814100c042503c0814100c042505c0814100c04250680814100c04250087814100c04250081440100c042500814bc100c04250081410e40c042500008107c0c042500814107c0c0425 15)
def ZmH : List Nat := [521,15347840,3047,4094,2,925760,11862404,812,1617,1,841,2698]
set_option maxHeartbeats 0 in
lemma ZmI : Zc Zf ZeZ := capStepP ZmH (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 493 (unW 0xac11efac11ef24f1ac11ef173f11b5f24fac11ef15ba2f72f24f1ac11ef7bfa2fa2f1a21efac11ef24f61f1a2f1b0e11b11ba2f1b667f61f62f24fb5fa2f4b0001ffbaf35fa20650001ffb1f4a0001ff72fa29cccf0fbedbbfbed1e0001fffba231f28d20cf2c3f22e0dffb1ba2b1f3bf1b2d50001ffec2fbed243f22a2d1f1b1f2c0001ff1a164f11bb11e61dffba264f18d212c3f11e0dffba22ca1b1ffbf2c11ec1fb122c22dbd60001ff220e90001ff232f2fd20bb2fbf2fb250001ff028d0e21b1b221b1b21baa29cdb160001ffb1f63fc90001ffaa663f079cfd0a32fc3f0fdfd0001ff80f0e7faebfe8f0e0df5a1df1b1b21b1b4c0df5a0001ff1b80f1bfb227122070001ff12200cf297f20bb1fbf2fb150001ff028d0e201b1b221b1b21baa2d1fd1f360001ffb1f2b0001ff8a80f1c1c0a60f60f070afd77f01cdd0001ff1c0e7faf90001ff1cfd0dfe60001ff1b1b21b1b811b60f1baaccb1f72f2ac90001ff0ae8f70afd77f98fdd0001ff050f50fe7faf90001ff790001ff66c0df2a9f98fa9f2faf2a60f202b1f20afbf2030ff40001ff30f02a230f20e1b021b21bdbe7f2a960001ff8a0001ff0a64afcc709e0001ffab1f0ccfdd0df1b1b298f1bcc1b2cfafbf550001ff0e07c0001ffa2a0a6db076e8f07bf9e0001ffa72f06fdebf2cd0df1d9fd9f1a20dfd9f73faa060f20a0aa3e0a1e01b1b31f1b1b04c1b550001ff00b1f0d0001ff00a0e07bf0e0a0850001ff5e0a3e0981df3c0df0e0a04c1e0fc73f460001ff60f20fd4c0001ff3e07bf00061df5e00e1b0a20df4c1b 73))) (by decide +kernel)
def Zfa : List Zh := Zk Ze 256 8 (unB 60 0x3c0818201c04960000814100c05ba00008b0100c04920000814103404920000814102804920000814100c057200814180c1c060d008180c201c060d050180c201c0695008180c201c069500810180c200609008180c201c060900810180c20056d008180c201c056d810180c2004656d 15)
def ZmJ : List Nat := [2214,3047,1,2243,12235392,3949,812,3834,5529664,1617,971,327]
set_option maxHeartbeats 0 in
lemma ZmK : Zc Zf Zfa := capStepP ZmJ (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 349 (unW 0x830001ff7b93f40f0bff0f93f5c32c5c0b9f1b3df1cadfa211f11f5c5cec00bc01efba8dfba8df5c664df0110105c15c111b1b11f11f75f2c7decc9f2cbd3e0f2c5c3f7f11090f15b5b5c5b6211f11f15c5cec0e4bdf5c08d28d1d05c05c0064f9c0df11f11f2c35c5cecf3f2c02c5c08d422df8d305c05c00a8c0df11f11f5c5c5b1d35c330e101c01ca2f0a3df0ec600a2f1c00a9fec1c7b1c22040f40f040fa2f2c034fa2f0a3df0ec40f050f0a9f40f7b40f2ec2bdd6adf0d6adfa2f0feadf0feadfa2fa2f0a2f5b05bd6adf050fa2f0d6adf3b5b1d040f40f040fa2f02c034fa2fa2f0a2f5b05b40f050fa2f011f40f35b3a2f16f16f02ca2f02c16fecec1db022c02c16f050fa9f17b7b12ec02b3df2b3df034fa2f2c034fa2f0a3df1ecf0bdf050f1a9f40f7b11ec2a2f116f16f02ca2f9c002c16fa2f5b5b1db032ca2f02c16f050f11f1135b034fecadf034fa2f12c034fa2fa2f1a2f5b15bf0bdf050fa2f111f115b3e0fdeadf1d5b9c1dfb9f50f936dfa2f1e4bdf2c43f11f 48))) (by decide +kernel)
def Zfb : List Zh := Zk Ze 256 8 (unB 55 0x1406082907010e8000040a0802450008141020048a102880303809142100608070122840a0c240e0245081820481c048a0010282008c1142100607011822840c240e023045000008141004960010282040092c00c0206080125802e040c10024b3c081018200496 15)
def ZmL : List Nat := [10,2243,3827,2226,13250688,513,3053,1859648,341,329,877,1877]
set_option maxHeartbeats 0 in
lemma ZmM : Zc Zf Zfb := capStepP ZmL (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 192 (unW 0x35f8ac11ef067fdaadfe53df0bd63d0df11f11f25d1df3e0bb9e02d0df211f11f6023d1df0e0bbd4bdf0e4bdf5e00d0df96ff0fb5fb5f6035fd6adfac11eff0f04d1df0fc0df96ff0fac11efb5f3d1df0e3f35ff0fac11ef0e3fec0df211f11f15fec0bbe53df0e021d0e096fd6adfb5f2d1df1cadff7f096fb5f1cadff7f0e3fadc0df11f11fdb62f1d1df3e0bb4e082ddf0070f0e06bc0df11f11f2c30fc1df30e0bb2c02c2e082ddf2c0e0350df302c70f70f30fecec31d1df033a3df041f07cf2c02c0ec82ddf2c70f35f35f0070f70f30fecec303a3df041f07cf00ec082ddf34f70f380df11f30f32cf0f30ffc1df03a3df2c1cadf6d 32))) (by decide +kernel)
def Zfc : List Zh := Zk Ze 256 8 (unB 55 0xf02040612010e840a20080e021d08b414181c043a78116030380874205370607010e9604200c0e021d081418d01c043a15383040380874216060807010e847a0c100e021cd01a98201c043aa031a040380875406083307010e801e0c520e021d081418a41c043a 15)
def ZmN : List Nat := [10,3827,513,3053,1859648,321,967,3949,2279,15347840,2633,11853888]
set_option maxHeartbeats 0 in
lemma ZmO : Zc Zf Zfc := capStepP ZmN (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 135 (unW 0xa16f1fadf2c61f6b2c2ccdfaf0f1ce0f70f30090f1c4a8dfa1cdb0af0f67fdd1df6b8d0df96f801c606da1c66ba1c0cf0016f0c560001ff06030c01bb61f1240f40fbbbbf0fa1a9d1df2140f1bb2c234f40fecb9f18dbb16a8df26a8df40f1ec125fbb6a8df40faccdf6dd6adffeadf067ff0bdf03b0d6adfdeadf0480df1840f8d1df40fe0f2c334fbb1e0f340f1bb16d40f25f6d7d0df801c30 20))) (by decide +kernel)
def Zfd : List Zh := Zk Ze 256 8 (unB 54 0x2c0814100c049af020504030126881440100c049a00b020504010e8030081410043a00f020504010e805c081410043a0021e0504010e8008144010043a002050427010e8008b01020043a205100408010e88b4101820043a204063408010e8008141048043a 15)
def ZmP : List Nat := [3697,1,2291,3053,2,1859648,2243,841,15347840,1877,11821120,2633]
set_option maxHeartbeats 0 in
lemma ZmQ : Zc Zf Zfd := capStepP ZmP (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 301 (unW 0x530dfce0dff0f30fa00001ff00b9f3a3df20852dfbbec0d1dfd10001ffbe0df2c2c30f34a8df0b9f3a3df213bbec6af0fbaf35b03a3df70f31ec1df430df22e0df2f0fd4f22077fbbec0202b9f28dbb2ec2202025fbbaccdf20d1df450df3a0e0df261f95f6bf5e0e0f0ec3e082ddf01d1df00420001ff21e0df222c2c0bb2c2c2203bbec0202b9f28dbb2ec226d6d025fbb2c2fc1df96f96fafd0df2cd1df801c1c01c1c4e0e0f0ec01c0082ddf01c01c4a0df2a22fd1dfbb70f30fbaf0e0bb2e0c2f030f1e070f030f030fadd0dff0f32f270f3090fe0f90f90f090f01d90f5bb1f5b4c0dafa27b7bbb70f30fbaf04262f02c0401c010bb0c2f030f1e070f030f030f0090f2c4f0fdd1df2090f070f3e0f316f0e32cbd35bad0dfdeadf2032c090f68f2cc2fc2f31f02cc2fad1dfc2f0e3fa9d0df2303e0f316f303033d1df3e3fe3f4c0 41))) (by decide +kernel)
def Zfe : List Zh := Zk Ze 256 8 (unB 55 0x1702050403011880042008060231081440100c0462001028206808c400205040a01188420080610023108141028200462102820189008c42100403070118846e0c060e0231084018341c0462103019483808c42060d1207011880040a080602ed003008140c049a 15)
def ZmR : List Nat := [3047,276,2178,13250688,3949,2084,1,5529664,2633,321,1617,11821120]
set_option maxHeartbeats 0 in
lemma ZmS : Zc Zf Zfe := capStepP ZmR (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 196 (unW 0xef0dffc00eadfe53df2180c2fa7f510001ff90f1cadf90f090f664df90ff7fcf0001ff2090f070fa8f2d1dfcf0dff0f5c77fe53df02015d1dfaf0df2bb5e1dfc2f5c10f00e53df2e08d28d1d3e068f0dfbb9cf30001ffc2f5cf3fb0ddf00e53df0041f041f008d1d0001ff8d1d41f041f2e0f0f016f5cd4bdfe53dfe2bdf02c4d1df75f2c6bb5c16fbb5cd4bdf41f08d41f0e06f0dff0f5c16fe53df02d60001ff01c2f1cadf90ff7f070f10bdf61cadfa2f800a3df10bdf5e1df1cadf41ff7f00a3df16f10bdf1cadfa2f800a3df16f10bdf1cadf41ff7f00a3dfa5f0dfbb70f5ca8f1d1d150f50f664df1d30e1550df3ade0df5c4af7bf076cdfa8f03a3df0066f066f0664df066f170f01d1df00 34))) (by decide +kernel)
def Zff : List Zh := Zk Ze 256 8 (unB 54 0x814100c05b20020504030162800814100c0576b020504030119b00814100c046621e0504030119891414100c04662054c040301198008141034046600205040a011988141034200466205040a080119b00818282004660020504030179b00814100c0462 15)
def ZmT : List Nat := [3047,2226,2,2178,13250688,3949,1,2289,1617,812,1859648,1630]
set_option maxHeartbeats 0 in
lemma ZmU : Zc Zf Zff := capStepP ZmT (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 212 (unW 0xa611f11f5b5ba8f00b9f066f00664df066f066f121d0010e064f211f11f2cec2c21d8d18d28d18d12120e1ac01df11f11f5b5ba8f00b9f166f066f166f12100e1630df901df11ff0f0b9f950dfa11f5b7cf5b08e1dfb46df1370001ffa11f1baf030fb9f2130fa20001ff801df11f0b9f1a9c1df11f5b5b01db9f16611f11f5b5b0b9f0e021d1e0a501df11f11f5b740001ff30f5bf3f70f0b9f0041f046f1d922df01d0e0611fb9f21d301df11f30fb9f3a3df3012df3850dfbaf36adf8e1df3a3dfb46df43f5ba211f11f70fec70f008d08d00664df08d28d11e010e0750dfff0df11ffc6bfec0b00001ff00eadfe53df21d952df00 31))) (by decide +kernel)
def Zfg : List Zh := Zk Ze 256 8 (unB 55 0x14061c08350701a80c40106a0e03002c180ca41c061028306948380c0060308680701440a0c38240e03081418a8481c061028206890380cb02060d120701843c0c1a240e03090c1984481c06a030e04090380d406200812070180040a080602a50840180c1c054a 15)
def ZmV : List Nat := [521,3053,3697,1859648,2291,2113,2,3949,4094,3047,13250688,2247]
set_option maxHeartbeats 0 in
lemma ZmW : Zc Zf Zfg := capStepP ZmV (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 149 (unW 0x35f35f730df896f96fa8f8b3f10fe0fb3fbbe0f1cebeb8bb411df96f801c790001ff114bf11984df2e110f1138f11fa0001ff2e138f1130f1240f21ebeb6d1df1138f1150f0e1311df96f5b1c202dfa96f5b1c3211df11f96f5b1c1ce0f5bfbf08a21ef96f9821ef96fbaf76f96f05bea3dfff1df35f35fe01df211f11fbb15fe0fe0fbbec10fbdbdbba7f21d8d28dbb2ec2ebeb28d28dbb1bb2ec0ec20100296f40fbd9e1df43feb5b43f5b40f5b 22))) (by decide +kernel)
def Zfh : List Zh := Zk Ze 256 8 (unB 56 0x8784018341c0600300814281c062c081410281c063c081410281c0608144010281c0608141835001c0608141834d01c062c50f40c201c050050f40c201c058c58180c201c0608b01a80201c06085818e0201c060008b028201c06002c180ccc1c0650188020cc1c06 15)
def ZmX : List Nat := [521,4094,3697,5529664,967,2,2226,3053,321,12235392,2178,2214]
set_option maxHeartbeats 0 in
lemma ZmY : Zc Zf Zfh := capStepP ZmX (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 233 (unW 0x9821effeadfb5fbafbaf332dfa50df3aa11df1c9c5f1dff3f70f037cf0030e0ea3df1c66f0e0930df811df11ff0f1c0f40001ff1cec030622dfbbec980df611f34f34f1c1c393fec6d303bb2ca11ff0f1c1c31c7d70f30611dfac11ef7db5f1c6bf312df511dfac11ef1cb5f1ce3f0a0001ff11bb1faf2110fbbf0f9bf11a7f0e1bbec228dbb50febeb243f40f1bb1574df140f0e1bb140fa40f1a11a7f1134f140f3e1ec18d240f3b150f11ebeb7d1df143f1e1970df130001ff9d0b3f0ac8df0d0001ffeb1b7b067ff0f0b5f3840001ff7b067f4bf0b5fc02df1b1b7b7bcc40ff3f34ff0f111ccc93f70f17d340f330f30f70f7d2b3df3141f31f3b96f96fa8f3b575dfac8dfb3f67f10fb3f1cbbea3dfebeb3b8d1b9d9d3b67f067f 36))) (by decide +kernel)
def Zfi : List Zh := Zk Ze 256 8 (unB 56 0x81458100c1c062c0814f40c1c05000814f40c1c05003c58180c1c06002cdc180c1c06d80840180c1c062c084018701c0608144018701c0608b41418a81c0608144018a81c0608144010341c0609441418341c0608b41418341c060814dc18341c062c084018341c06 15)
def ZmZ : List Nat := [521,3838,3697,3053,5529664,2,967,3949,2214,10104960,2113,272]
set_option maxHeartbeats 0 in
lemma Zna : Zc Zf Zfi := capStepP ZmZ (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 168 (unW 0x721df440001ff11fc3f05b15b073fe0f35b31ebf0f8a21ef0e1bb1162110fbba7f20e1bbec228dbb43f50febeb2bb140f40f1e1bb140f1110f1bb1574df1e90001ff2e1bb1140f2e18d1bb16a8df22150f11ebeb9d1df0e1a80df16a40001ffb3f1b3f1a8f6d10f220001ff1e0fbbcf0001ffb3f1e0f8db3febeb8d1dfa30df8b3fa8f810f6de0fbbdeadfb3f1e0f8debeb86821ef5b63feb8a21ef542df521dff0f5b32fa5b6af0f5bd32df321df11ff0f5be0fd4f5b832df0e11dfe0f5b6d5b832dfd11df5b732dfc11df806d68a21ef432df 27))) (by decide +kernel)
def Zfj : List Zh := Zk Ze 256 8 (unB 54 0x2c14100c480600f0504031201ac0814100c4806205041f0312018008110c0c480600205040d120180081410284806f0204060a120188141034204806b020504033c01800814100d4c06002060a085301800814100e14060020504036f01ac3014100c1c06 15)
def Znb : List Nat := [521,4094,3697,341,2243,2226,13250688,2,812,3053,2604,9838656]
set_option maxHeartbeats 0 in
lemma Znc : Zc Zf Zfj := capStepP Znb (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 279 (unW 0xd30df2731df27ddbc9f2becdf2a20001ff752dfe3fbbe0ff7febeb28db80df1631df222c7d1c9f6d2c233e3fbbe0f2cebeb28de30df1b531dff0f202dfbde3feb1b431df9cbaffd5b830001ff9c0001ff24f1e3feb1b1b76f76f7d25b5bc9fbd3a8fff1dfc2f001e3fece0f5bebeb301b1b6231df25b7d5bf20dfbd740001ff6e0001ff0e3f7e3f0e0f5b3d1df01d1b1ba131df65b37d5bf3fbd70f350001ffe7f330e3ff2fe3f0e0f5b303a1bbaf36adf5b2c5bbd10bdff12df30ddf1b031df24a8dfe3fc30df1bf21dfdeadf1cac8df0bda52df4a8dfeb1b1bae21df96f96f5b1bd0011210114a8df16d5b1cebeb0011b1b35f35f0f3fbd34f5b070f4006d30f30f70f05b41f1b1ba23af270f0bd00210e01c01c10e070f1cebeb0e01b1ba27b7b70f1bd00110101c11cbd1bd170f1cebeb001060001ffb50df821df063f0bb5f1df04a8dfeb 41))) (by decide +kernel)
def Zfk : List Zh := Zk Ze 256 8 (unB 57 0xc0f02060a080180011703050400c00093018282006a804080c141003022d04060a08018102034f850400c0008141084200600040886c210030002060a400801810203051a0400c0810182920200600040a08066603000f040603330180010282019480c003c10180ca406 15)
def Znd : List Nat := [521,4092,3047,2178,2,2226,13250688,1617,2734,1859648,841,3053]
set_option maxHeartbeats 0 in
lemma Zne : Zc Zf Zfk := capStepP Znd (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 215 (unW 0xe40001ffe80df30f2c2c36adfe22dfda0df307dc1f2cf3f2c330f3e0001ffc1f37d41f2c3120001ff30bb02cf3f2cbb30f922df030aadf41f2c02a0df11f41f32c8d0f7f611f7cf32c2cc3f11f351ddf912df6a31df11f11fbb168fbb30f40bb49fbb630f030f0e08de4bdf41f0e011f11f76f76fbb8d1025f0bbe60001ffec1e08de4bdf007b7bc1f40ff3f34f47d340f311cc1f93f30f7d2b3df341f11f7cf2c32c611fbb30fe4bdfbb30f012dfd1f931df11f11fdb7dc9f702df300e130e17debeb301d80df111f11fb3f2c32cbb452dfb3f1bb2cebeb38dd1f831df11f11f87dc9fdd300e130e17debeb301c80df111f11fb3f2c32cbb452dfb3f1bb2cebeb38d 33))) (by decide +kernel)
def Zfl : List Zh := Zk Ze 256 8 (unB 55 0xf02040620080180040a0854100308b41018a820066010282068400d70205040d0801800420081a1003081440103420060060102850400cb0205040a08019e040a081410030008b0102820061028802050400c00204430a080180181e0c141003003c5c18282006 15)
def Znf : List Nat := [521,4092,3047,262,2226,2178,13250688,1617,514,1859648,1739,2734]
set_option maxHeartbeats 0 in
lemma Zng : Zc Zf Zfl := capStepP Znf (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 219 (unW 0x390df11f6bff0f142dfb41df211f11fbba2fbb010f0b65df0bb2bb31e08d41f0e011f7cfa2f5b5be32df260dfa41df11ffc6bf00fc2d40001ffa32dfb5fb5f35f941df11f1a2f93f93f193f2350001ff81c1c11f11fa2f7da2f1f20df7b65df1f0f115b0115bfd0001ff5bcc5b7de4bdf41f4d1df5b1741df11fdeadfa2f20ccf50df36041df36f3fa50001ff33dbe22df33f2f041f0aadf303f30dff31df11fdeadfc3f0bb102df290dfe31df11f3311f11fcc37d34f3fbdf0ff12df35b0cc05b70f5b70f5b7d41f35b3c31df11fdeadf31a12df0311f11f76f76f3bb8d41f4f3f0bb3ec0e0ec8d41f00c40001ff36090df0edf3f3032dfed336adf41f0aadf34aadfcd0001ff135f35f4ed340ff3f3193fed93f36adf0aadf41f34aadf 36))) (by decide +kernel)
def Zfm : List Zh := Zk Ze 256 8 (unB 56 0x814100cd006000814100d2006000814100e18062c3014100c2006008c14100c200600ec14100c20068c0814100c2006000858100c2006081458100c2006003cb0100c20063008147c0c20062c08107c0c2006000812a00c20060008141070200600081410802006 15)
def Znh : List Nat := [521,3949,2,3047,4092,2226,2178,13250688,357,1619,1739,11821120]
set_option maxHeartbeats 0 in
lemma Zni : Zc Zf Zfm := capStepP Znh (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 262 (unW 0x1b1bac51df1b1b27d37d5bc9f7d67b0001ff0130e17d1ebebff0001ff011b1bb51df243f10f2012df1143f243f120e1ebeb2011b1ba2010f00211e010e0ebeb0e0c50001ff560df851df0fd7cf3bdb902dfac8dfeb61fc70dffd351df230001ff010f05fcdf004d0001ff802df1e0e2bdfebeb0e0f90df1fd251df110f001100e1ebeb001b70df1b551df1deadf0217d0001fffb0001ffeb1b1bdb530001ffdb7d4c9f830001ff3452df115b024f15b35ba8f5b7debeb35b11bd00001ff530001ffdb0d30001ff0052df1eb0b0001ff11b1b27dc9fbd32f0ff0f1becdff0f7debeb2f7ff0f460df1bf41df13b0140001ff2942dfb5feb040df1b13b0302df10bdf2eb1e1bbbb8f410f3bdececbb5b70f5b0b8f15ba8f5b7debeb35bec1b1be41df21010f51ddf002202df1e0e4bdf0e01b1b6c41df0f3f00142df34e0 40))) (by decide +kernel)
def Zfn : List Zh := Zk Ze 256 8 (unB 49 0x20510040d01800601028500c2c081410280618040a081403570205040a01878102820500c5c0814102806043c0a081403029d05040a01810288020500c081411dc280600040a0842030205040d2701810282051380c0814100d0006 15)
def Znj : List Nat := [521,4092,276,2698,2226,983,5529664,321,2113,13250688,3697,11821120]
set_option maxHeartbeats 0 in
lemma Znk : Zc Zf Zfn := capStepP Znj (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 368 (unW 0x6671dff0f62a2ff5f5ca2fa2f5a0001ff0f20df70b65dffa0001ff77f01d41f5d1df9c860dfa071df35cd4fdbfdfbf80f7cf070ff2ffa0001ff041f030aadf0fd0390001ff01d1df09c340dfdbd61dff0f64bf35c5c0dbb1f77fbb5c5cecf2f039f04afbbb0ddf6c0001ff01d8dbb43f41f0d1df660df3ac61df346f822df7cf0030e0f70f0e066f0e0ab61dff2f17f722df80f80f0080f05c446df0070f0e082ddf41f09c690dffda61dffb2c2c0bb2c2c4bf35c5c0db3bf3bb5c5cecf2f6d6d0f2fbb2c6c0001ff01d8dbb2c41f6e0001ffa961df317f622df80f30030e06d6d0e0f70f0e066fea3df06a0df3a761df3322dfbb70f3baf0070f0e070f41f01b0dff2fa661dff2f222dfb0ddfb0ddfbb70ff2f05c5c070f5c5c030ddf1e070fb0ddf41f0a561dff0f6070001ff61f70f5cfcd8f3070f1b0001fff2f049f01d41fbe0001ffa361dfbb70ff2f5c5c0f2f912df70f070f005c05ce3f70f070f41f0e06061dfbbdb62f712df0e05c5e041f2e0f51df27b7bbb1a2fbaf0010fb65df02212df016f0101c010044bdf41f0e0ae51df7b7bbb70f3baf0470f03112df02c0401c010070f41f0e0ad51df8a2f1a8f312df575df31101a2f3a2f0e1ea3dfebeb301 57))) (by decide +kernel)
def Zfo : List Zh := Zk Ze 256 8 (unB 54 0x2c0814107c0c06f0205041f0301881440107c0c0600b0205041c018000081410700600c0205042001800008141080060000205042a018008781410a80600b0205040d018030081410340606d0205040d01803c08141034060170205040d0180087814103406 15)
def Znl : List Nat := [521,4092,3829,276,2084,2178,5529664,3821,357,11821120,10104960,2293]
set_option maxHeartbeats 0 in
lemma Znm : Zc Zf Zfo := capStepP Znl (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 278 (unW 0x640dfb81df62f25ce60001ff10bdf6c0001ff05c612dfeb890dfa81df1125ce60001ff10bdf216c0001ff4a8df5c512dfeb881df9c5cbafd4f5c9b0001ff24f15bbd5c412dfeb540df2781df2f0f9c225c5c0ea0001ff5c10fbda7f2812df02bb26581df25b442df0e05c010f0bd0a7fce0b60df3a481df35b5b62f342df5b6bf0e0f3fbd70f080f1e066f00a381dffc5bf32df0e05c0f3f0bd070fce0a23f25bd32df0e05c010f0bd070fce08a0df2a227de32df7d70fbaf0010fbd70f1e0c2f0440df2a4f2f0f56f225c5c05a0001ff5c10fbd612df02bb29ca60df32fa71df25b5bd4f4a0001ff5b6bf5e0bd712df1e066f00f71dff20df25b5b710f5b5bf20df0e010f5c185df2e025f10f0790df2e71df22010f0f1225c5c05a0001ff5c26d6d010fbd512df02bb2fd971df25b5b532df85b2e06d6d00bd0e066f07a0df2b71df227dfd7d332dfbaf0010fbd0e0c2f0 43))) (by decide +kernel)
def Zfp : List Zh := Zk Ze 256 8 (unB 54 0x3c08b0100c060020537040301802c0840100c0600b0510040301803c1440100c06b020510040301b0081440100c0621e051004030188b81440100c06002054c0403018008161c100c06b02050458030180300814e40c06b020504390301803008147c0c06 15)
def Znn : List Nat := [1,3829,4092,3821,2,1859648,2084,2178,1611,1617,13250688,11821120]
set_option maxHeartbeats 0 in
lemma Zno : Zc Zf Zfp := capStepP Znn (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 261 (unW 0x8a21ef8a21ef42f5b42ff0f70f5bf0f1a8f5bbecdff0fbd2c0001ff5b1f7ff0f4c0001ffd1f991df96f96fdeadf1800e17d5b31c9f5bccf5b117b0001ff7dc3f01710001ff8a21ef8a21ef5bf0f1c2f5b9a0001ff5bbecdff0fa7f3b0001ffe7ff7ff0f43fbd1dfa40df2891df27df0f070001ffcb0001ffbbc9f2becdff0f2f0f10fbbb12df7df7ff0f8dbb2990df1791df2f0ff0f27d13bbc9ff0f2f0f10fbba12df7df0f8dbb2b40df691df77f432df070dfa5bf0f7cf5b1fbf5bb22df9a0dfa7df0f30fbaf30fc3f332df30fea0dfa7df0f5b7d5b1ebf5ba22dfaa40001ffbc1df3bb0bb1bb23a0001ffbb1bb010f010e0dd0001ff0066f1e0a2cc1df2bb2bb1bb0041f41fbb010f010e041f041f8d1e0840dff81dff0f22cfc2f4c0001ffbbc2f0812df9c8a0001ff9b21ef9b21ef30f5b6bf7cfc2f17bf06bf7cf0141f6bf7cf10740dfe81df130f6bf30fc2f09cd60df6c81df25b3b0001ff5b017bf076cdfa8f0712df0e00aadf5b00 46))) (by decide +kernel)
def Zfq : List Zh := Zk Ze 256 8 (unB 54 0x18c0814100c06c0f020504030180ec0814100c06b17020504030180d80814100c06059020504030181500814100c060022e05040301800a0414100c0600251050403018008b414100c0621e2d0504030180091414100c06c02051604030180081458100c06 15)
def Znp : List Nat := [1,983,4092,2293,3821,2,5529664,2633,841,2178,10104960,11821120]
set_option maxHeartbeats 0 in
lemma Znq : Zc Zf Zfq := capStepP Znp (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 369 (unW 0xe7f1a222c11bb70f21c1130f30fbbbaf1ec16d6d1e3fe3f10f70f230f330f018dec30f24cfa90df0b1df2112c2c16bfec390001ff4a8df446dfe22df96f96fd1f3a1df21a52df1010116d6d1e3fe3f110e0101ec0d40dffa1df211f0f11c1cec04a8df446df1c0a0df2ea1df220208df7f68f2204b0001ff8dec1020e3fe3f25f8da7f2522df028d2ec21a0df3a1a1df217f852df66f0066f010e0e3fe3f82ddf66f1e066f0ec03a0df164f222c2c18d2c2c12138dec16d6d1e3fe3f25f8d2c2422df018d1ec2fa0df3af91df0195f024f195fe3f103097fd22df3f2f03c2f3344f1e8f2bb1bb1bb2c02c2c10011e3fbb16d6d12c00bb01c2f0ae91df118011c31c1c11e3f16d6d1832df1c31c01c2f1c3ad91df201331e3f7de3fe3f11fbf4c0001ff101c2ffd1dfaa0dfa270f30fbafe32dfe3f30f3b0df2900001ff2bb2bb1bb1bb2043fe3fe3f10f1020accdf2122df8d00e2170df450001ff8c1df349f06bf0fbf446df5b0c22df6350001ff66c1dffc6600faf1330e3f5bfd5b10ebf09b0001ff63f01ded1df 50))) (by decide +kernel)
def Zfr : List Zh := Zk Ze 256 8 (unB 54 0x2c3014100c06000230504030180303c14100c060003b05040301802c5c14100c0600f170504030181c00814100c06b0c0205040301808c0814100c06 9)
def Znr : List Nat := [1,983,2293,4092,2178,3821,357,10104960,2604,2,11821120,276]
set_option maxHeartbeats 0 in
lemma Zns : Zc Zf Zfr := capStepP Znr (by decide +kernel) Zp (Zj 51 554 0 (Zb Zg 208 (unW 0x9cb50001ff6670df77f9a1df032f06fcb1f7cf60fdf3ffc10f72fc3f63f6c0001ffed66fbbdb0e1df62f080df77f8a1dfe6f5b152df1e010f00fe0750001ff36d90df77f7a1df001fd3b1fed2cac8df1095f10f3f3f6dc3f032df3edbb66f3396f96fd1f6a1dfa52df5b1010010f16d110010e011e0100050df896f96f010001ff8081deadf187cf80ed8f3f810f6d8622df66fbb8c90df135f35f5b1df8011834f2c111c1131f3f6d10f6d8366fbb3560001ff21b1ba270f21020e3fe3f10f23022a50001ff470df1b2b1df204aff0f06bf0390001ff446dff22df9cf70df1b1be8f06f25b5b24f95f5b5bd42df1e010e0e3fe3f6e0 31))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZvE : List Zh := (((((Zhw ++ Zhx) ++ (Zhy ++ (Zhz ++ ZhA))) ++ ((ZhB ++ ZhC) ++ (ZhD ++ (ZhE ++ ZhF)))) ++ (((ZeM ++ ZeN) ++ (ZeO ++ (ZeP ++ ZeQ))) ++ ((ZeR ++ (ZeS ++ ZeT)) ++ (ZeU ++ (ZeV ++ ZeW))))) ++ ((((ZeX ++ ZeY) ++ (ZeZ ++ (Zfa ++ Zfb))) ++ ((Zfc ++ Zfd) ++ (Zfe ++ (Zff ++ Zfg)))) ++ (((Zfh ++ Zfi) ++ (Zfj ++ (Zfk ++ Zfl))) ++ ((Zfm ++ (Zfn ++ Zfo)) ++ (Zfp ++ (Zfq ++ Zfr))))))
set_option maxRecDepth 16384 in
lemma Zz : Zc Zf ZvE := (Za (Za (Za (Za (Za Zqh Zqj) (Za Zql (Za Zqn Zqp))) (Za (Za Zqr Zqt) (Za Zqv (Za Zqx Zqz)))) (Za (Za (Za Zmi Zmk) (Za Zmm (Za Zmo Zmq))) (Za (Za Zms (Za Zmu Zmw)) (Za Zmy (Za ZmA ZmC))))) (Za (Za (Za (Za ZmE ZmG) (Za ZmI (Za ZmK ZmM))) (Za (Za ZmO ZmQ) (Za ZmS (Za ZmU ZmW)))) (Za (Za (Za ZmY Zna) (Za Znc (Za Zne Zng))) (Za (Za Zni (Za Znk Znm)) (Za Zno (Za Znq Zns))))))
def ZhG : List Zh := Zk Ze 256 9 (unB 63 0x1406030807011158040c06100e0222d008180c201c0445b81030184038088a00206030807011144080c06100e0222ac0814180c1c044d001028301838089ab1406030807011340280c06100e0226ac08180c201c044da01030184038089af0206030807011340040c06100e02268814180c201c044d 15)
def ZqA : List Nat := [521,4094,3697,3053,2669,10371136,967,3949,2,11853888,2226,10371296]
set_option maxHeartbeats 0 in
lemma ZqB : Zc Zf ZhG := capStepP ZqA (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 716 (unW 0xc5f3b0e0b1f3b531f80f80f04c503be4f080f0e0e4f08bc1fe4f003b0e00b0bdb004b39f0e4f0e0dcdc32fc1fe4f4c0517f3bb1f3b03f21ef3b3b51f131f30c5f355135c1f53b33b8b3030b0b34b30dcdc1353a3f87f10103b03b5513b5556f80f53e4f3b13be4f3b080f3b8b3b03b03b0b0b3b4b3b10dcdc13b53ba3f30e13b51f1abab1c5f155115c1f51318b1010b0b34b1007cdc1153a3fe4f3b51f1c5f0e1097f15180f80f11511e4f180f011e4f18b1e4f1010010b0b070001ff004b10e4f1007cdc11e4f10531b1f30a3f331051fc5f1f5f0051f358b8b31c90001ff035300d01031ef008b38b0e051f0b0b04b0e01dcdc1353a3facee21ef229b9b2b268f2fbb0f2b4b24b9b2882bc0f650df2822cd2b4b9b0b0b0e2022df0e2a3f2b2ac7b9cfcfbfb9b9b2b2b0fed2bfb24b56f4bfbed9b2dbf5f2b8c0f28dbfb3bffb2ed8cd22b624b229b220b0b960001fffb28dbe40df7b2f12dffb95f2fbed2822a3f22340df2fbb0f2bacef21ef224b23b3b2b2c0f22cd2b0b0b24b2b02df1e23f21efb0f3b2bfbed22b2ac7b9c46ffb0e24bfb77f3b2b3bfbfb2ed3bc0f23bcd22b3b0e20b0b39ffb24b223b740df3ba02dffbb1f2fbed27b23b223f21ef22a0fa0f2b132f2fbb0f2b2bacee21ef224b2182b2c0f22cd2b0b0b24b20e122a3f87f0031ef21fb3bfb27b7b127b7b6fb4b3b13b3bfbc0f23b23b0b0b3b4b13b0e13b7ba3f20e12a0fa0f2b1abab1b0f2bacee21ef124b0e12b2c0f21cd2b0b0b24b227c0e12a3ffb3ba0fa0f2b1b0f12b1122b1ac7b68f1fb2114b195f12b1fbfb0e1c0f11cd22b12210b0b270001fffb24b12163b7c0e1fb127b2812a3f22b22bfc122a0fa0f2bb0f2b1fd2fba0f2b22b9c4bf29b22f21ef2fb82b211a0001ff2828cd2b22a0f0b0b1e21e122a3f 82))) (by decide +kernel)
def ZhH : List Zh := Zk Ze 256 9 (unB 63 0x140f060308070115402e0c06100e022a81a8180c201c045558103018403808ab402060308070115440a0c06100e022a8810180c201c045500301840903808aaf02060807010e1540040c100e021c2a88180c201c04568d0010301840380b02c020406030801114004080c06100222b050180c201c0445 15)
def ZqC : List Nat := [1,3697,2291,11862404,12234880,2669,4094,357,11853888,967,3949,2]
set_option maxHeartbeats 0 in
lemma ZqD : Zc Zf ZhH := capStepP ZqC (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 695 (unW 0x20e120e1b0f1abab1ac6031ef124b0e12c0f2b213dadf24b1e1ab1b1f17c1b0f1ab1e168f0e146f0e14b1a90001ff2e1ac1e12b137ced12cf114b4e17c17c11ab117b5e1a0f1b0f1e1ac7b1146f0e14b1e1a90001ff1e1c0f0e101f01f2b127c21daf114b0e17c17c11ab117c2df17b116b16b112a0f1621b0facee21ef124b0e12c0f222ba0f24b2e1ab187f0031ef3e17b7b117b7b1fb4b1e1fbc0f23b213dadf3b4b3e1ab7b1e12a0fb0f1fd21a0f1960001ff1107f12f21ef2e195f20e12b22a0f224e1ab131f131fb51fb0f1668f151fac7b1c0fc0f1156ffb14bd8f0e10d18c21ef11c0f1c0f12b232f55bdf46f4b21e151f151fab7b1e1f5f1ac11cf1ac117f11b0fb0f52f113bf1e1ac3e127c21080df1c6f1ac112b0e17c17c11ab117b1ff1df4e127c7c127cacee21ef120e12c0f69f12112b27c14b12abab1caf4b17c17c11ab31f3b7c11ac7bf5f1db2162f1131f61c0f1169f22b169f27c269f24b169f21caf3b1db224b173f1380df17ceb1df7c127b1e115f2ab1227cb0fac7b124b12c0f01f01f2b01f01f7cd60001ff12b111efb111ef4bff9df17c17cab5031ef17b14031ef4031ef156f12ce8df2ce8df2ab1ab17b17b0cf1219c17c1b0f2e18b8b00f19c0e14b100f11fc0e15d18b1e12b127c21c3f114b115d16b1c21ef117c17c11ab5e1d5fdb3031efc1f0d0d00f3630c5f00f3d79f380f0d355335500f8b8b3d372fc1f350353f00f3d3b7f34b03dcdc3353d3d00f3d5ffc3031ef080f80f0d0d00f0c5f4c00f03d0656f80f00d006b1f5500f38b8b3d3daf0680f3bf80f04c5053f000f63d0600b7f00760001ff004b3009c3dcdc4afc1f80f4c0533033bfd3b0c5f00f3b55ca0001ff3b5500fc1f5d5f3b2031efc1f3d3d3b3d3d8b3b03b53f00fb6f3b4b3d3b0dcdc3b3b53b 83))) (by decide +kernel)
def ZhI : List Zh := Zk Ze 256 9 (unB 62 0x810180c20047521e04060308011d400814180c1c047521e05060307011d4008180c201c047521e06030807011d4814180c201c047520406030807011d48180c9c201c047500206030807015a7c0810180c2004550020406030801157c0814180c1c04550020506030701154050180c201c0455 15)
def ZqE : List Nat := [521,357,3697,4094,14032960,11862404,10105220,967,2226,3949,2,2698]
set_option maxHeartbeats 0 in
lemma ZqF : Zc Zf ZhI := capStepP ZqE (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 780 (unW 0x3045f45f0d04c005d65d00d00232f4ffc21ef17f0db45f49f208b200db05d00d0e00b0bc60001ff08b026b9c929c3fc2b4fb4f45f4c1e0a3f226b66b20d2f5f205d35d0df4ffc21ef2e7f228b025d0d0b0b28b6b922b4fb4f20a3f2db45f45f9b04c08b22cf009b0c1f02f4f60ffc21ef0ccf45f60f0e05d00db8b0209b000b0b370001ff005d06b9c920061f2b4fb4f45f4c09bffd80a3f226bdb6b29b239f208b29bf4f2fc21efa90001ff235d028b9b0b0b25d6b902b4fb4f29bf9bf2a3f45f45fa0f1e101145f218b1e145f0115d11f4f60ffc21ef1010010b0b17f08b0105d16b56f90e1b4fb4f45f10e09bf72f30a3f226b16b2a0f162028b25df4f2fc21ef020b0b28b5d6b91b4fb4f209bf9bf2a3f212a0f1db20a0f2c60001ff9b0120260f21390001ff235d260f2002a0f0b0b2025d6b911b4fb4f209bf2a3f31051f163f0051f2fc21effc21ef160f038b300d01002fc21ef0fc21ef0051f0b0b08b006b911b4fb4f309bf9bf3a3f2a0f16b16b22e128b25df4f1fc21ef0b0b2018b5d6b91b4fb4f1009bf9bf2a3f9c17c1caf1e14b1c6fcc21ef119c14b155f14b13d3d0e195f11abf115d5dc0f14b11dc21ef12210b0b69f1d2f14b1e2f11dc21ef17c17c11abb4fab1159cc21ef14b12c21ef1e2f11a3f121fd20d0d120d1abab1b0f46f0d14bfc2155f212b0d0b0b2d2f12c21ef0d10dabb4fab991a3ffddb1fbfb0d1b0f0e16fb0d12117f124b16fbccf2155f1122b12db0d2210b0b4bffbd2f21f5f12c21ef120dfb0d12abb4fab11597b11a3f221e120e12a0f1abab1b0f55f2a0f0e14b95f21212bd2fa0f0b0b21991e1abb4fab2c21efa3f261fbfba0f1b0f1155f162ffb1a0f2daf1124b1e6ffb4affb0e122b1d2f0e2a0f210b0b39ffb21590df1597b12f12dffb112abb4fab112c21ef0e1a3f2b0f1fb12211fb2155f11e8f3b1fbfb1e14b122b3b2210b0b580dffbd2f2120e12a02dffb112abb4fab11597b17031ef0e13f21ef2 90))) (by decide +kernel)
def ZhJ : List Zh := Zk Ze 256 9 (unB 68 0x8180c201c046425814180c201c04642500008180c1c04602500814180c1c046025008180c201c0460250000814181c0438250000818201c0438250081418201c04382500008180c1c04902500814180c1c049025008180c201c04902500814180c1c0424a1008180c201c0424a100814180c1c0424ad008180c201c0424ad 15)
def ZqG : List Nat := [262,292,3827,10367104,276,1,2763,3949,11862404,2949508,1877,522]
set_option maxHeartbeats 0 in
lemma ZqH : Zc Zf ZhJ := capStepP ZqG (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 712 (unW 0xa6fb0fbc100fa1f1100fe50001ffa6f1128f4e21ef8031efe5f94fa1f01f101fa6f0e1faf2e100f97c12f1b4fb4f1901fe7f100ff5f00f9bfa0001ff28f01f01f212c50001ff12fb4f03f03f003f00bc073f0fc03f030001ff1e0a1f0a1f03f0094f0a1f0a1f00cdde0001ffcd21d03f202fc0260001ff0200da0001ff927c12f0b21ef255f55f03f03f084b00450001ff202622f5f20bc2072f282a1f20294f22cd2cdccf202760001ff0220912f12f2b4fb4f29202bc2f5f29b02200a0001ff28202294f2a1f2022cd2cd1201270001ff0272203f122197c12f2b4fb4f20920fd261f77056f0200fc7e7f00a1f0a1fa1f0a1f2700a1f004c02679f0e0bc0e073f9212f12f0a0001ff28900a50001ff2b4fb4f72f4c0770c3f273f727068f063f7fc00200a1f0a1f700a1f0a1f2a1f004c00bc021e061f927c12fa90001ff208900a50001ff2b4fb4f95f4c02622370001ff9b02204af28202a1f2022a1f200e2210001ff20bc20912f12f2092b4fb4f203f03f1e1bc0119d21ef03fed21ef00e1b111ef01e5f0094f1a1f0d79df01cd2f0001ffcd1103f211011016917c12fed21ef155f55f03f1084b10e5f20212162f20bc21fd28b111efe5fe5f02e5f94f2d79dfcd2cd62f202020912f12f1b4fb4f29e5f02bc1129b1e163f20e1b111efe5f94f2ff8df10d79dfcd1cd122e197c12f1b4fb4f109e5f00e2b0f61f26afbc8162f2819edf19edfcd01f2e5f94f201f6200001ff20e1b4fb4f2989901f201ffb22370001ff227720761df820a1f00e2b0fbc1120e161f21119edf19edfcde5f94f201f101fd20001ff127c11b4fb4f19919901f201f840001ff2170e1fb11661df0e1a1f0112261f20bc0fc2819edf01f01f622e5f01f01f600001ff6af201fe5f27d21ef7d21ef2ad21efad21ef202daf20daf227720561df8202bc0e20fd28019edf01fe5f01f01f720001ff6af201fe5fe5f201fe5f27c7d21ef2ad21efad21ef20261f1940001ff2271200461df821 91))) (by decide +kernel)
def ZhK : List Zh := Zk Ze 256 9 (unB 71 0x1a0206030807010940043c0c06100e0212dc0814180c201c0425d0102830184038084a00210060308070109440a200c06100e02128000081834201c042500102830684038084a0020603270807010940040a0c06240e02128008180c20481c042510283018409038084a0020506034207010940040c0610840e0212800814180c1c046425 15)
def ZqI : List Nat := [521,11862404,3697,929920,341,15347840,4094,967,2,3949,812,1]
set_option maxHeartbeats 0 in
lemma ZqJ : Zc Zf ZhK := capStepP ZqI (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 528 (unW 0x1198f1013f7b7b07b7b131f4a0001ff27b98f9b7b17b98f920001ff16b4d0001ff98ff90001ff7bb20df001f01fdbfa0fc3f7b31f230001ff12198f4b1c21ef7b1c21ef1c21ef26b16b21720001ff2027b29b7b17b0cd0001ff235d7b60f2002a0f27b25d0e91128b97b299218ab32f2020001ff89b1bd0001ff60f999bf12620001ff0cc29b8b0001ff01f21c21efcccc113f11940001ff117b7117b7b1cc9b7b17b16b11e71dfcc17b101a0f540001ff7b199198f11597b992720001ff22cc9b1c0001ff997706af0e01a0001ff2db370001ff729b0707200030001ff0ec0001ff768f1e0ca0001ff20e03a0001ff0a0f0031f0e0a30001ff20061f92fc27759008909022c3f22520001ff9b022020fc282002a0f20292299099216b16b23e17b27b7b17b14d0001ff215d60f11a0f2017b15d91109918b97b299db627bcc13f7b6920001ffcccc052f752f06b7b12d0001ffccd60001ff4b0001ff07bd8f9bc3f0140001ff9921cc1c21ef1c21ef98f99cc13fd20001ff11cc9b7b17b1cc152f152f16b071dfcc17b0e1a0fe40001ff7b101990e1597b1c21ef1c21ef98f992a20001ff29b52f8d0001ff91c21ef1c21ef87ba20df7b940001ff803cf80e056fa20df80709c7b27b0fb0001ffa20df8abf7b89b80e5fe5f820e89bf9bf29bfa20df87b89b7b17b0440001ff3e107b07b0109ced0001ffa20df3abf7b27b0a0f87b80e5fe5f821188b9bf7b9bf9bf29bfdb7ba6f7b656f07b1fca6fd30001ff4e21ef01f01f7ba1fe5f9ba1f01f5c0001ff2e8f7b560001ff7ba6f070db091a6f9901f1c21ef1c21ef611df2 74))) (by decide +kernel)
def ZhL : List Zh := Zk Ze 256 9 (unB 63 0xf020506030701096e040a0c060e0212e80814180c1c042510f028301838084a2051006030701094000040c1a0e021280081418341c0425102830193838084a002040308070109440a0806100e02128009240c201c0425102a48184038084ab020603080701095e040c06100e0212dc08180c201c0425 15)
def ZqK : List Nat := [521,11862404,15347840,3697,341,925760,4094,812,967,2,3949,1]
set_option maxHeartbeats 0 in
lemma ZqL : Zc Zf ZhL := capStepP ZqK (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 668 (unW 0xfb227122e6f1229b1022abab02b1820001ff2fb20821ac0001ff2802cd22a0f209922912997b7b26139ffd3bf87b80f080f7abab0c5f7bfc520001ff07b60f60f1391df80f60f60f077f00f7bebf9b220001ff60f460001ff992998160ffbf997b7bcc31f790001ff27b98f098f7013f7bfc960001ff98fc30001ff07bb20df3b0001ff98fec0001ff001f01f77f00f7bebf9bebf6100001ff277f98f1c21ef1c21ef263f27b2263f207b820001ff2060f209c0001ff285d027b29b25d0e900e299db77f2cccc013f7b6960001ffcc707b1c30001ff02b0001ffcced0001ff00f7bfc095f9b130001ff99298f1cc99770db0e0030001ff0ac0001ff78b0001ff2e03a0001ff09b00c20001ff0e02e0001ff5140001ff0b21ef7db21ef72c0001ff5050710001ff72f2662f7706af0e09c0f20001ff200ac0001ff78b0001ff2e063f00a90001ff209b00e20001ff0e046f9297f27789090227b27bdb202920001ff7b27b72129b01207b60f215e0001ff285d7b2a0f2025d912099029931e1240001ff0d50001ff17b17b39bab21ef117b1ed21ef1ebf160f171717b271df7b1ab21ef60fab21ef1010a0f01e30001ff07b0ed21ef1e1f060f1640001ff51f0e191710597b01c0001ff39960f151f0881360f80132f80fc8f10001ff89b017061f8f5f2360f8177881df2860f8008a0f808289197990899295e17b19b7b117b1ed21ef5e17b10b21ef1e101f01fa0f11540001ff17b1ed21ef1e17c1e17b2df5f21ef7b117c1ce8df2211721162f20e19b6e12201f01fa0f220e15f21ef5f21ef212f12f2197f202b2db510001ff229b212fb218ae0001ff282802cda0f0e299129124b929920e121abab12b810001ff11207f4e14e0001ff20e101cda0f221099129114b929980f180f1abab1c5f7b7b1a40001ff11350001ff117b60f9b7b17b1481df80f117b60f110100fa0ff30001ff7b11440001ff991990e1597b861df99 89))) (by decide +kernel)
def ZhM : List Zh := Zk Ze 256 9 (unB 62 0x50180cd41c04920140603120701248050180c201c072600204060308015c800814180c1c057201406030807015c80081a20201c06a6000020504030109400008100c200425002050403080109400814100c1c0425002054903070109402c08180c1c042500f0206030701096c0814180c1c0425 15)
def ZqM : List Nat := [1,327,3827,15347840,2243,3834,812,3949,9723968,522,967,2226]
set_option maxHeartbeats 0 in
lemma ZqN : Zc Zf ZhM := capStepP ZqM (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 672 (unW 0x9913f75f4b55f55f8f9df4b3d6b75fab3d3dc0f4b00f90fff8df104bc6f3b1575f5f1f5011554b8b59913f75f4b55f55f52f4b3d6b75fab3d3dc0f4b00f90ff19df104bc6f3b1575f5f1f5011554b8b5994b5b8f5f1f53db8fab8b51d01f01f54bb8f18f9df18f9df13d13d1993db8f0d30d4b58b506fb8f15f1f50d301f01f54b3d33d1152dfb8f1152f452f1997bed0df4b5b8f9bf1f51d59b3d8b597fb8f1ab54b9bc8fb8f9b19b52f152f13d13d1994b5b8f5f1f53db8fab8b51d01f01f54bb8f181adf152f13d13d19907cab080ddfce3df8f8dfce3df3d0aba79dfce3df1011ca3df1ce3df1152f52fcaf8f9df3d8f9dfdb32f7bd4fb1f62f7bfd66777b7660e7af0001ff7e1f63f7be1f663fe1f31f77f0df7291dfad0dff81df60f0e7e1f7d0df97f32f0e7d50001ff7ebf49f7be60001ff7b49fab21effd0001ff7b79d21ef7e1f390001ffe1f31f749f701f01f7be1f9d21ef1e0df381df9d0dfc71df60f0e77b7e1f6d0df63f2673f72f17fc3f2660e726db0e7f50001ff73a0001ff2dbe50001ff3a0001ff2dbfd0001ff7277263fe1f2c3f2231f2390001ff701f01fe1f22e0df2fd23bf277270e2fd87b61ff90001ff9b07b860f60f00707b7697f0e09b120001ff9b0db60f60f07b191df7b8ab21ef60fab21ef070ae8df7ab0063f7b095f809b00510001ff0e1f060f073f832f270001ff077095f860f0080cf27b119b17b77b2117b10b21efc50001ff0b21ef719b13d117b20b21ef10f0001ff0e1ab1217b20b21ef2101f01f9b21810001ff721790001ff11712812f112f22fbfb9b27b29cd60001ff0fbed2bfbed9b27b2083d3dfdc30001ff86b0001fffbec0001fffb2edab87b263f2cd23bf29b22c10001fffb287b231f68f231f2fbed280e2fb29b17b1fbfba0f17b1abab0112b11a0f27b1013d3d040001ff116b0001fffbec0001fffb11ab17b22a0001ff1cd212a0f21c10001fffb217b27b131f72f0e1fb128122dbfc229b231f202b2820001ff2fb9b203d3d828691df28ab02cd229b2e2 93))) (by decide +kernel)
def ZhN : List Zh := Zk Ze 256 9 (unB 62 0x810180c2005ba00205060307016e8050180c201c05ba000020504030124800814100c2004920020443030801248008101828200492002040603120124800814100c1c04920022c060307012480081418341c0492c1406030807012480081834201c0492002060a0807012480081984201c0492 15)
def ZqO : List Nat := [1747,2763,262,1,2291,10104960,2084,3053,3047,3704,357,3949]
set_option maxHeartbeats 0 in
lemma ZqP : Zc Zf ZhN := capStepP ZqO (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 529 (unW 0x999d9d12f12f051f051f8b8bcb15f018b2bb7f041f18b12b12b0100d1b7f4ab1ab8b48b1997b2dcdc8b09b8b09b8bcb8a1df01ab2b8b9b0112b12b8b08b109b19b1ab1ab1199fe21effe21efdcdcbc8b08b0ab8bcb2bb6f041f18b122b12b0b6f1b6f1ab1ab8b18b0e1999d21ef2e0df9d9d20d1312cb0110d16015a1df002b102001e1f0392df106f1082df2017101991e0df29d9d12f12f0dcbcb10d23112cb1cb112bb7f21f8df101120e1999d9d12f12f0d130d21c0fcb03f2155f2bb7f241f101120e1999d9d12f12f300d0d3c0fcb5a1df0315ddf2be2fb7f041f00f5f3e2f0e2f0242df030e0999d9d996b75f0d6b30dc0f7a1df75f155f00fb7f370bdf10c6f1158b563f75f15f1f5011599ed21ef89d9ddcdc51f9b151f09b09b11211ab1ab2b9b0179df179df00e109b19b11cf0001ff110111e9dcdc75f175f16b55fbc16bc0f7a1df75f1ab00f0c75ff9fd79dfc6f115090f1575f551f1f58b599fd0df2dcdc109bb0f9bc0fcb6a1df00ab2b09b0d79df21d09b09b1e04a0001ff9fe21efdc0bc1d5fab41f213b09912f12fdcdc07cb0f10e0abc0fcb2b7c041f10d79df110100e19912f12fdcdc07c51f19b0a0f15ddf107c0abc0fcb2b7c041f10d79dfd79dfe2f11e9f0e9f101e2f1e2f49912f12fdcdc07ccaf10e0abc0fcb2b7c041f10d79df110100e1 62))) (by decide +kernel)
def ZhO : List Zh := Zk Ze 256 9 (unB 66 0x224081820481c043a020506081207010e808b01820481c043a027806081207010e8081a2020481c043a0206ca081207010e83c081822101c043a00890206080701aa800000814181c048a0000020608070122800081418201c048a00020506070118228000818201c04608a0000020406080125800000818201c0496 15)
def ZqQ : List Nat := [262,2763,513,3949,1859648,3047,321,3053,15347840,1617,2746,877]
set_option maxHeartbeats 0 in
lemma ZqR : Zc Zf ZhO := capStepP ZqQ (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 349 (unW 0xdc7cf1f3b10419df4111ef7e0dfdc229ba0fcb3cb3c8f02b1dfdc90facc8f133f9fbcdc6bacf1f4c1ce8df0d308f5dff1f8121efdc6b2cbcb1f1f0bcce3dfbcdc6bacf1f14c6b1910001ffdcdc7cac212b7cc0f4b44b070bdf1679df2b679dfae5dfdcdc7c7cbc419df7c7c806dff1ff1fbc4b4b806df419df0bca86df806df08bcb11706df1806df1014b14111ef0af4111ef4111ef65e0df04f04f4b261f009b0e0c0f0cb031f3e02b0e04b0e09b4e09b0e0dcdc007c04b22b1df5e0c0f0cb0e02b3e04bae04e0df2dcdc260a0f262f9b0e0cbcb06b1df0e0cbcb002b2e0a0f2e0a0f003e0df204f04f4b9c09bc0fcbcb4bdb0e02b41f0e09b021d09b09b009bdcdc07c4bfc04b0c0fcbcb4b02b041f004b021d2e04b04b0e04b9d9ddb1e00d04b73f38b0cb060fd1e02b09e3df0e2f000d00d1e04b0e00d008b00dcdc007c04b61f39b0a0f00ba1df1e07c08b0cb0e02b07f3df0e9f1e04b09e3df0e2f1e051f008b2e0 45))) (by decide +kernel)
def ZhP : List Zh := Zk Ze 256 9 (unB 63 0x140206270807010e80040c80100e021d000818d0201c043a001036684038087400206cc0807010e80280c106a0e021d50081820d41c043a00103041a838087400206082907010e80040c11960e021d003c0818481c043a001028309038087401406081207010e801e0c10240e021d50081820481c043a 15)
def ZqS : List Nat := [3053,2226,3957,513,2113,12984384,3949,321,10,1747,1859648,10104960]
set_option maxHeartbeats 0 in
lemma ZqT : Zc Zf ZhP := capStepP ZqS (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 428 (unW 0x87f21215f3dadfc0f8bc0f8b5d5df4f1af008bbcabc1f7c00f400f137c17cc0fc0f1c1f8b8b4100f138b1100f30c10c11c0f1113fbc3abab1f1f173f7c9c7c17cc0fc0f146fc0fc0f4114af148b11a10df0c10c11c0f113fbc4c1f1f07c2b12b1010af0af2b100af00f01410af12b00c10c10af10af11cafbc010af14c7c4c10af0af14c0af0af1100f4c148b100f4c0c10c1e14cbc4c1f1fac3b290f90f000f90f8bc1f090f00f0e90f090f01d90f13fbcbcf1f4c087f3b3b090f390f0bc90f7cac1190f00e1f9f100f38b14100f3110c10c1113fbcf1f4c161f7c611f5f4411d4f100f3114100f3110c10c1113fbcf1f4c14c7ccaf1caf4ccaf1caf14c100f3114100f3110c10c11caf52f4c4c1ee21efee21ef3b7c3b7c7cac62f4b8bac17c1dfc0f4b11a2bdf1c6fac3b70bdf1d2f4b1f1f3bacbc0af4b7b8e0dfac3b290f9b90f9b09b00f8b49f90f3c1f0c8f00f0ec8f9b0c8f0c8fc8f13ff1f3b1dfbcbc9b4c0ac3b290f90f000f90f8bc1f090f00f0e90f090f01d90f13fbcbcf1f4c0dc0001ff127c2ac22b00f2ac112b100f296bdf1c6fac28f1cd2b113fbc2accaf2bb6f3b3b390f0bc 54))) (by decide +kernel)
def Zfs : List Zh := Zk Ze 256 9 (unB 63 0x140f060807010e80282e0c100e021d003c5c18201c043a005810304038087400c02060807010e80c6040c100e021d03380818201c043a0010f0304038087570205060807010e8004580c100e021d00084018201c043a1028803040380874f0204060807010e9e04f00c100e021d0050189c201c043a 15)
def Znt : List Nat := [3053,513,3697,3949,2669,2243,1859648,967,12984384,877,2746,10]
set_option maxHeartbeats 0 in
lemma Znu : Zc Zf Zfs := capStepP Znt (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 482 (unW 0x580df2a031efa031ef20012b6f10ac3b123202c0f22b0200e24b22b2abab04bdcdc3f21ef3f21ef0404087f10852558b1df0d5f0408b0000f3e04b00e6ddf0abab050480df1dcdc9031ef9031ef41487c37cab1df1181bf143ac1100f12b314b11e6ddf0eab2b4b1f50001ff2a3fa3f2a0fac3b0e2482c0f0c20c222b224b220202b4be50001ff3a3fa3f051f2551350d5f0e08b00c00c0000f004b3e0e6ddf50b40001ff1a3fa3f27c7c127c8b25d28b10c10c112b214b15d2abab14b5da3fa3f07c7c107c155155101410c0f0c10c0e1014b10abab1abab152f52f5679df440001ff2a3fa3f26b16b0a0fc0f8b08b5d08bf4f0e02b0c00c008b08bc0f05d1e08bc0f5ddcbe0dfa3f218a0f268f89bd5f431e0ab0a3fa3f0090f190f1ac46f25090f055190f5516b34cc1df90f38b5f9f00f0cf9f0c0ef9f41ff9f5f9ff9f13f4c090ff1f5a3fa3f90f7cf9f7c7c1ac11501155190f557c6b140d90f51f8b5100f0c10c190f7c41f151113f4c17cf1f59e0dfa3f2a0f20c8f9b790001ff90f090f4b1df280df9da3f21351facc0f82430dc0f0251f2ab9a1df180dfa3f212bce8dfac4b0d02ab2b8f5df3f21ef3f21ef26bdb1df6b0b6f0b6fc0f8b08b5d0f4f0e02b2e08b08bc0f05d008bc0f5d 58))) (by decide +kernel)
def Zft : List Zh := Zk Ze 256 9 (unB 55 0xf02040608010eae04080c10021d0878101820043a10203138400874204060812010e80040a080e021d2c0814181c043a78102830380875702050607010e843c0a0c0e021d081440181c043a10283138380874205040807010e96280c100e021d305018201c043a 15)
def Znv : List Nat := [3697,513,3053,2243,2279,9723968,967,3949,877,2291,13250688,10]
set_option maxHeartbeats 0 in
lemma Znw : Zc Zf Zft := capStepP Znv (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 590 (unW 0x780df29920320d0d020dac79f24b7a0001ff22020222b22b7f24b2abab02ba50001ff0d0afdcdc990010d5f1000d10051f255330e515a0001ff032e000f0e0b7f04b0abab0e6ddfba1df0051ff1f991b0df226bd4f6b5d00d8bf4f0032f0202b2e05d0b7f0c0f1e05d05d0d8b9912f12f5d051f26b73f6b0e0100d018bf4f0132f0202b05d055bdf2e0c0f5d05d51f008b996b90f0dac9c28b573f90f3530cc1df90f30300f33b7f41f353030313f30df1f552f52f4c0997b4f0df8579f09b00505060e0fc1df05050e02b0e04b0e09b0e1f4e0f1f1e09b09b2e0930df2992f0df2ac2cf229b2084b3d1df28020222b24b29b220202b0af29b510001ff2991f0df22010ac1229b102a0f2084b1d1df28020222b24b2a0f22abab02b0af2a0f04f04f997b0f0df255370001ff8509b9b009bd5f005050d1df4e000f04b09b0e0abab0e6ddff1f09b09944f27b226b79f6b8b09b5df4f00fc1df0e02b2e0c0f09b05d1e08b09b5d997bee0df99acdaf290f9b90f9b9b06b8b5c1f072f90f4af90f00f41f90f590f090f01d90f9b90f13ff1f5daf54c09b997b212f12f8b0a0f26bdaf6b040409b015df4f043af0e02b0c0f0a0f2e05d8b0a0f005d99de0df851fa0f4048309b013020d043af22e02b055bdf0a0f1e0e1f0e051f0a0f0a0f1e0f50001ff299ac3b0e203b24b020222b2b6f24b220202b0af950df3b99255bb1df3b50d5f0e05052e000f0b6f04b3e0e6ddff1f0 67))) (by decide +kernel)
def Zfu : List Zh := Zk Ze 256 9 (unB 62 0x81834201c04620020603120701188814180c481c04622060308120701188008180c201c073e00205060307017680000814100c049a002050403080126803008180c20049a017020603080126bc0810180c20049af02060308070126800000081410043a00002050408010e803008101820043a 15)
def Znx : List Nat := [3697,2243,2226,522,1,13250688,3053,2084,967,1739,1859648,3949]
set_option maxHeartbeats 0 in
lemma Zny : Zc Zf Zfu := capStepP Znx (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 476 (unW 0xdcdc07cb0f2baa0001ff002b0c0f02b0e041f0e0cd2cd16e010104f04f75f7c13f75f55f55f52f6b75fcbc0fc8f00fc8f94fc8f70bdfc8f0c8fc6f3b2515f1f55fa1df0c8f058b5ef0df04facd4f9b52fba0001ff41f029b601dcac52f41f022b1dfc8f101dcdcb8f7cb0f2b5b8ff1f2bb8fcb8bf9f2bf9f94ff9f01f01f501f00b8f110c40e0b8f1347bdf0df04f04f2b5b8f9bb0ff1f1d9b2b8b8d1dfb8f1cb12b01f01f5e5f9b94f1d01fb8f9b19b1e17bcf0df9d9d2bdb62f7d1df02b05d00b0f3e0cb0cb0e02b1e09e3df0e094f0e05bf02b02b060f2e0ea1df0e06af0df9d9d2b32b5d0b0f0cb0cb2b8a0001ff2b35d05d1e02b09e3df0094f2e032b12b201da1df00b52df20010b50df30cb0cbdacdf5d535ba0001ff03f1f9e3df0e01bf094f041f05d5f11bf06008b1dcdc07c0ababcbdacdf5d5359b0a0ff1f9e3df0e01bf094f041f0501d5f11bf4ba1df008b1980df9d5d3abcbac5dba0001ff028f9e3df70bdf2132baa1dfa8bdf880dfdcabaca0f5d35d028f70bdf9e3df2132b9a1dfa8bdf27b7f0df9d9d2b31f73ffc2b0ccf0e1f02be1fe1f0e1fe1f00caf4c04c63f00ea1df065f0df9d9d2b2f5f32b02402b63f2b256f33bf200e1f02be1fe1f02e1f00e1fe1f00e1f2caf4c0263f00da1df04c200a50df39d9dd5f0e02553358b0dbf032e000f0e041f051e0e6ddfca1df00f1f 63))) (by decide +kernel)
def Zfv : List Zh := Zk Ze 256 9 (unB 63 0x2060d08070119840a0c1a100e023300081828201c04660010203018400bcc00205060307017980040c06100e02f300000814100c046200102820184008c4002050403070118ae040a0c060e0231000840180c1c046210288030183808c400205060d070118ae040c06100e02310840180c201c0462 15)
def Znz : List Nat := [3697,2178,276,10104960,327,2084,1,3949,967,877,5529664,522]
set_option maxHeartbeats 0 in
lemma ZnA : Zc Zf Zfv := capStepP Znz (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 458 (unW 0x12f12f0b0f2b507c03d2bb7f055bdf1b5dfc0f28f10e5f01f001f01f501f0101d2f1d2f13d13d1701df12f2b2b9b540001ff28f01f01f2121d3d12f12f3dadf3dadf0c5f51f2b507c8b12b0d051f08bcb28f10e5fe5fe9f01f001f01f501fcb41bdf041bdf101d2f1d2f1eb0001ff1149d9d12f12f3db7fb7f00d00db7f8b8b15f020d8b000d00db7f94f041f08b21000d00db7f0b7f40e08b08b17b28b08b03d8b7e1df0e041f08b094f00218b08b0e011e0112f12f08b07c8b3d0d051f8b0094f041f08b02110c40e08b08b0c046501df9d9d2662ffd0c0f2003f055f26001e1df0e1f0e1f41fe1f00e1f0094f0e1f0592df28d1df1d082df2007232f01b1df0401df29d9d12f12fb7f6b7f0b5ddfb7f2b7f628a0001ff2020239bdf20294f2e1f202212016b1df0272203f12301df89d9d46fc0f055f00140001ff0c0f2c0f1e041f0e094f0e1f0e0810010e0422df02010201df17fabd5f74bdf6062bdf41f3d21803d175f75f13f55f3d6b3d3dc0fb1f75f140001ff4aadf90f6b70bdf90f075f94f90f90fc6fce0001ff25090f0515f1f550b1df8b5001dfac46f3dea0001ff4aadf41f02015b1dfff0df256f03dc0f72f001b5df041f3e021d5e012fabf5fd5fb7f74bdf062bdf41f3d218003d412fac0c8f7c3dca0001ff4aadf041f2014b1df75f1 61))) (by decide +kernel)
def Zfw : List Zh := Zk Ze 256 9 (unB 62 0x50180c201c058a00204060308015d800814180c1c057601406030807015d80000814100c0466002050403080119b00810180c20046621e040603080119893010180c20046600204060a080119800814100c1c0466b02050603070119887814180c1c046624505060307011980081418341c0466 15)
def ZnB : List Nat := [1877,2279,1,2698,10104960,2,3053,2291,3047,1884,2604,292]
set_option maxHeartbeats 0 in
lemma ZnC : Zc Zf Zfw := capStepP ZnB (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 420 (unW 0x9912f12fdcdcbc87f187f287fab287fe5fe5fcde5fb6f94f21d79dfcd2cd12b6f1b6f1ab1ab1e1999d9d12f12f051f051f52f1df01ab28f153fb7f053f453f10100d1b7f40e1997b211df04f04f507f07f09b0bb5df9b2f1df019b28f153f4f3df9b0153f153f12107f007f9b19b1e199b031efb031efdcdcbcbbcdf507f00121efab0b6f53fb6f0153f053f1087f1b6f3e1997bf01df9d9d65161fc00e1601be1df028fe1f0e0e1f001e1f0d82dfd8f8d1df138fde1df017101996d01df9d9d12f12f0d10d6f5f11310001ff11ae8df1ab28f10b7fe1f0120d10d30e1c52df1106f11c50df99d12f1bf046f50f1df196df10d93b0df9d12f105df4f4d0001ff28f215d0d8b9e20001ff9d12f01d31f28f10d999d9d12f12f62f00d0d55ddb0c20001ff8bab28f00e2fb7f072f01d000d00d00532df3997bc01df9d9d04f04f507f9b9b10bb5df9b09b11940001ff0e128f104f3df9b001f01f018107f007f9b19b11622df11011a30df9b01df04fac07f01f1df28f07f9b92b0df7b04f107f0f4fc7f28f218b07f9b5d9540001ffa01df04f07f0ee1df28f107f9b996801df04f04f507f07f09bb0fbb5df9b5ce1df009b28f004b4f3df9b001f251d507f007f9b09b1e0 57))) (by decide +kernel)
def Zfx : List Zh := Zk Ze 256 9 (unB 63 0x1406030853070180040a0c070a0e030008180c22141c06001028301b78380c0140603086f070180040a0c060e02a50050180c201c054a0010301840380a9400204060308016c80280c06100e02d90008180c201c05b2a030193840380b8c2060327080701718004080c061002c5000814180c1c058a 15)
def ZnD : List Nat := [1747,2734,2698,1,3949,10104960,3053,2,2226,2279,357,12984384]
set_option maxHeartbeats 0 in
lemma ZnE : Zc Zf Zfx := capStepP ZnD (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 537 (unW 0x99dcdcbcbc2bbc2b50bc02b12b087f1b6f1ab1ab15152b12b0ab1ab515e5fe5f53fe5f94f00e01f0101f1997b23a1df28b09b52f0bcbc9b22b12b04b04b09b09b10e0e2f6e3df04b422df00e2fe2fab19edf01fd79df9b94f001f01f0001f0992a1df207c52fbc8b0bc22b12b17c0c7c41e04b0c4be2f0e2fe2fab6e3df04b19edfd79df94f00e01f4001f0997b28b09b52f0bcbc9b12b12b04b14b09b19b1ab1abe2f6e3df14b322df01e2fe2fab19edf01fe5f9b94f001f01f0101f199bcbc8b0bc22b12b0b6f1b6f1ab1ab14b14be2f0e2fe2fab6e3df14be5fe5f94f00e01f0101f199411df29c29b52f2bcbc9b4bdb28ab0e29b94f0e212029b09b10022199bcbc3b2bc2ab4b2294f1e2020100221219927c52fbc3b2bc2ab4b2294f1e20c10c400220c24999d9d2b00d52f2b00dbc2b55603bc28f053f00d00d94f0053f053f1000d00d040e02199bcbc2bbc2b50bc2b0ab528f053f094f0e053f053f0e010e021019907c52f2bbc2b50bc2b0ab528f053f094f0e053f053f0c10c40e0210492b42fb6fab5d5df4f28f01fbc215d942f7cab5d5df4f28f01f0bc215d999d9d20d52f1d0dbc14b3f1df21bc10ee5f0d94f20e12149bdf249bdf1bc4bc0e199311df2129b52f2bcbc9b4b3f1df21ab1e5fe5f9b94f2d79df112129b19bbc1bc0e1 61))) (by decide +kernel)
def Zfy : List Zh := Zk Ze 256 9 (unB 62 0x2c14180c481c0600f050603120701ac0814180c481c0621e05060312070180090c180c481c0600205060d120701802c180c20481c06b14060308120701b050180c20481c06002060d081207018814183420481c06002060a081207018050180c22ac1c06002060308ab0701800814180d4c1c06 15)
def ZnF : List Nat := [521,3697,3053,4094,1859648,2178,3949,2,3047,321,276,15347840]
set_option maxHeartbeats 0 in
lemma ZnG : Zc Zf Zfy := capStepP ZnF (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 410 (unW 0xd30df2e11df204f04f13f21cfac2ac22bb0f2b6bac1032df2882b6bc6fac0b0b2cd2ba80df1d11df2dcdcacac212113fab1cfac2ac22bb0f2b6bac1f22df2112b6bc6fac0b0b2cd2be30dfc11df04facfcbcd40001ffe22df0b4b0df7b04f6bacfc65df4f35d0ba3fa3f04f04fc6f1275f4f3df13fbcf1fd40001ff4f3df0014b75f4b4b4f3df55f4b6b8bc22df75f1c0f4b6bc8fc8f0b0bc8f04b6a11df04f04fac62cc6afbccc0706bf40001fffa0001ffcc2cf4b0001ff06bdbf3b1df01d9c2dcdc13f22acacb6f1cfac22bb0f2b6b33bdf253bdfac112b6b0b0b2c6faccd2bc30dfdc2dbcacb6f87f33bdf0bd50dfdc5c0001ff8bac87f1bf33bdf00bdcdccc6afbcac11cc7ccccc1716bb7fcc55bdf0e16b2b1df101911dfdc229b2a0001ffdcdc3dadf3dadfccc5fbc51fac11cc7c8bf40001ffcc11f2f116b0d351f35d5d8b732df1146be9f3101e2f63bdcdcb0fbcb6f4b4b2b0b6ff1f02b02b0b6f0b6f10e08b28b12b02b53bdf053bdf08b053fb6f0b0b04b0e00a1df3dcdc0b0fbc4b4b2b07cf1f02b0c2b10c40e08b28b12b02b0d051f08b053f0b0b04b4007b811df1e04f4b4b2b0b0fbcf1f012b12b8b28b1011ab1ab2b12b8b1622df01153f4b0b0b0011 57))) (by decide +kernel)
def Zfz : List Zh := Zk Ze 256 9 (unB 62 0x3050180c20cc1c06014060308330701802c50180cd41c060140f0603350701802c08180cd41c0600b060308350701ac50180c20d41c06c1406030835070180003c180ca41c060020506032907018050180c20a41c06002050403120701802c50180c481c060140f0603120701802c08180c481c06 15)
def ZnH : List Nat := [521,3697,3053,4094,2226,1859648,2,3949,321,967,15347840,2182]
set_option maxHeartbeats 0 in
lemma ZnI : Zc Zf Zfz := capStepP ZnH (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 421 (unW 0xf50dfdc9c3b3b000fd5f00bdcdc13f6bac0001ff3b16b24ff1f0016b16b24f0e100f6b24f0e16b00f0b0bbb1df101ef21efef21ef04f04ff1f3b1cf42f4b55f55f8f9df4b8b142fc0f4b3bc6f0b0b3bd2f4b6031ef6031efdcdc3b13b11cff1fab42f4b55f55f8f9df4b18b42fc0f4bc6f10b0b3bd2f4bee21efee21ef04f04f3b9bf1f3b1cf4b4b1142f4b55f55f8f9df4b8b142fc0f4b3bc6f0b0b3bd2f4b9c2dcdc13f6b26b21cf22bb0fb0f8f9df2b00f6b2112b6b00f0b0b2c6fcd2b040dfdc302df8f9df0be50dfdc202df8b8f9df1bf00bb80df1dcdc360001ff17c1f1f1ab0e1d60001ff11b0f1100f117f0001ff2e12b1100f13b3f10b0bab1df1cd1e16021df04f04f6186b24f9b9b6b13f6bf1fe40001ff9b0116b16b24f9b19b1100f6b18d0001ff24f0e16b00f1a0001ff9b0b0b830001ff01dcdc13f6b9c0001ff3b16b24ff1f0016b16b24f0e100f6b24f0e16b00f0b0b8b1df1017bf11df9d9d04f04f86b00f9b9b6b113f6bf1fe10001ff9b39b39b19b52f152f100f100f6b16b30e1eb110116b00f9b0b0b30131ef21efef21ef04f04ff1f3b1cf42f4b55f55f52f4b8b142fc0f4b3bc6f0b0b3bd2f4b6031ef6031efdcdc3b13b11cff1fab42f4b55f55f52f4b18b42fc0f4bc6f10b0b3bd2f4bee21efee21ef04f04f3b9bf1f3b1cf42f4b55f55f52f4b8b142fc0f4b3bc6f0b0b3bd2f4b 64))) (by decide +kernel)
def ZfA : List Zh := Zk Ze 256 9 (unB 62 0x8781828201c06f0204060a080701800819dc28201c0600002066108070180090c1984201c06002062a27080701800818349c201c060140603d00807018050180e98201c060140603400807018050180cd0201c060140603ac0807018008180eb0201c060140603480807018008180e18201c06 15)
def ZnJ : List Nat := [521,4094,3957,2226,2178,262,12984384,2279,3949,967,10104960,877]
set_option maxHeartbeats 0 in
lemma ZnK : Zc Zf ZfA := capStepP ZnJ (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 537 (unW 0x999a0001ff336b16b0a0fc5f51f8b9b0a0f8bab30a0f0f4f1e0e9f0c0fe2fc80df99d31351fabac4bd8f3430d4b9907cf2f1a0f0a0f4c5f51f15ddf8ba0f0a0f8b8f8df01f2f07c0cbcb408bcbcb0e9f0e08b15ddfe2f99007c1010015100100ab13d110013d011cbcb51013e04b1e2f0199210e9fe9f4b140001ff0e04b4b104b4b104b4bab3de2fe2f01bf0001ff003dc0fcbcb4b2e04be2f9907c16b16b07c17c0ab1ab8b08bab3d01b5dff4f11001c0fe2f9907c16b16b07c17c0ab1ab100ab3d01b5dff4f11001c0fe2f9913f06b16bc1fb6f1b6f1ab1ab15c1ff1fab15513dd5f16bc1f3d3d13d5156b0b0bc1f01c0f3d19913f6b7afb6f1b6f0e1556b7aff1fab15513d3d16b7afabf3d3d11cbcb56b42f0b0b601c0fe2f9913f06b16bc1f87f1b6f1ab1ab15c1ff1fab15513dd5f16bc1f3d3d13d5156b0b0bc1f01c0f3d19913f6b7af87f1b6f0e1556b7aff1fab15513d3d16b7afabf3d3d11cbcb56b42f0b0bcb1df01c0fe2f993f21ef3f21ef202010023b20afab3d2abf2cbcb1cbcbd2f0b0b2022e2f997d21ef7d21ef27c20c10c40023b20afab3d2abf2cbcb4cbcbd2f0b0b20c22e2f993f21ef3f21ef21211ab1ab120afab3d2abf1cbcb1cbcbd2f0b0b2011e2f997d21ef7d21ef07c2110c40e08b08bab3d0abf0cbcb4cbcb00b0b00c00e2f 61))) (by decide +kernel)
def ZfB : List Zh := Zk Ze 256 9 (unB 63 0x21e062a08070180040a0c54100e030008141034201c06005810306840380c06d02060d080701801e040c1a100e03005c081834201c060010f0306840380d70205060d0807018004200c1a100e030814401834201c06001028205040380c00c02060a08070180ae040c14100e03003c081828201c06 15)
def ZnL : List Nat := [521,4094,3697,276,5529664,2291,967,262,2698,2214,15347840,877]
set_option maxHeartbeats 0 in
lemma ZnM : Zc Zf ZfB := capStepP ZnL (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 491 (unW 0xe00001ff29926b16b02bfb5df8b08b3d01b5dff4f2e08be2f921df299210121ef0121ef02b1e0fb5df2030001ff9b01003d0cbcb1d42df001b5df0cbcb0e0e9f0e0e2f821df89d9d10121ef0e0fb5df08230001ff09b01004bf02b7f0100062df21e055bdfe9f2e0140df29922bfb5dfacbf1df1e2cbcb13d3d821b5dfcbcb4b022b2d2fe2f990e07c5df10fb5df52f2551556af052f052f1b5df1b5df013d3d001b5df1b5df52fcbcb500b0f05e2f850001ff19927c7c122abab12bfb5dfac11221cbcb13d3d121b5dfcbcb4b012b2d2fe2f990100abab10fb5df15511500d5f1103d3d13d5150153f053d16b0df29926b16b0fb5dfaf1df003d01b5dff4f2e0a8bdfe2f621df92180121ef0121efab2630001ff89bd5f3d163d0990121ef0121efcc0121ef0121efcc16af71fb5dfac115011551cc557ccc53d6b3d3d11942dfcc11b5df1cbcb56b01e9f4b1df51e2f421df920121ef0121ef20cc9bcb3d842dfcb6221df9d9d51f340451f0030001ff309b01003030d04005c31e055bdfe9f2e0160df399051f00f51f355135112df038b31bf0e00d03dadf0035050053f3dadf050099040a86df1051f52ff2f551f2f508b8b52f80f80f0480f0052f052fcbcb500e6ddf05e2fd80df199fb7c7c1fbf2fabab1f2f51fac11fb15ddf1cbcb4042df11fbfbcbcb4b012b9a1dfd2fe2f 63))) (by decide +kernel)
def ZfC : List Zh := Zk Ze 256 9 (unB 55 0x23d060308070156280c38100e0300501870201c06581030e040380d402061c0807019e040c38100e0300081870201c06102830e040380cc14062008070180280c40100e0330081880201c06a010310040380d702062008070180040c40100e03000818a8201c06 15)
def ZnN : List Nat := [521,4094,3697,3053,2604,967,1859648,3949,2,2226,15347840,292]
set_option maxHeartbeats 0 in
lemma ZnO : Zc Zf ZfC := capStepP ZnN (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 502 (unW 0xe13cf1fb17c1b0f11b4f11bb4df17c11ac7b117b111e0001fffb117c114b3e10dfb51f17c0e1c0f11cd0e101f1ce8df27c210b0beb1df1d2f1e1340df2dcdcb0fac3b224b203b2c0f02cd2d2fdcdcb0f1e02556b302df1e05000f4e0c0f00cd4e051e0240df2dcdc2a0fb0fac3b224b2182c0f02cd2d2fdcdc87f12e025512552d05010e0c0f2e05f80df1dcdc27c7c127c2abab1b0fac1124b0e12c0f01cd2d2fdcdc007c1b0f01001556b100105100f1100101c0f11cd012e050101a21df2dcdc26b16b0a0fb0f1e0a0f26be20001ff6b9b010000f01052df1e0cd00a0f0e0360df3bdcdcc5f00f3b55db3b5500f05d5f1e08b0e053f00f050dcdcc5f1e03b556b202df1e05000f4e08b00cd4e051e0260df3dcdc051f51f00fc5f00f355135500f0500fd5f1e08b0e053f00f050dcdc87f12e03b5513b55ad05010e08b2e051edc07c7c107c7c00f0abab1c5f00f155115500f05d5f11018b10153f00f051dcdc007c1c5f01001556b100105100f11001018b11cd012e050101dcdc007c1b0f01004b1556b100518b05100f11001018b151cd012e0504b101 52))) (by decide +kernel)
def ZfD : List Zh := Zk Ze 256 9 (unB 60 0xd808180c201c0616408180c201c06008b8180c201c0600a9c180c201c0600914180c201c0600858180c201c0603cb0180c201c068b8b0180c201c0602c40180c201c0600930180c201c0600a1c180c201c0600b4c180c201c0600b48180c201c0600b44180c201c0600aa0180c201c06 15)
def ZnP : List Nat := [521,3053,3697,4094,2178,3949,2734,10104960,2,967,12984384,321]
set_option maxHeartbeats 0 in
lemma ZnQ : Zc Zf ZfD := capStepP ZnP (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 565 (unW 0x61f29917c7c0c27c7ccd4020cafcd7c20c20ccdc6f3b227c4b248cdb7f255bdf4b0c2cd27c0b0b2d2fe50001ff39917c7c0c07c7c53f40e0e6ddf53f7c21353f07c0453f00d051f0c053f07c0b0b099cc0df316b16bc1f51f13f403155bdf0e1c1f51fd5f16b0d351f116b0c355bdf0b0b311e9017af6b16b7af87f16b13f6b4155bdf16b117af55bdf16b14b7f7af55bdf6b10c1d55bdf0b0b0c1df990d0df22b12b0c2a0fb0f4021a0fd2fd2f2b12d2fd2f41bdf0afd2f2b1449bdf269bdfa8bdfd2fcd0c2a0f0b0b2d2f1996010001ff01db124f113f40960001ff11840001ff11024f1124f1f1f6b14652df24f116b0c1d24f0b0bfb1df1090df1992b2b212113fabb0f2b12b22bacac12acac11cfac6b12b452df21ac16bcd2b20b0b2c6fac9bc0df96bc1f802dfac8bc1f6b130b440df2992a0fa0f2b13f2b0f2ba0f2b12bacac12acacb6f1cfac6b12b33bdf253bdfac16bcd2ba0f0b0b2c6fac9961f312b0c2b051fb0f400141bdf2b11051f2b12b0d051f1153f0c055bdf0b0b0199e91df212b12b0e9fb0f4001e9f2b8b14b4b0c051f4be2fe2f2b0d051fe2f6e3df14bcd0c055bdf0b0b08b199cd1cd0c2e9fb0f4021e9f2b1d2fd2f10c241bdf4b2b1449bdf269bdf4bcd0c220b0b2d2f9953f153f0c051fb0f400141bdf2b8b8b11051f2b140d051f53f0c000b0b099cd1cd10e9fb0f4001e9f2b0e8b10c051f4b2b140d051f4bcd0c000b0b08b9901b8f1b8f1b0f4112b0b8f11b8f12b14152dfb8f16b0cf9ff9f0b0bf9f 70))) (by decide +kernel)
def ZfE : List Zh := Zk Ze 256 9 (unB 58 0x814180d001c060205060334070180814180d201c06022c0403080701808110c0c201c060b0c06030807019c050180c201c06ad1406030807018518c180c201c060c0f0603080701800ec180c201c060b17060308070185150180c201c0670020603080701ab408180c201c06 15)
def ZnR : List Nat := [521,3697,4094,3053,2734,3949,357,9838656,2226,2698,967,15347840]
set_option maxHeartbeats 0 in
lemma ZnS : Zc Zf ZfE := capStepP ZnR (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 585 (unW 0x997b231df04f04f85c1f9b6b5f20001ff59b16b16b0515c1f9b19b11d5f16b515ebc1f116b59b0b0bc1f011997b131df04f04f2556b7af9b9b6b13f6b5f20001ff59b05157af9b19b52f152f11cbcb6bcbcb5d52df7af1cb1cbcb16b159b0b0b1c1df01cb99031df2d2f12a0f0afd2f2d2fa0f11d2f2d2f0e129b0e1ab1abcba8bdfcbcbd2f6d0001ff21cb1cbcb1d2f2a0f0b0b201cb1e9cc51f87f16b4146b51fdd31ac1150cc158b551f1f516b16b30d14118b18b5156b51f30b0b3513199a3fa3fe9f51f441e9f0e9f51f014b4b10014b1120d140e14b14b051f0b0b0e01360001ff3b560df3b03b000f3b00fb0f3b502df3b1ed4b1bf3b1ed3b4b3b4b53f2b0b0b3bd2f3bb30001ff29910208b24b5d25df4f24b020b0b28b5d61f2991020caf2021c6f3b124b2cbcb13bcb20ecb4b0220b0b2d2fcb99790001ff120e12b6f0e1abab18b24b5d25df4f14b010b0b28b5d250001ff3e60001ff1e13b51fb0f3abab00f0e1ed4b1bf11314b14b2b53f0b0b3d2f1ed0001ff1017c11ab1e15100e1511cb100e1cb11cbcb50e10010b0b0150e1cb1640df8dcdc4143ba0f00f800fb0fab102df1184b1bf14ed14b14b53f2b0b0b8d2f1999f0001ff120e12b6f11caf1abab1c6f0e101124b1cb1cbcb120ecb4b2010b0b2d2fcbb30001ff2992a0f40218b24b5d25df4f14b0c20b0b28b5d5c0001ff2992e9f4021caf10c10cc6f1124b1cbcb41cb20ecb4b0c210b0b2d2fcb 67))) (by decide +kernel)
def ZfF : List Zh := Zk Ze 256 9 (unB 62 0x2c081440180c1c0621e051006030701802c081418701c060000205061c07018000081418a81c060021e05062a07018000081410341c0600b0205060d070181b4081418341c0600f0205060d0701805c081418341c060021e05060d07018008144018341c060000205040a070180081418349c1c06 15)
def ZnT : List Nat := [521,3834,3697,3053,276,5529664,292,3949,2214,10104960,2,2243]
set_option maxHeartbeats 0 in
lemma ZnU : Zc Zf ZfF := capStepP ZnT (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 424 (unW 0xd40df641dfb1fbce00001ffbc582df0bbb0df7b6bac32ff00001ffbc5df4f5d382df0bb40df2541df2ac320001ff22b0fbc55f2bc2084b872df28bc02cdd2f26341df25320001ff0e0b0f0bc055f1e0bc1e050772df1e0bc1e056e07b241df25420001ff0e0b0f0bc08b1e0bc1e050472df1e0bc1e056e0ab0df27b226b620001ff6b8b0b0fbc8b0bc5df4f00372df00bc5d008b05d6041df9d9d85920001ff0e05050b0f0bc1e060e040f05050bc0bc2e058e0a40df2e31df2ac120001ff22b0fbcbc2084b272df28bc02cdd2f2d31df6af2557b0f556af0e0b0f7c5df0052f0e0b0f5072df0052f00cafb0f50390df2c31df22010ac1229b1022abab0b0fbcbc2084bf62df28bc02cdd2f2fc831df255620001ff851e0abab00bcbcd5f00505e62df00bc0e000f500000001ff2931df226bfc6b520001ff0b0fbcbc5df4f0040f00bc5d00a8bdf05d6531dfac62cccc06afbc7bcbc0bc6b73f5a20001ff05d0001ffcccb0001ffbc00f5dbf01d5b1df7b431df9d9ddb562fb20001ff0e05050c5f0bc08b0e060e0562df05050bc0bc2e05004f3df6e0331df212f12f10b0fbcbc26bc20001ff6b0e0109b01bc0bc05df4f01062df00bc5da8bdf0e05d 56))) (by decide +kernel)
def ZfG : List Zh := Zk Ze 256 9 (unB 62 0x3c5c14180c1c06070020506030701818c0814180c1c06b1702050603070180d80814180c1c0605402050603070180094414180c1c060022d05060307018878b414180c1c06002450506030701803c08b0180c1c06002053706030701802c0840180c1c0600b051006030701803c1440180c1c06 15)
def ZnV : List Nat := [521,3053,3697,4094,276,5529664,2279,2,3949,2178,10104960,967]
set_option maxHeartbeats 0 in
lemma ZnW : Zc Zf ZfG := capStepP ZnV (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 500 (unW 0x690df1751df82b011812b0e181ed2bc5fabb0fabab2b55f81bf114b14bd92dfed1153fcd2b4b0b0b81530df27b22b8b21020b0f8b25d5d2bf4f24bc92df235d02cd4b0b0b25dc70df17b220e12b8b29b1121abab1b0f8b25d5d2bf4f14b992df215d01cd4b0b0b25df40df451df211ac0ab1d5f4b692df0b9a0df2351df22020cdc6f700001ff2202cd1020cafcd55f2218cd4b592df2802cd24b0b0b2da0df1251df220e1cdc6f11212cd1abab1cafcd55f20e1cd4b392df2101cd14b0b0b27bc41df16b16b850551c1fc1f113f1abab1f1f600001ffd5f16b515d3fc1f116b01c0f0b0bc1f17bb41df2556b05517af6b7af113f6b11f1f600001ff16b115f82df7af16b101c0f0b0b5c1dfcb0df7b28b8bb00001ff5d5df4fe82df0b200001ff2f41df22b22b12b12b0f10200af22b21d2ffc28cd0220b0b2ee21efee21ef9942f51542fac1ac42f51542f87f1acf1fabab51cfac55f18b5ac14ba82df42f151c6fac4b42f0b0baf0001ff6941df63f18500e124f24f113ff1f5b00001ff51abab16b1511982df24f16b53bf010b0b820001ffee21efee21ef42fac42ff1f5310001ff51cfac55f8b5ac14b882df42f153b0001ffc6fac4b0b0b2c1dfc40df2841df222b13f21cfac2acb0f2b6bac182b782df286bc6faccd2b0b0b2490df1741df2acac212122b13fab1cfac2acb0f2b6bac112b27f216bc6faccd2b0b0b2 64))) (by decide +kernel)
def ZfH : List Zh := Zk Ze 256 9 (unB 54 0x814100c20480622c0403081201bc10180c204806204060a081201800814100cf0062050403083c01b008180c20f00621e0603083c018810180c214c062040603086f01ac0814100c1c06c020504030701bc0814100c1c062051004030701ac5c14180c1c06 15)
def ZnX : List Nat := [521,3047,4094,2178,2226,13250688,1617,2,3053,812,9838656,2604]
set_option maxHeartbeats 0 in
lemma ZnY : Zc Zf ZfH := capStepP ZnX (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 615 (unW 0x996f61df20d6b113f0d56f3f22df1130e130e16b0d0b0b331011e942f0d6b113f0dbc3ac11cc42f158b5f1f530e16b0d0b0b35131990df16b20d13f30dac1b50001ff21ac1cfac3ba0001ff212b6b0d0b0b2c6faccd9936bcc0dc5f0dac9c38b8b5d5c60001ffcc358b5f5f330442dfcc30f2f06be2f0d3530399ab21efe61df800001ff5107f019b000e100abf10072f792df01010101cd015004f3df0010b0b2e01996c61df0d0e10d0abf0119b00e1852df2e1cd0d00b0b00101920001ff39900dabf0dacdf0d151507f01511e4f01106eadf0d0b0b051991c0df216b00dabf00d74bdff4f9b01f4fda5dff4f15d60f015dcd00d0b0b06e3dff4f5d99dcdc1051f9c0151f58b1fc0154100e100d11418b18b153f051f0b0b05419912f12fe2f051fe2f0e2f51f8b8b1322df014b1100e100d11418b48b1cd051f0b0b08b41350df899261df8ac189b9b308007f07febf9b9b810802b8bb5df9b012df9b61f2308172f692df8828ed808cdd2f4f3df9b0b0b828760df3997b061df3559c4af5019df1007f010e0c5f007f112df0030e032e053f507f00b0b0e0790df199161df8851f51f151f51f1a0fa0f39b1107f07f3a0fa0f0e12b8fb5dfa0ff02dfa0f73f11011d92df0e120e101cd51fe9fa0f0b0b821997be51df99ac1807f9b9b6b9b9b8b51507f07f39b9b113ff1f563f511bb5df9bb00001ff9b16b16b8b370001ff8b515d3f1101e16b5790001ff014f3df9b0b0b6c1df90f1150df804f04f851df8081d12df1807f07fed9bc5f82b4b84bbb5df9b1bf81ac8e92dfed89b853fcdd2f4f3df9b0b0b88 74))) (by decide +kernel)
def ZfI : List Zh := Zk Ze 256 9 (unB 57 0x570204060a080187810203050400c5c081018282006043c080c141003020406770a080181028201938400c081018289c200604080c068010030204060334080181020301a40400c0810180e18200604080c061066030204060308290180010282018900c3c0810180c4806 15)
def ZnZ : List Nat := [521,4092,3957,2226,2178,13250688,262,2279,1859648,1739,1617,3053]
set_option maxHeartbeats 0 in
lemma Zoa : Zc Zf ZfI := capStepP ZnZ (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 597 (unW 0x9d9d80f80f04c5f80fc5f004040c5fa86df0052ff2f553f2f55c5f55cb862df0f2f8b4111ef00e6ddfc5fe2f04b9cb90df9d9d3cbcb0dbd8f32bfb0fb2bf2f0f2f2bbcac240001ff34b4bcb2a0001fffb542df15ddf01dcd2be2faa1df4bdcdc9d9d80f3001031bf1000d11e0c5fbc3553353551662df038b0053f0e04b2c0df39d9d36b650001ff6b32b0c5fbc2b8bf4f00ba0001ff038bcd00e2f0c0f9d9df2f2b02bf2f2b850001ff0cb4cb04c5fbcbc15ddf15ddf2b8b8bcb0cb262df0f2f8b8f8df00cde2f0e08b15ddf271df29d9d12f12f2b2b414b0f2316b16b20d1422e12b12b125b3df1e1cd0b0b201019d9d12f12f32b0c5fbc36b750001ff6b0e0100d01002b8bf4f018a0001ff038bcde2f0e0c0f9d9d12f12fd5f16bc1f13f4cf31bc46b16b30e130d114110e518a0001ffc1f1f1f45516b30b0b301c0f9d9d36b7af6b13f6b4cfbc317af1411556b55cbd52df7af1f1f45516b10b0b410001ff01c0f9d9d2b2b0f4cfbc2b12b12cb1cb49bdf249bdf1412b1d2fd2fcb6210afcd0b0b20119d9d2b0b0f0bc2b22b10cb0cb0040e02b8bcb0cb8a0001ff028bcd0b0b1e09d9dcbcb6b24f13fcb3cbbc9c115355cbe50001ff24f15f1f500e13cb1cb5a0001ff24f11416bcb0b0b351019d9dcbcb6b24f13fcb3cbbc9c115355cbc50001ff24f15f1f544113cb1cb652df24f11416bcb0b0b351017b171df9d9ddb6136b13cbcb5db13f0e16cc1810001fff2f292df30171016b313d8f3310b0b4a0001ffcc0306f1ee21efee21ef9d9d8bcbcb5ac142f542facf1f51cfacf10001ffbc4ba82df42f155f51c6fac0b0b7c1df4b 75))) (by decide +kernel)
def ZfJ : List Zh := Zk Ze 256 9 (unB 60 0xa0410180c2006008b410180c2006878b410180c20060093010180c200600a1c10180c200603008e4180c2006030081018802006000081018802006000081018a82006008781018a820060000814103420060000814102820060003008182820060005c0818282006030081018282006 15)
def Zob : List Nat := [521,4092,3697,2734,2178,2226,1859648,327,15347840,321,967,1739]
set_option maxHeartbeats 0 in
lemma Zoc : Zc Zf ZfJ := capStepP Zob (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 520 (unW 0xec0df19d9d2b12b6b16b3d3d02b0cbcb102b01b0f2b4abab1abf02b6b16bcb1cb6d0001ff01c0fcd2b01cb0b0b0a8bdf9d9d3d3d36b3d3d317af6b7af113f6b41abfc20001ff16b11cbf82df7af16b101cb0b0bac1df4c0df9d23d3de30001ff8b8bf4fe82df0bd91df39d9d02b12b3d2b12b0b0f40e03dc30001ff002b213d138f0353f003d00b0b0f91df29d9d22b12b3d2b0b0f40e03d02b8b04b4b14b4b1082df024bcd0e00b0b08b9c070df0d5f03dabf0d5f1bf3d1cbd5f1bf3d1e72df01cbd5f1bf3d10b0b0e60df39d9dd5f0e0c5f3d80f000e33d08a0001ff030053f3d009d9d3d02b1e0c5f003d040e02b4cf30cb0dbf0b50001ff1e0cd0e0cb5e09d9d3d02b1e0b0f001b5df040e02b230cb07a0001ff0d42df1e0cd0e0cb5e03c0df29d9d26b4cf6b3d2b0b0f1b5df02b8bf4f00372df02c0fcd005d08b6571df9d9d2b2662f3debf2b02cbcb00b0ff20df01b5df0a40001ff02b4c0001ff2b2fcb30001ff40f2cb0cb07200cd04b0001ff49bdf020cb0077f0e02b0001ff26371df9d9d2bfc73fe7f32b03cbcb40c5ff2f0f2f250001ff02b2a0001ff2bfaf540001ff3fc3cb0cb09f0001fff2f00cd0c3f02b0001ff0cb0072f0e05a1df39cd60df80f80f0c5f80f0e03cb3db450001ff34a0001ff80ffd0001ff80f0f2f00cb36eadf0cb0001ff0e0ca1df003dcdc80f37c180f80f180f3ab1c5f80f1441cb1042df119b80fa0f80f1f2f10cb16eadf010e0ba1df001b60df39d9d1bf0e0c5f1e30962df030053f0e0 70))) (by decide +kernel)
def ZfK : List Zh := Zk Ze 256 9 (unB 62 0x8b0100c200600205100403080180081410e40c200600205041f030801800008110c0c200600c0f04060308018000ec10180c200600f17040603080181c00810180c2006063020406030801b03c0810180c200603b02040603080181640810180c20060540204060308018008b810180c2006 15)
def Zod : List Nat := [521,3697,4092,2226,2243,2734,13250688,2,3053,11935808,1739,967]
set_option maxHeartbeats 0 in
lemma Zoe : Zc Zf ZfK := capStepP Zod (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 604 (unW 0x1e9cc42f136b13442f13f0e142f1a30001fff2fac6b0001ff452df1517cc7cc518b351f1f151300f1342f3310b0b5a0001ffcc539a0001ff1996d71df9933bdf126b13113f631f0e1d30001fffc0e1711cc11382df0e100f49f010b0b1d0001ff90f1996971df2b6bd5f105d121b0f2b0abf0112b12b6b16b5d05d1192df1101e1cd2be2f010b0b001996771df2b9c2b1f5f2b60f20dbe90001ff01b0f40e0abf01f30001ff002bdc0001ff2b3cf60f020e01002b2e00b0b0e099a3fa3f32b1cd21240b0f0e1c3f0197f02b1c22df124b1703f72114b102b10e0210b0be1f0e01250001ff36f90df2b0011bf10edb0f2b32bc5fabe7f3ed2b310001ff314b4b10a2dfed34bcd2b00f30b0b3d2f61f7a0df02b1001b0f1ab1100102b1510517c0001ff0852df0115102b11e010b0b00501e90df1dcdc2b4141bf1132b12bed32b12bc5fabb0fabab2b95f312b410001ff114b4b1d92dfed14b00fcd2b30b0b3d2f630df2995d5d2b24020b0f5d35d2b8b4b4b1c92df224b022b5d0b0b28bd70df19920e15d5d2b20d1124abab1b0f5d35d2b8b4b4b1992df214b012b5d0b0b28b550001ffc90df9211d5f95fab720001ff1ac4b892df0b6a0df199010101014abab0e10155115515792df01501010b0b05ba0df3995e040e0e6ddf025513555bf0350e00b0b05ea0df199213cd212cd4abab1cafcd920001ff1011cdc6f114b392df214b01cd10b0b2d2f99dc0df306b16bd5f16bc1f13f4030c20001ff3f2f350551551292dfc1f3500f0330b0b35 70))) (by decide +kernel)
def ZfL : List Zh := Zk Ze 256 9 (unB 55 0xc0205040301801e040a080603005c0814100c060010f02820180c002051004030180040a08720603000814107c0c060000102820680c0000205040a0180040a08064e032c0814100c20066010282018400cf020504030801ae040a08061003087814100c2006 15)
def Zof : List Nat := [521,983,4092,2226,276,2698,13250688,3949,1739,877,5529664,11821120]
set_option maxHeartbeats 0 in
lemma Zog : Zc Zf ZfL := capStepP Zof (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 697 (unW 0x9c770df7b591df4af3559c4bfb1f790001ff32fd5fdb0035b1f50739c31f0052f4c00f04c32f00db5f0001ff80f0e0fd353f0c3f095f031f000b0b2d1df09c3a0dffc491dffb27124bf173f2cbcb0172fe90001ff12cbcb4be6f71abab0152f12b1172ffb14f0001fffb02e90001ff122b10e2fd10b0beb0001fffb7b391df390001ff3553cf172f8a0001ff180f3013013560f5071abab0152f100f1172f014f0001ff0e0e8f153f01049f0010b0b0d1df069c0df7b191dfe8f26b66be6f295f30f4f60f0052f4c2b072632f00272f006f0001ff0072f00ccf2020e00b0bfb0001ff07ba5fac6db666b1c3fcbcb5760001ff77fd8f0152f16b11563f5cc52f52f71011ff0001ffcc6b90f190f6e6f090ffd190f32f10b0b0c0001ffcc7be81df9c6b1d5fe72df0e0cbcb5060f00152f12b1100abf10052f52f010102b100e2f2e0110b0b006c81df4bdb562fb50001ff0cb0f4f60f00b1f9b0001ff1e052f02b0f1f05050abf0cb0cb0e0162df2e0504b0e0cb3e00b0b006a81df32f5d4ffd062fcbcb5052f95f005f0001ff00c3f50ba0001ff0e0ea0001ff07b981dfb1f46fdbfd062fcbcb5052ffd0fc6f0001ff00c3f03b0001ffe2f0e0dbf07b881df12f12f21312f4f60f4052f12b11601640001ff0cb0001ff16bd52df6b145f20d74145f29b01171ae8df0ab101020010b0b5a0001ff0e08a1df1450df2781df233bdf122cbcb072fcbcbdb1c3f2052f2bb5ddf2d8f2dbb1f22cb722dfcb2ae8dffbab022b49bdf0b0b0e2570df331fa4f263d4fb1fd5f10e4ffd01fd3052f00ffdb20001ff380f8e0001ff32410001ff3172f892df0e307f014cae8df0ab0353f30b0b3031a0df1581df22112cbcb13cbcb11abab152f2b2d8ff22df112cb1cb1ab1ab012b0b0b221fd081df20d1183114141abab152f00f130001ff37e0001ff11510001ff11d92df0e139b0e1ab1ab0153f0b0b3018c0df223f226b16b60f2052f2b1d42df2023239b012ae8df0ab020b0b202 91))) (by decide +kernel)
def ZfM : List Zh := Zk Ze 256 9 (unB 46 0x2c0814100c06 1)
def Zoh : List Nat := [1,2003,341,4092,522,2226,812,10104960,2669,357,3821,11821120]
set_option maxHeartbeats 0 in
lemma Zoi : Zc Zf ZfM := capStepP Zoh (by decide +kernel) Zz (Zj 51 624 0 (Zb Zg 46 (unW 0x9c650df99db691dfac6db960001ff0cf20d50001ffb1fe90001ffdb2fd729c32f0fb52fedfb272ffbed4f0001fffb0231f22faf0e2fc23d1dffb 8))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZvF : List Zh := ((((ZhG ++ (ZhH ++ ZhI)) ++ ((ZhJ ++ ZhK) ++ (ZhL ++ ZhM))) ++ (((ZhN ++ ZhO) ++ (ZhP ++ Zfs)) ++ ((Zft ++ Zfu) ++ (Zfv ++ Zfw)))) ++ ((((Zfx ++ Zfy) ++ (Zfz ++ ZfA)) ++ ((ZfB ++ ZfC) ++ (ZfD ++ ZfE))) ++ (((ZfF ++ ZfG) ++ (ZfH ++ ZfI)) ++ ((ZfJ ++ ZfK) ++ (ZfL ++ ZfM)))))
set_option maxRecDepth 16384 in
lemma ZaI : Zc Zf ZvF := (Za (Za (Za (Za ZqB (Za ZqD ZqF)) (Za (Za ZqH ZqJ) (Za ZqL ZqN))) (Za (Za (Za ZqP ZqR) (Za ZqT Znu)) (Za (Za Znw Zny) (Za ZnA ZnC)))) (Za (Za (Za (Za ZnE ZnG) (Za ZnI ZnK)) (Za (Za ZnM ZnO) (Za ZnQ ZnS))) (Za (Za (Za ZnU ZnW) (Za ZnY Zoa)) (Za (Za Zoc Zoe) (Za Zog Zoi)))))
def ZfN : List Zh := Zk Ze 256 10 (unB 63 0x204060308012480040a0c060e02490050180c201c0492a01030184038092420506030807012484080c06100e0249090c180c201c0492001030189038092400206030807015c80040c100e021d53000814180c1c0425001030184038084a2050603080701095e040c06100e022a8008180c201c0455 15)
def Zoj : List Nat := [262,3827,1,2243,10104960,3949,3834,2604,967,877,3053,2226]
set_option maxHeartbeats 0 in
lemma Zok : Zc Zf ZfN := capStepP Zoj (by decide +kernel) ZaI (Zj 51 451 0 (Zb Zg 946 (unW 0x71f71f19f19f74f74f3103f03f84f1e16084f10173f118f22d1603f6a0df211b2f104d10084f001410df07f2df410df008d1df1890df139f2011e1df03ffb0001ff201410171f71f6540001ff92f92f21103f03f02f1e1b2f56fb2f0102f01118f22d131f03f2a0df01122f104d10c02002f01a1f00106f1790df103f202f002f17101f11df10171f71f2421ef2421ef92f92f1010273f103f211b2f1f90df103f01122f118f12d104d1d00105f07f2df05f0e01481df2990df103f2017101e11df1011e71f74f74f92f92f369df8e1a90df1103fb2f1e103f22f18f2d0c1d0105f7f2df1061f3b1e1f71df112b0001ff1103f2e171f71f640001ff274f74f92f92f11291f146f2191f1102f2e12d2d163f2122f12d2d14d0c291f2258df1011291f191f1e171f71f19f19f74f74f92f92f110c4f1d4f01c4f118f18f112a0df01b2f1184f0e122f122f18f118f14d0c0c4f07f2df1000e13cf01e1850001ff01141fa1df1144171f71f74f74f92f92f112b43df117f21b43df103f210c21b2f11e6f2122f18f2d4d0c0e27f2df106e171f71f1e92f56f1dd1f3cdf1e161f1148f1b2f1121f13a0df0e122f118f0e157f1375f1010df1a5adf10c1e1dbadf0e18c1d21df18c158f18c10c10c18c181f18c171f71f74f74f92f92f9c1dd126f1e14d18c19c0e18c114d1890df0e122f181f12d114d13b8f1010df1d6fd6f8c1e1e61df0e148f448f2e14171f71f74f74f92f92f00dd118c1000e100118f12d1004d10e07f2df08c01001022f10e0f33df440001ff0e022f12c0001ff1010e010141db31f2bf67702f0e72bf76d4f0e702f7db60f2bf68f2d2d60f60ffc72a0001ff0e722f7a1f4dfc2bfa1f6db702f77f50001ff7a1f60f7a0001ff71f350001ff74f74ff90001ff73121ef3121ef0e72d77f71f60f71fa1f350001ff7791f1e791f795f97f2bf68f7702f2bf772bf0e73cf60f95f795f0e722f72bfb1f2d2d60f60fa1f4d32f791f77db7d6fd6f2bfa1fdb760001ffa1f60ffaf71f060001ff74febf73121ef3121ef0e72bf72d77f71f60f71fa1f060001ffb1f2667791f20e7264bf0e791f2ccf2db17f02f77272779c84bf22d2d60f895f761f72722f7ccf22d2d60f824dfca1f2fc2291f22db7d6fd6fa1f23cf22856f71f274f74f4b0001ff23121ef3121ef772722d871f271f2262f1dddd1162f1dd0e122f22f0e14d0e1d7f1421ef1161f0e1b2f0e12d2d2e1e8f0e122f118f12d169f1e14d122117f1d6fd6f08f3e1dd1dd1122f3121ef22f1171f71f112d171f171f1131ffcdd114d11fb1d7f2bf17f1b1f73f11b2f1d4f11c3ffc1122f118f12d169f4d169ffb156f230dfd6fd6f08f69f169f1e40df1ddd61dfdd1fb22f3121ef22f118c71f2bf12d171f171f1390001ff 126))) (by decide +kernel)
def ZfO : List Zh := Zk Ze 256 10 (unB 58 0x814181c043a0014060807010e8500818201c043a0f02060807010e85c0818201c043a8902060807010e8081418201c043a0204060807010e809e018201c043a0206270807010e8081a20201c043a0206081207010e8081822101c043a02060807010eaa808180c201c05ba 15)
def Zol : List Nat := [3053,1,3949,971,357,12984384,3697,2226,2,1859648,2084,967]
set_option maxHeartbeats 0 in
lemma Zom : Zc Zf ZfO := capStepP Zol (by decide +kernel) ZaI (Zj 51 451 0 (Zb Zg 912 (unW 0x2bf900001ffd0fd0ffd21f61f7702f057f60daf072f70b0001ff00a1f04da1fa1f0a1f7002f0a1f00bbf4c04c850001ff0002f0e06421ef6421efd8f21f3cf77057f95f070068f005f04d05f70005f005f05f00bbf4c0e04c0e0d0fd0f369df700390001ff3b9c3cffaf3bdb760001ff77062f3b40e7f3b007008c0df00c05f0c005f3b05f05f0005f3b70005f005f05f004c3b004c3b1e04c0e09c840dfd0fd0f62f2dddd013bf3bdd1d7ffcc50001ff1e8f2162f1412cf11faf6118f110c69f0c269f169f24d169f22a5adf69f08f2169f214c222f22f01bbf3b1790001ff236cdf21060001ff192f92fd0fd0f62f3dddd01fd3bdddd57f1ebf18c8c3cf117f157f195f4bf13e5df0e4dbf2e40cc10df0c0c10df197adfc10df9badf057f1c10df00c10df011e44c322f22f011ccdf3b57f1004c10e4d0fd0f4c3bdddd004c3bddddbbf04c3b8c8c32f4cbbf3bf3cdfb1f4c4c04c3b401ccdf3bbbf04c004c00c4c0c043bbbf4cbbf04c3b4c004c04c4c00b55dfac0001ff0e048f048f4c048f006310001ffd0fd0fb1f221f621fd60001ff7791f02a0001ff221f31f21f960001ff02f07057f9c0860001ff240e7f79c00ba0001ff200a1f04da1f0ca1f0c0a1f27091f0a1fa1f00a1f2a1f00bbf4c04c26c50001ff0e091f04c21e019f19fd0fd0f57f72f57f2e0c4f0d4f21f32cf0e0b1f068f0057fdb57f0e484f0e48b0001ff0e4004d00c00c0e0c4f0c4f2e0410df400e4bbf1e0160001ff0e0c4f2e00e4d0fd0fbbf4cbbf2e0f38df0fbf21fd60001ff4c2e0f38df057f1e04084f0c4f3e04d00c00c048e0bbf022f0b45df0e0b49df009c8df00d0fd0f679fdd197f121f79f21f168f2dd0dd118f121f146f2157f49cf4f90001ff448f2df0e41af1af4d10e1af0c1af0c1af1af11af1af18f1449cf4bbf4c1004c201218f149cf4d0fd0f4c4cdd04c221f95f21f4c4c20036cdf221f0a0001ff4c2057f4c04c004c240258f04c04d4c4c000c4c0c0424c04c24c0048f48fbbf4c0b49df00f33df4cf0e0b49df0d0fd0fdb73fdddd21f1d7ffc61f131f4bf1790001ff550001ff0157f121f1faf3118c1e7f1417f9df010df21f357f1010df3010df010df3010df10c010df0c3010df1010df31f3cdffc21f1690f68c148f48f4c60131d0fd0f00dd0621f30e0bbf4cbbf2e0dd0dd04c0e057f0e402e4004d4e07e448f48fbbf009c8df0e09c8df0d35df0e4d0fd0f00dd1121f100157f11000e1004d12e01001b55dfd60001ff0022f0e022f1022f10e0136cdf0cf36cdf1010141d0fd0f9c1dd126f2e121f19c1e157f11aa0df3e1e601ef14d1e48df1af1af8cf11af6e14d14d1f61df0e140e1410c0e141 122))) (by decide +kernel)
def ZfP : List Zh := Zk Ze 256 10 (unB 63 0x206030807016280040c06100e02bb000810180c20046600102830183808cc014060308070119a8040c06100e02330814180c201c046610203018403808cc2ae06030807011980040a0c060e02310008180c201c046210283018403808c400204060308012680040c06100e024d000008101820043a 15)
def Zon : List Nat := [3697,522,2178,2734,10104960,1,2291,967,3053,2149,3949,5529664]
set_option maxHeartbeats 0 in
lemma Zoo : Zc Zf ZfP := capStepP Zon (by decide +kernel) ZaI (Zj 51 451 0 (Zb Zg 946 (unW 0x74f74f9c1dd126f1e14d0e19c2e14d1420001ff0e12d0e136f136f11e48df2dd28cf169f1e10d8df1136f136f10c11e0001ff1dd1dd14122f122f0e10c0e14174f74f9c1dd126f1e14d18c19c2e14d1220001ff0e12d0e1a53df19badf11e48df0dd08cf1c10df1259df2e19badf49badf10c13e0001ff1dd1dd14122f122f4e14119f19f74f74ffc4d1a6fa6f84f126f0e12d61f2d084f104d18c162f16a6fe01dfa6f0e1a53df410df00d6f00e48df06aadf08cf1410df0d6f013d1dfb01df01a6f1d84f084f14101eb1df19a0001ff12bff60df4dfc8c1a6fa6f02f126f0e161f0102f014d146f132fa6f901df0112d1a53dfa1f00d6f0a1fe48df002f08cf1a1f0d6f010a1dfd8fd40001ff1a6f1d02f002f17101160001ff10171f71f74f74f26f10104d3b8c1a6fa6f0e13b4d1a6f0112d0e1e48dfe48df0c01de48df086f08cf105f0d6f01d6f0105f1d369df086f17101241df1690df1221df10171f71f74f74f86f4e18c8c118c8c1a6f1e1a6f2de48dfe48df0c1de68df10e48dfaaf8cf3bd6fd6f3baaf1aaf3e16d60df74f74f4d14d1a6f91f26f1668f191f4d14d102f1e14d11610001ffa6f12d11a53df10d6fd6f0ca1fe48df91f8cfa1fd6fd6f01d6f2cf21e1a6f91f191f11981df11510001ff1e119f19f74f74f14d14d0c4f26f156f01c4f4d8c11610001ff0114d14d84f3e1a53df10d6fd6f0c0e48df8af8cf00ed6f01340001ff01e10c4f1c4f40e10b1df1144174f74f05f11d0c1d126f114d8c111d4d111d2da53df10e48dfe48df0c1de48df1d8cf1dd6fd6f6e16b60df4d26603f03f02f026f03f02b2f62fb2f0002f062f4d02b2f0db03fcf0df0e02d036fa1f36f0a1f7f2dfa1f0003f002f08cf0a1f0a1f0036f5a1df36f2fb0001ff1d03f202f002f072fc0d00001ff0da0001ff20074f74f03f03fdd026f03f00dd04d2dbd4f03f2dd02b2f07f0df4d06aadf03f8af0e02d02b2f036fa1f36f0a1f03f0dd08cf0a1f07f2dfa1f002a1f0036fc71df36f211d03f2dd0cdd042fc0d00001ff07703f20c2021df240a60df274f74f4d24d6291f26f2db2091f4d24d79f02f02204d20ec0001ff282d2036f236fa1f20291f8cf2a1f202236f236f1291f091f1240001ff0272203f122119f19f74f74fdb04d0e084f026f0e02d02d084f004d73f8c39cf0060ee0df1e0a53df036f00c33df2e06aadf08cf3e09badf9d1df9badf0e0406aadf06aadf040ca0df0e081fdb1df81f0e074f74f00dd026f00e04df004d61f8c302f091f1e0ce0df04d0e0dd002d09cf00a53df036f1e0dd08cf3e0c33df1e09badfb71df9badf01040dd0cdd040ba0df0e081fad0001ff81f01070e04019f19f74f74f64d07784f04dfd8c61fd4f067cb0001ff70a53df410df36f0410df410df00706aadf0410df0410dfbbf4c009f0001ff084f0058f4c0 129))) (by decide +kernel)
def ZfQ : List Zh := Zk Ze 256 10 (unB 63 0x2060308290701801e040c06240e03000814180c481c0600a030184090380c00f060308120701a8040c0610240e030814180c20481c06116030184090380c20406030812070180040c0610780e030008180c214c1c06001030184378380c014060308070171a8040c06100e02e30008180c201c05c6 15)
def Zop : List Nat := [967,1,3053,3697,4094,1859648,2291,2,2178,321,3949,12984384]
set_option maxHeartbeats 0 in
lemma Zoq : Zc Zf ZfQ := capStepP Zop (by decide +kernel) ZaI (Zj 51 451 0 (Zb Zg 903 (unW 0xd0fd0f61f1dd1f3cdf1e161e1040001ff1158f11441e1c30001ff0e141e121f1bb1df6e14121f113dd24f1e00001ff1e10c2e11421ef1421efd0fd0f9c1dd1410001ff1ddddd7f158f122f148cdf1d7f0e1660001ff1b2f122cdf22cdf48f1b2f181f11d7f0e19b1df1e118f1b2f1e1dbadf1d7f13bdd42f1ac0001ff108f1b2f0e12bf470dfd0fd0fd7f6dbfc1cc42f02f1f3cdf1158f161fcc102f75fcc42f02f002f148f748f101121f181fe21df1ab1dfcca20001ffcc0e1b81df10121fc8f1c8f66b0001ffc8f02f75f1dbfcc0c8f790df1c8f16421ef6421eff3cdf142f175fd7f63f661cccc158f11cc42f01b69df748f101360001ff21f1cccc0e181f11641df10121f90f42f90f86f75f12a0001ffcc90ffd1090fdc0001ff190f1940df1c521efc521efd4f1dd1f3cdf122f0e1a30001ff1d7f148cdf1d7f1040001ff14d126f26f48f14d1121f16b1df1e1d7f2e14d121f112dd21900001ff1dbadf1d7f136f14d0e1d0fd0f86f3e19c3b119f0001ff1142f58f42f148f148f2e142f81f11342f90f1aaf7c0001ff1016270dfd0fd0ffc121cc91ff3cdf1617f191f031df1102f1e1cc91f191f48f148f121f118b1dfcc2e121f3ab0001ff91f8b0dfc8f101d0fd0fcc142f142f1f3cdf0e1d7f11cc42f1142f158f0e148f148f121f117b1df42f181f1121f342f42f110001ff1f9f119f19fd0fd0f121f121fccc4ff3cdf139f31c4fd7f1181f81f11b30001ffcc158f270001ff31e1840001ffcc1148f448f1121f121f84f1e181f181f1fb0001ff1141421f338af310131d0fd0f01dd126f11e04df11b2fb2f4d1102f00e158f11fd0001ff2e1441e142e14d101dd1004df118f2df1e170e14136f110dd01011b2f10c0e101192f92fd0fd0f9c1dd126f1e1b2fb2f4d11030001ff1158f11414d0c4d1340001ff1dd1dd14122f122f181f181f1e14d14d10b1df2e181f0e19badf110dd01c10df11b2f143e1d0fd0f9c1dd126f1e1b2fb2f4d181f1d20001ff181f181f1b2f0e14d14d1340001ff1dd1dd140e181f481f1b2f0cb2f11d33dfd33df4d1fa1df0e1d33df181f1933df1b2f136f111afdd1af11af181f1b2f143e16421ef6421ef26f3b0e0b2fb2f4d3b42fa6fa6f058f4c03b4d0a6f1e081f350001ff0a53df05f0005f086f08cf005f0d6f0b2f1dd6f0005f1d86f086f071d0008f441df08f3b990df1d95f3b00d0fd0f369df3b03b03b0b2fb2f3b42fb2fb2f3b42fa6f58f3b03b0a6f81f05f3b005f3b01d3baaf8cf3bd6fb2fd6f773b05f11d3baaf0aaf1008f3b08f13b1d0fd0f05f3bdd026f3b0e0b2fb2f4d3b42fa6fa6f058f4c03b4d0a6f1e081f350001ff0a53df05f001d05f0dd08cf005f0d6f0b2f1dd6f007705f3b0c1d05f1ddd0cdd041d0008ff90001ff08f3b11d421df3b40 127))) (by decide +kernel)
def ZfR : List Zh := Zk Ze 256 10 (unB 63 0x24306030807018000040c1a100e030008141834201c06000010305040380c00204060a08070180280c064e100e035008180c9c201c0610f030193840380c20506032708070180040c0680100e030008180cd0201c060010301a4040380c014060308350701a8040c06106a0e030008180c20d41c06 15)
def Zor : List Nat := [521,3697,4094,967,262,2178,12984384,2226,3949,1859648,2214,3053]
set_option maxHeartbeats 0 in
lemma Zos : Zc Zf ZfR := capStepP Zor (by decide +kernel) ZaI (Zj 51 451 0 (Zb Zg 900 (unW 0x1ed0f36f1b0001ff36f21103f03fb43df126f11416e90001ff001b43df04d1b30001ff1703f720c103f21122cdf0e14d1110001ff241ad0001ff03fda0001ff01e12d2db2f136f010c003f2003f01adada1f0e0101d0fd0f77dd026f60e04d1b0001ff8c050001ff77077095f4d071e05c0001ff2d2d8c036f04d0001ff0e0ebf08c07a0001ff006670dfd0fd0f4d32f4d26340001ff7791f026f6af0091f04d5e0001ff4d231f150001ff02f07072009c4d0b00001ff22d2d000f0001ff7050001ff1e0c81df22d2d0036f0e7f006c0001ff2091f0095f0e00a0df200d0fd0f77dd008cdf60c4f444daa0001ff8c4cf02f791f7081f400001ff09c1df44d474dd470e42d2d8c436f07d0001ffb43df0e0e7f08c0d90dfd33df4419f19fd0fd0ffd04d04d0e0c4f008cdf00c4f444d9c8c3240001ff08c8c00ab0001ff0e00001ff0081f00fd44d44d484f0e400e4cb0001ff48c48c436f3e0c4f2e08c0e00e46421ef6421ef26f1010eb0001ff221f0b0001ff21f145f286f086f171014d281f145f2181f11c1f4d145f00e18f2dfe4f0136f0ec0001ff001adad1a0001ff0e08a0df181f0101d0fd0f369df1140e1d4f3b1e1eb0001ff11fa0001ff1145faaf1aaf0e181f81f1181f81f145f81f141145f8f2df111afec0001ff01adad1f0001ff0181f750df2d0fd0f121f121f291f26f4a41df21121f121f2e14d81f281f4d28f2df1136f1af2adad20181f570df2d0fd0f4d14d1291f26f4700001ff2191f121f121f45f2141422e14d14d3e14d1414cf0001ff2160f1136f1af291fadad20101d0fd0fc40001ff1dd1f3cdf1e14121f121f12cf1dd1dd142e18c1b40001ff1158f11418c8c0e13e5df121f10c1df3e18c18c121f113c1f1adad200001ff10c0e18c2e1d0fd0fc40001ff1dddd21f1f3cdf121f0e12cf1dd1dd148f448f2e18c8c21f1b40001ff1158f11418c8c1e121f1fb1df3e14112d2d8c121f0e1a10df7af1adad400001ff10c0e18c1e1a221efa221efd0fd0fa40001ff1dd126f1e14d14d10c12cf0e14122f122f108f08f4d0e1b40001ff108f136cdf108f114d1eb1df3e12d2d41ddadf12d2d08f136f11221adad69f10c0e108f2e16421ef6421eff3cdf142f175fd7ffc66cccc8c158f18c1cc42f01b49df7b49df10139f21f1cccc0e181f12d2d8c1841df10121f90f42f90f75f1adad8a0001ffcc8c90fdb1090f990df190f1d0fd0f369df3e19c3b1bf0001ff118c8c142f8c58f8c711cc1142f1b49df1b49df2e142f81f2d2d8c11342f90f1adad68c101d0fd0fcc1dd1f3cdf1e1d7f0e18c1cc18c158f18c172e1cc0e1b49df4b49df1e121f1cc1e181f12d2d8c0e14121f11375f1adad1c0df18c0e10c2e1 123))) (by decide +kernel)
def ZfS : List Zh := Zk Ze 256 10 (unB 63 0x141702060308070180a8040c06100e03000878180c201c06581028301840380cf02050603080701ae040a0c06100e03087814180c201c06001160301840380c002100603080701840a200c06100e03300810180c201c06781020301840380c21e0406030807018004720c06100e03000ab8180c201c06 15)
def Zot : List Nat := [521,3697,4094,967,3053,1859648,2698,3949,2734,2,15347840,357]
set_option maxHeartbeats 0 in
lemma Zou : Zc Zf ZfS := capStepP Zot (by decide +kernel) ZaI (Zj 51 451 0 (Zb Zg 973 (unW 0x1e92fe4f3b14143b0e188adf1141122f22f0e1aaf18c8c118c8c118c8c180faaf8c1414e4f116aadf80f8af18c18c03b0101aafadad3b8c1650df192f92f61f1dddd11b50001ff1dd14122f22f11bbf0e1dd0e10c10c11dbadf0e1c40001ff1dd11b2f0e141e184f8d1dfc4f2e1b2f10c3e12dd21adad69f108f1e16a50df92f92ff90001ff221f121f145f45f91f0e1416fd0001ff00191f0181f145f2c4f1118f119cf184f45fc4f0119cf118f2df60f01010c0fa0001ff2091f01adad0d0df081f0109cf1330001ff2080df292f92fe7f12291f1e6f2026f1aa0001ff2fb91f2dbf21df202f212fb21821ae1df2828024d2291fadad0e2c40001ff1f70df292f92ffb124e120e1291f122f22f126f19a0001ff2191f031df11acf6e18e1df20e1014d2291fadad22192f92ffcb70df92f92f61f120e18a0001ff18180f91f91f180f91f122f22f157f4dbf20001ff191f0f0001ff11e00001ff11240001ff0e102f1e13e5df0e14147e1df80f0e160f11019badf08a0001ff91fadad6f0001ff011d50001ff2c70df292f92f221f121f21291f132f2019a0001ff2091f2e21df02f01209cf60f217c0001ff239cf260f20020291fadad2029cf92f92f77cc42f11cc42f0e121f141042f1cc75fd7f9a0001ff73f18c17cc7cc8c8c11cccc8c8c1158f18c1121f131f010001ff41dd0001ffcc881dfcc0e181f18c121ff9f10cf9f3a0001ff42ff9fcc75f1adadda0001ffcc8cf9f450001ff1f9f192f92fcc1dd1cc1dddd0e121f141e1dd1d7f0e18c170e18c8c11cc18c8cdd158f18c1121f0e14184fccc4f1e181f18c121f110c0e190fdd75f1adad4d0001ff18c2e16870df92f92ff90001ff12cc91fcc91f91f121f16930001ff0e191f730001ff0e1711cc1102f1e121f1e14e1dfcc0e121f90faa0001ff0191fadadcc0df90f1c30df319f19f92f92f0108af8af0c4f40e057f1520001ff00c4f8af38c8c138c38c8c1da1df03c4f8c30e084f010038c08c009badf00c4f8afadad08c00a40df119f19f92f92f73f130e12b0001ff1318af8affbc4fc4f18af8affbc4f422f22f126f1db220001ff1c4f8afd7f0e1b2fb2f1050001fffb1c4fb2f61f11414ed1df0e184f2e1b2f1b2f014d2f90001ffc4f8afadad3f0001ff08f21850df319f19f92f92f321f121f318af8af0c4f40e01750001ff00c4f8af81f00160f03c4f18f3084f010024e0c4f8afadad081f0092f92f8af8af01dd18af8af41dddd1126f1140e1e04df1dd118c8c21f0e18c8c1102f091f1dd118c13e5df1e170e14184f0c4f1dd1004df119cf18c114d10c0e1b43df0dd01adad018c11d33df1192f92f7705f3b0c105f3b0e14d14100176adf04d18c108f08f31f3b11a6fa6f76adf118c114d1371df3b417eadfa6f9eadf01e18c10010c005f1d005f01adad05f08c0101 129))) (by decide +kernel)
def ZfT : List Zh := Zk Ze 256 10 (unB 63 0x205060327070180040a0806100e03002c50180c201c060060a0301840380c0140f060308070180282e0c06100e03003c5c180c201c06005810301840380c00c0206030807019628040c06100e03305008180c201c06031810301840380cb0f020603080701a81e040c06100e03305c08180c201c06 15)
def Zov : List Nat := [521,3697,4094,3053,2604,2226,1859648,967,3949,12984384,292,2763]
set_option maxHeartbeats 0 in
lemma Zow : Zc Zf ZfT := capStepP Zov (by decide +kernel) ZaI (Zj 51 451 0 (Zb Zg 948 (unW 0x2bf580dfd0fd0f18f281f145f45f91f0e181f118f560001ff18f0191f00cf121ff10001ff21f181f45f81f2474145f202f011710119cf181f28f2df60f41be1df45f60f0119cf10181f018f2091f01adad2b0001ff0e05a0001ff109cf16380df19f19fd0fd0f8c4f1391f13460f4011c4f163f0191f720001ff91f07f0001ff1531df160f302f01171016160f1d4f384f60f4171719a0001ff2c1df60f160f60f0101c4f08091f01adad8b0001ff0e0ae0001ff1e1f060f19c930df6421ef6421ef729cea0001ff0fb26f3bfbed2d7ffc6530001fffb0e2b2ffb9c22d2d03bae0001ff3b2d3bfbfb2ed2d3b18f22d3b023c0001ff236f23b0e2adad9d0dffb08f0e22d3b9c240df6421ef6421ef73b9c060001ff003b57f0e06c0001ff3b8c8c9ca30001ffdc0001ff3b8c0a0001ff80f80f04c8c03e5dfe4f0080f0e0e4f081fc1fe4f0e01c0001ff3b057f3b0e0adad9b0001ff08c0ec0001ff0e4f06050dfd521efd521effb27711fb286f10126f1fb7122f22f01122d7fb30001ff11fb211b2f19c3b2d10f0001ff12d2d01fbfb112d118f12d136f23b02cb0001ff1221adad7d0dffb08f2122d192f92f6421ef6421efe4f3b4741e4f3b369df101157f07122f22f011062f3b8c1dc0001ff18c8cdbf180f80f118c13b3e5dfe4f4180f011e4f181f1e4f1057f3b00ab0001ff1001adad6d0df08c010e4f1f40df192f92fc521efc521ef1414161f1dd1ac0001ff1dd1122f22f57f126f122f1e1f00001ff0e1b40001ff0e1b2f118f9df141ed1df2e1d7f1e157f136f113ed1adad5d0df108f2e162f730dfd0fd0ffb3b91f14162f8b0001ff0fb26f0e121d7fb1fd20001ff1fb211b2f161f22d2d415e0001ff12d1fbfb112d118f12d10c27c0001ff236f21221adad4d0dffb08f2122d162f040dfd0fd0fe4f3bc4f14162f560001ff00157f11073f38c8c11ae0001ff18c180f80f118c113e5dfe4f0180f011e4f181f1e4f10c05c0001ff3057f1001adad3d0df08c010e4f1630df3bd0fd0f369df121da0001ff3b01fb3bfb72f3b12c3f3ba21dffbb2f3b2d2d13b2d2d13b2d2d3bfb2d18f2d03b23b23badad3b08f2df30df3bd0fd0f369df1019b0001ff3b0103b03b8c8c13b8c8c13b8c8c921df80f8ce4f3b13be4f3b080f3b81f3b03b03b03badad3b8c3b540df1d0fd0fd4f1dddd11c50001ff1dd14122f22f4e181f1b40001ff0e1b2f119cf1cd1df0e19cf181f0e10c2e1221adad2d0df181f0e19cf1860001ff2d40df1d0fd0f0e1291f1861df21122f22f126fd7f112b2f12d2d112d2d112d22d18f2d0e2136fadad208f2dc40df1d0fd0ffb3b1e13b0e1369df2e122f22f4e1331df11fbb2f12d2d112d2d112d2d1fb2d18f2d23b0121adad3b08f2de30df392f92fd0fd0f0e13bc4f4161df31122f22f157f18c8c118c8c118cc1f8c3e5df113181f1030157fadad38c1 130))) (by decide +kernel)
def ZfU : List Zh := Zk Ze 256 10 (unB 55 0xf020406030801ae04080c061003087810180c20061021c83018400c00204060a080184080c064e10030810180c2048061020301841e00c002050403070196040a0c060e033c0814180c1c06b810283018380c21e0506030701840a200c060e0300081418341c06 15)
def Zox : List Nat := [521,3697,4094,2178,9838656,2214,967,262,2291,877,15347840,321]
set_option maxHeartbeats 0 in
lemma Zoy : Zc Zf ZfU := capStepP Zox (by decide +kernel) ZaI (Zj 51 451 0 (Zb Zg 1070 (unW 0x9c550df71f71f62f22d2d01f8ff8f31f49f1fb284f84f01fbfb84f14122f22f0114d1004df1e8ffb84f12d7ffc340001ff12b2fb2f2d1e6ffb8e1df2122cdf1102aa0001ff124d1d33df231f26aadf21adad6e0dffb08f2192f92f71f71ff8ff8f80f37101f8f33e5df10180f384f10180f80fc4f14422f22f4408cdf44f8f4fd960001ff44c4f441a0001ff1d50001ff1c60001ff11f8f311e6f80f7e1df80f158f4400dbf19badf01f8f0b1f006aadf04adad5e0df40171f71f6e50df72f221f621f32ff8f3045f45f84f04c042663f00405df0390001ff084f00281f38f2df0040001ff0e6f45f6e1df2081f200e6f000cf2d33df0e06aadf00adad4e0df081f0271f71f3e5dfd4f1e084f14084f84f0114d1004df100410184f10121f102d1760001ff10197f03bf0158f1104d1d33df2e0106aadf01adad0e0171f71fdb607784f008cdf6084f004af39f850001ff2d01a0001ff772f7081f3c1df00ed0001ffd33df0e06aadf0072f004a0df71f71f74f74ff8f3145f45fc4f144405df4560001ff4c4f440cf121f450001ff21f145f2701145f284f0111e4181f128f2df0119a0001ff45f2c1df2181f4401d33df0e08af04adad9b0001ff400aa0df181f0171f71ff8f321f1cc42f84f1f3cdf11004df173ff2f84f175fd7ffc73f181f32d1dbcc160001ffcc158f11f8f270001fff8f301ea0001ffcc7b1df42f0148f448f10121f31d33df0e36aadf75f1adadfb0001ffcc3e6f103890df171f71f602d10084f0e1004df12d02d084f10b2f118f2df062f060450001ff0158f1131fad1df0101440e01410101002d006aadf01adad0e0b2f10e0171f71f2bf190dffc61facf3bf02f002f60f60f07058f7b1f0e05df002fb10001ff02f0660f60f01f1df60f60f070700e8f0faf743df002f00adad1e0df0e1f060f09cc20001ff71f71fdbd80dfd7f6dbfcacfacffbfb02f2729c31f0fbed4dfb22cdf23cffbe05dfed02f261f22d2d08f8ff8ffd130001ff822d2db2f87c0001fffbea1dffb02f2004dfed80249f224d8a0001ff08f22743df202f22adad0e0dffbd33df289c540001ff71f71fdbc80dffb271712d7f1c3f191f91ffb202f101acfacffbfb91f17122f22f0114d122cdf14bffb215df191f261f12d2d01f8ff8f630001ff1122d2db2f17c0001fffbca1dffb91f1004df11025b0001ff124d108f22b43df291f21adad4d0001fffbd33df21c121efc121ef71f71f2bfb80dfc3fc1fdaf1fdd8f1acfacf80fc1f02f02f01acfacf80f80f02f17122f22f0108cdf1158f1e10001ff0e05df102f03e5df60f01f8fc1f60f12f1df80f60f0f8ff8f02f1f8f160f100d8f19badf0100cf743df002f01adaded0df0f8f060f171f71f6350001ff2bf980df32f221f621f72f281ffcacfacf45f45f02f04c072632f0081f2e10001ff0e05df002f0f8fc1f08f2df60f001f1df45f60f002f0405df0e0b1f003a0001ff281f02743df002f00adad5d0001ff0d33df0071f71f2bf880df71f71fd7f6db97facfacfcc42f02f1acfacfcc42f02f02f01f3cdf1158f168fcc7101e05df102f75ff8f121f181f79f2d1f8ff8f330001ff1015c0001ffccba1dfcc02f1004df1121f90f190f663f090ffbf1743df90f02f75f1adad5d0001ffccd33df90f171f71f6680df31f73facfacf7702f0db0e05df002f0f8f60220001ff2d09d0001ff7491df002f0405df0e0e8f07c0001ff743df002f00ef0001ff0d33df00 156))) (by decide +kernel)
def ZfV : List Zh := Zk Ze 256 10 (unB 54 0x814100c060020504030801b00810180c2006 3)
def Zoz : List Nat := [521,1619,2763,2291,4092,13250688,2,3053,2604,292,11935808,3047]
set_option maxHeartbeats 0 in
lemma ZoA : Zc Zf ZfV := capStepP Zoz (by decide +kernel) ZaI (Zj 51 451 0 (Zb Zg 147 (unW 0x71f71f2bf490df31f8c73f31f61ffc60e7677ce1df7e1f4afe1f95fe1f32f7adad6d0001ff771f71f6290df32f84fd4f32f62ffd4d8f7784f7677850001ff7e6fea0001ffdb740001ffe6f2b0001ff63b1df1e7e1f4afe1f6aadf95fe1f32f7adad1c0001ff7e1fe1f63e0001ff9c440df71f71f3e5dfdb0080f80f84f0439c32f004c57f00db3cf80f084f001a0001ff38c8cc50001ff331f9a0001ff8c381f3e30001ff0e6f80f9e1df80f04c8c0e0e8f3057f0a0001ff032f006aadf00adad7e0df08c03 25))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZrW : List Zh := (((ZfN ++ ZfO) ++ (ZfP ++ ZfQ)) ++ ((ZfR ++ ZfS) ++ (ZfT ++ (ZfU ++ ZfV))))
set_option maxRecDepth 16384 in
lemma ZrX : Zc Zf ZrW := (Za (Za (Za Zok Zom) (Za Zoo Zoq)) (Za (Za Zos Zou) (Za Zow (Za Zoy ZoA))))
def ZrY : List Zh := Zk Ze 256 11 (unB 55 0x810180c20060010283018380c0140603080701a8040c06100e033c08180c201c06b810301840380c205060308070184080c06100e0308180c9c201c061030184090380c206030807011980040c100e021d08180c201c0492 13)
def ZrZ : List Nat := [1747,1,327,2291,2763,2669,1859648,4094,796,3047,12984384,292]
set_option maxHeartbeats 0 in
lemma Zsa : Zc Zf ZrY := capStepP ZrZ (by decide +kernel) ZrX (Zj 51 123 0 (Zb Zg 831 (unW 0x4b01ef4b01ef2af2af29ffd6779f6df7478b2df473f79f6df4732fc7f73f9af31f44f79f67fc0001ff774c7f7410dfc3f410df44fdb7e59df7477f7410df2d8dfc3f1b01ef610001ff2af2affdc7f6b1fdfb1fdf3e7c7f62fc7f77eb1df729f660f9af39f44f60fe6f76c0001ff778b2df7bcf7a1f32fa1f2d8df32fff1df0e7730001ff7a1f44f60fef01efef01ef7574df7b18df778a0001ffc7f4cfb17df7b18df0e7c7f729f0a0001ffe4f77b18df78b2df7bcf79afd8f44fe4f05f390001ff7eb8df7777f705f2d8dfb20001ff05f44fe4f2af2afb18df0e747574df574df3e76eadf77db3a0001ffc7fc7f9c4cf63f3a0001ffc7fc7fdb650001ffb1fdf7b101ef0e7c7f729f29fdbd4f4e4f29f29fc3f49fe4fe4f77ed8df78b2df7bcf79af790001ff44fe4f0c05f9c32f05f05f697f7ed8df7777f705f2d8dfe6f05f44fe4f9c020001ff2af2af31f46feb0dfeb0df7163f1a0001ff141230df1ad3df0e1fb439dffca40001ff1ccf46f112d8df1d4f144f44f4129f29f3cf119a0001ff2a0001ff18b2df1bcf1459df144f10c69febf1312df69f169ffb1a30001ff230df69f2d8df169f44f1ec01efec01ef2af2af32f17f71c3f73f144bcfbcf0e4039df0e42a0001ff1c7fc7f4cf179f1c7f1ccfe50001ff14c7f4b94df0e4bc0001ff429f429f4bcf4bcf429f29f9af0e40cc10dfebf1c10df039df1c10df80f4d8f4c10df2d8df129f0e46120001ff2af2afe6f31f6b1fb101efb101ef2e7476b50001ff0e72c1df7ccfc90001fffd160001ffeb1df4e729f62f60ffda50001ff44f44f460febf79c778b2df7bcf7dbfc90001ff44f44f60f60fa1ffd0ca1f6c3f302df0e7c3f7a1fa1ffca20001ffa1f44f60f4b01ef4b01ef2af2af4affc31f077977df01e4646f44977df44fafc7fc50001ff9af9afc3ffaf340001ff072f739f704c7f4fd0e49f6df2e4bcf4bcf49afdc0001ff9af0e4032f0c063f00069df04e8f402d8df440001ff410df0e42af2af6760001ff11e40cf1fe8df960001fffe8df1fbfb50001ffeb0df7eb0df144bcf4bcf4459df19af1dbf050001ff9af19af4459df429f44ed0001ff44cb3df4bcf40b1df0e41af11af45f431f40c1af750001ff19af1af459df144b1df42af2afdb73f11fe8df11cc439dffc61f1fd360001ffc7f17f3df1c7f1b101efe90001ffb101ef340001ff7141130df129f1fe8df1eb0001ff270001ff18b2df1bcf19af144f44fc7f129f29ffa0001ff141010df039df1010dfcc1e6f130dfc7f010df610c010dfe50001ff1010df44f12af2af661f1ad3df0e1e10df1c7fc7f039df1fc73f11c7f129f29f039df1131fa50001ff18b2df1bcf19af144f1212df0e0c607df0c0c7b2df0e0cc74df0c2d8df0cc74df0c44f0c7a0001ff560001ff7141e10df19b0001ff1c7f550001ffc7f129f49f29f1412af2af66772fc7f68f32f61f729fd4f472fdb49af73f44f45e0c2d8df0e0c44f472fd4f7f6dfdb7e7fc7fdaf29f31fbcf42af2af6fd1e1600df2d8df1f5f1fc73f2d8df1adadf12d8df129f1131f130001ff18b2df1bcf1459df144f44f2d8df162fdf0c0c607df0c0c7b2df0e0cfa1df0e0c887df0c44f0c312df2d0001ff312df1c30001ff1302df2c0001ff302df850001ff7141600df10b0001ff144f444f1 149))) (by decide +kernel)
def Zsb : List Zh := [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]
def Zsc : List Nat := [262,974,2604,2243,3827,2291,796,10104960,1,812,5529664,3053]
set_option maxHeartbeats 0 in
lemma Zsd : Zc Zf Zsb := capStepP Zsc (by decide +kernel) Zsa (Zj 51 13 0 (Zb Zg 47 (unW 0x9801ef9801ef667428f810df428f731fa4f46f31f9c728f4a4f810dfd4f4b1f644196df4b04dfdb240df4e2cdf0c6896df0c746810dfa4f0c15f0c4 8))) (by decide +kernel)
lemma Zse : Zc Zf [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := Zsd

def T_raw : Nat := 12249948283887202609
def wit : Circuit := ⟨[⟨.or, [2,4]⟩, ⟨.or, [4,1]⟩, ⟨.and, [0,3]⟩, ⟨.or, [7,5]⟩, ⟨.or, [0,9]⟩, ⟨.not, [10]⟩, ⟨.or, [5,11]⟩, ⟨.and, [9,6]⟩, ⟨.not, [13]⟩, ⟨.and, [8,7]⟩, ⟨.or, [15,14]⟩, ⟨.or, [12,6]⟩, ⟨.and, [17,16]⟩], 18⟩
lemma wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
lemma wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := Zjr wit_legal (by decide +kernel)
lemma upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
lemma lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact Zdz (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 0) (p1 := 1) (p2 := 5) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change ZY true stop_R stop_T 10; exact stop_L) (by decide) Zse h hlt

end PEqualNP.Outside.V_meta_127170__k13_aux

theorem PEqualNP.Outside.V_meta_127170__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249948283887202609 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249948283887202609 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127170__k13_aux.upper, PEqualNP.Outside.V_meta_127170__k13_aux.lower⟩
