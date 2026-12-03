import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127178__k12_aux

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
def ZbK (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
lemma ZO {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
lemma ZeN {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (ZbK d) b a := by
  rcases ZO h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, ZbK, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
lemma ZgN {u d} (h : allowed u d) : allowed u (ZbK d) ∧ ZbK (ZbK d) = d := by
  rcases ZO h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def ZJ (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ ZJ u target k (insert (bin d a b) U)
lemma ZJ.stop {u} {target : Sig} (hp : proper target) : ZJ u target 0 {target} := ⟨rfl, hp⟩
lemma ZJ.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZJ u target k (insert (bin d a b) U)) :
    ZJ u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
lemma ZJ.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), ZJ u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (ZJ.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZJ u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (ZJ.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : ZJ u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma Zcz {u target k S} (h : ZJ u target k S) : ∀ a ∈ S, proper a := by
  induction h using ZJ.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma ZgO {u target k S} (h : ZJ u target k S) : S.card ≤ k + 1 := by
  induction h using ZJ.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma Zag (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma Zat (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma ZY (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma Zai (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
lemma Zad {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
lemma Zbu (a : Sig) : nrm false a = a := rfl
lemma ZiS (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, ZY, Bool.not_true]
lemma ZgP {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
lemma ZeO (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
lemma ZfL (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, ZY, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, ZeO]
lemma ZbO {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
lemma ZfY {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact ZbO h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
lemma ZaH (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
lemma ZgQ (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply Zad
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ZaH, ha, hb, Zai, ZY, Bool.and_true, Bool.and_false,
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
def Zay (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma ZeP (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Zad <;> intro i <;>
    simp only [Zai, Zag, Zat, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma ZhC : neg zero = one ∧ neg one = zero := by decide
private lemma Zcb {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma ZfM {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := ZeP a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := ZeP b
  by_cases he : a = b
  · subst b
    left
    rcases ZO hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases Zcb ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases ZO hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases ZO hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases Zcb hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases ZO hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases ZO hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
lemma ZcA (a : Sig) : nrm true a ≠ one := by
  intro h
  have := ZiS a
  rw [h, Zat] at this
  exact Bool.noConfusion this
lemma ZdR {u w a b} (d : Bool) (ha : Zay u w a) (hb : Zay u w b) :
    Zay u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := ZfM (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Zay
    simp only [Zbu] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := ZgQ d a b
    unfold Zay
    rw [eq]
    exact ZfM e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨ZcA a, ZcA b⟩)
lemma ZaJ {u w} {v : Sig} (h : v = zero ∨ v = one) : Zay u w v := by
  refine Or.inr fun hp => ?_
  have := ZfY hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma Zcp {u} (w : List Sig) (i : Nat) : Zay u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact ZaJ (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
lemma ZhD {w a} (h : Zay true w a) : Zay true w (neg a) := by
  unfold Zay
  rwa [ZfL]
def Zv (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma ZhE (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → Zv g = false) :
    Zay u (w.map (nrm u)) (gv w g) ∨ (Zv g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Zay u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply Zad
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ZaH, Zat, Bool.and_true]; simp only [ite_true, ZaH, Zag, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (ZaJ (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (Zcp w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact ZdR d (Zcp w i) (Zcp w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact ZaJ (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, ZhC]))
    | cons i l => exact ZhD (Zcp w i)
private lemma ZgR {u target} {w : List Sig} {z : Sig} {k S c} (h : ZJ u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ ZJ u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := Zcz h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : ZJ u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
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
        exact ⟨_, _, Nat.le_refl _, ZJ.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma ZgS (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (Zag _).symm
  | some a => rfl
private lemma ZiT (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, ZgS]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact Zat _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [ZaH]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact Zag _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [ZaH]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [ZY, Zag]
    | cons a l => exact ZY _ _
private lemma ZeQ (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, ZiT i g w (hg g (List.mem_cons_self ..))]
abbrev Zh (R : Type) := R → Bool
def inv {R} (a : Zh R) : Zh R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Zh R) : Zh R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Zh R) : Zh R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Zi {R} (a : Zh R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Zh R) : Nat := by
  classical exact if Zi a then 1 else 0
noncomputable def mass {R} (xs : List (Zh R)) : Nat := (xs.map cost).sum
def Zd {R} (u : Bool) (pool : List (Zh R)) (v : Zh R) : Prop :=
  v ∈ pool ∨ Zi v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Zh R)) := ∀ a ∈ xs, Zd u pool a
def Zn {R} (u : Bool) (roots : List (Zh R)) : Nat → List (Zh R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Zh R)) (a b : Zh R), Zn u roots p bank ∧ Zd u bank a ∧
      Zd u bank b ∧ c = combine op a b :: bank
lemma Zn.start {R u} {roots : List (Zh R)} : Zn u roots 0 roots := rfl
lemma Zn.two {R u} {roots : List (Zh R)} {p bank a b} (op : Bool) (h : Zn u roots p bank)
    (ha : Zd u bank a) (hb : Zd u bank b) : Zn u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
lemma Zn.ind {R u} {roots : List (Zh R)} {motive : ∀ p bank, Zn u roots p bank → Prop}
    (start : motive 0 roots Zn.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Zn u roots p bank) (ha : Zd u bank a)
      (hb : Zd u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Zn.two op h ha hb))
    {p bank} (h : Zn u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Zh R) : Nat → List (Zh R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Zh R) (rest : List (Zh R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
lemma Run.stop {R u} {goal : Zh R} : Run u goal 0 [goal] := List.Perm.refl _
lemma Run.perm {R u} {goal : Zh R} {s : Nat} {xs zs : List (Zh R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
lemma Run.two {R u} {goal : Zh R} {s : Nat} {a b : Zh R} {rest : List (Zh R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
lemma Run.ind {R u} {goal : Zh R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
lemma Zba {R} (a : Zh R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
lemma ZdS {R} (a : Zh R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
lemma Zan {R} {a : Zh R} (h : Zi a) : Zi (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma ZaE {R} (a : Zh R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
lemma ZcG {R} (a : Zh R) : cost (inv a) = cost a := by
  have : Zi (inv a) ↔ Zi a := ⟨fun h => ZaE a ▸ Zan h, Zan⟩
  by_cases h : Zi a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Zi (inv a) from fun x => h (this.mp x), ite_false]
lemma ZaI {R u} {bank : List (Zh R)} {a} (hu : u = true) (h : Zd u bank a) : Zd u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (ZaE a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (Zan h))
  · exact Or.inl h
lemma Zeo {R} {a b : Zh R} (op) (h : Zi a) (g : Zi b) : Zi (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
lemma Zep {R u} (op) {a b : Zh R} {bank}
    (h : Zi a ∨ Zi b) (ha : Zd u bank a) (hb : Zd u bank b) : Zd u bank (combine op a b) := by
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
lemma Zau {R u} {bank v} (w : Zh R) (h : Zd u bank v) : Zd u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
lemma ZfZ {R u} (roots : List (Zh R)) {p bank a b} (op) (hp : Zn u roots p bank)
    (ha : Zd u bank a) (hb : Zd u bank b) :
    ∃ q next, Zn u roots q next ∧ Zd u next (combine op a b) ∧
      (∀ v, Zd u bank v → Zd u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Zi a ∨ Zi b
  · refine ⟨p, bank, hp, Zep op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Zi a <;> by_cases cb : Zi b
    · simp only [cost, ca, cb, Zeo op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Zi a := fun h => c (Or.inl h)
    have cb : ¬Zi b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Zn.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => Zau _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
lemma ZcS {R u} {bank : List (Zh R)} {d a b} (hd : allowed u d) (ha : Zd u bank a) (hb : Zd u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Zd u bank x ∧ Zd u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases ZO hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, ZaI hu hb, rfl, ZcG b⟩
  · exact ⟨false, inv a, b, rfl, ZaI hu ha, hb, ZcG a, rfl⟩
lemma ZcB {R u} (roots : List (Zh R)) {p bank a b} (d) (hd : allowed u d) (hp : Zn u roots p bank)
    (ha : Zd u bank a) (hb : Zd u bank b) :
    ∃ q next, Zn u roots q next ∧ Zd u next (comb d a b) ∧
      (∀ v, Zd u bank v → Zd u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := ZcS hd ha hb
  rw [e, ← cx, ← cy]
  exact ZfZ roots op hp hx hy
lemma Zao {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
lemma contraction {R u} {goal : Zh R} (nc : ¬Zi goal) {s ws}
    (h : Run u goal s ws) (roots : List (Zh R)) {p bank}
    (hp : Zn u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Zn u roots q next ∧ Zd u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := ZcB roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases Zao hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Zao hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := ZdS a (kept kb b rest) ka
    have hlen' := ZdS b rest kb
    rw [Zba] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [Zba, Zba]
    omega
def observe (a : Sig) : Zh Row := fun r => bit r a
def table (f : Zh Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
lemma Zap (f : Zh Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma Zbd (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact Zap (observe v) ⟨j, hj⟩
lemma Zer (f : Zh Row) : observe (table f) = f := by funext r; exact Zap f r
lemma ZfN (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact ZY _ _
lemma Zdo (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, Zai, comb]; split_ifs <;> rfl
lemma ZbP {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
lemma Zav {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
lemma ZaF (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma Zaz (a b : Sig) (U : Finset Sig) :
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
lemma ZhF {u} {T : Sig} {k S} (h : ZJ u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using ZJ.ind generalizing v with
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
    have bm := Zav kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := Zav ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [ZaF, ZaF, er]
      exact Zaz a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, ZbP, ZbP, Zdo] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
lemma ZgT (f : Zh Row) : table (inv f) = neg (table f) := by
  rw [← Zbd (neg (table f)), ZfN, Zer]
lemma ZfF (d : Bool) (f g : Zh Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply Zad; intro r; rw [Zap, ZaH, Zap, Zap]; cases d <;> rfl
lemma Zbe {u} {bank : List (Zh Row)} {a} (h : Zd u bank a) :
    Zay u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply ZaJ
    cases b
    · exact Or.inl (Zad fun i => (Zap _ i).trans (Zag i).symm)
    · exact Or.inr (Zad fun i => (Zap _ i).trans (Zat i).symm)
  · have := ZgT a
    refine Or.inl ?_
    rw [← ZfL, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
lemma Zdp {u} {roots : List (Zh Row)} {p bank}
    (h : Zn u roots p bank) {T k S} (run : ZJ u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ ZJ u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Zn.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, ZfF] at sub
    have rep := ZdR d (Zbe ha) (Zbe hb)
    obtain ⟨k', S', hk, run', sub'⟩ := ZgR (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def ZT (a : Sig) : Bool := !(bit 0 a)
lemma ZiU {u} {w : List Sig} (h : w.all ZT = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact ZgP (by have hw := List.all_eq_true.mp h a ha; simp only [ZT, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
lemma Zga {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : ZT T = true) (nR : roots.all ZT = true)
    (h : Zn u (roots.map observe) p bank) (hit : Zd u bank (observe T)) :
    ∃ k S, k ≤ p ∧ ZJ u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := Zbe hit
  rw [Zbd] at hm
  unfold Zay at hm
  rw [ZgP (by simp only [ZT, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := Zdp h (ZJ.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, Zbd, List.map_id']
  rw [e, ZiU nR] at hs
  exact hs
lemma ZaQ {u T k S} (h : ZJ u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using ZJ.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [Zai, Zai, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
lemma ZeR {u T k S} (h : ZJ u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := ZaQ h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
lemma Zcc {u T k S} (h : ZJ u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using ZJ.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [Zai] at hp hn
      subst none
      rcases ZO hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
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
def Zix (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Zn u (roots.map observe) p bank → Zd u bank (observe T) → L ≤ p
def Zj (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬ZJ u T k S
def Zce (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
lemma ZcH {u roots T L} (hp : proper T) (nT : ZT T = true) (nR : roots.all ZT = true)
    (essential : ∀ a ∈ roots, Zce T roots a)
    (noRun : Zj u T L roots.toFinset) : Zix u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := Zga hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact ZeR run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
lemma ZaR {v : Sig} (hv : proper v) : ¬Zi (observe v) := by
  rintro ⟨b, h⟩
  have hr : Zay false [] v := by
    apply ZaJ
    cases b
    · exact Or.inl (Zad fun i => (congrFun h i).trans (Zag i).symm)
    · exact Or.inr (Zad fun i => (congrFun h i).trans (Zat i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
lemma ZgU (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
lemma Zgb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def Zcf (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
lemma Zk (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
lemma ZG (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
lemma Zab (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
lemma ZaK (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
lemma nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
lemma ZaA (w p : Nat) : Zcf w (Nat.pow 2 p) = w.testBit p := by
  unfold Zcf
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [ZG, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [ZG, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
lemma Zdq (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply Zad; intro r; rw [Zai, Zk, Zk, Zk]
  by_cases h0 : o = 0
  · subst h0; exact ZG a b _
  by_cases h1 : o = 1
  · subst h1; exact Zab a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [ZaK, ZG]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [ZaK, ZG]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
lemma ZhG (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
lemma ZgV : W full = one := by
  apply Zad; intro r; rw [Zk, Zat]; revert r; decide +kernel
lemma Zcq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def ZW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def ZR (u : Bool) (R : List Nat) (T L : Nat) : Prop := Zix u (ZW R) (W T) L
def Zs (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (ZW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev Zng (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ ZT (W T) = true ∧ (ZW R).Nodup ∧ (ZW R).all ZT = true ∧
  (∀ a ∈ ZW R, Zce (W T) (ZW R) a) ∧ proper (W T)
lemma Zbv {T R E} (h : Zs T R E = true) : Zng T R := by
  simp only [Zs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ ZW R, Zce (W T) (ZW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [Zk, Zk]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [Zk, Zk]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (Zk 0 T).trans h0; simp only [ZT, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (Zk 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [ZT, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, Zag, Zag] at hd; exact hd rfl
      · intro hh; rw [hh, Zat, Zat] at hd; exact hd rfl
lemma Znh {u T R E K} (hB : Zs T R E = true) (h : Zj u (W T) K (ZW R).toFinset) :
    ZR u R T (K + 1) := by
  have b := Zbv hB
  exact ZcH b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
lemma Zbh : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def ZZ (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma Zbb {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
lemma ZgW {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (ZZ ws a b d ka kb).length ≤ cap →
      Zj u T (cap - 1) (ZZ ws a b d ka kb).toFinset) :
    Zj u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using ZJ.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := Zcz tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, Zbb (hn.erase _) b, Zbb hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [ZaF, ZaF, er, he, her]
      exact Zaz a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := Zav kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (ZZ ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, Zav ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (ZZ ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := ZgO tail
    have len : (ZZ ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def ZbQ (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def ZS (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def ZI (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def ZQ (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
lemma ZbR (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((ZQ rest a b z ka kb).map W).toFinset = (ZS rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [ZQ, ZS, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
lemma ZcT (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (ZQ rest a b z ka kb).length = (ZS rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [ZQ, ZS, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
lemma Zgc {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ ZQ rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [ZQ, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
lemma ZdT {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (ZS rest a b z ka kb).Nodup) :
    ((ZQ rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((ZQ rest a b z ka kb).map W).toFinset.card = (ZS rest a b z ka kb).length := by
    rw [ZbR, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, ZcT]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
lemma Zbo : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (Zbo h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
lemma ZeS {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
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
lemma ZdU {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := ZeS h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => Zcq (h2 x hx) (h2 y hy) e⟩
def Zm (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Zj u (W T) k (s.map W).toFinset
lemma Zl (u T k) : Zm u T k [] := fun _ h => by cases h
private lemma Zaj {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || ZI z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || ZI z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact ZgV))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
lemma Zr {u R T E K W'} (hB : Zs T R E = true) (hI : Zm u T K W')
    (h : W'.contains (R.map xN) = true) : ZR u R T (K + 1) := by
  apply Znh hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [ZW, List.map_map, Function.comp_def] using this
def Zc {R S : Type} (rows : S → R) (a : Zh R) : Zh S := fun r => a (rows r)
lemma Zes {R S : Type} (rows : S → R) (k : Bool) (a : Zh R) (ws) :
    (kept k a ws).map (Zc rows) = kept k (Zc rows a) (ws.map (Zc rows)) := by cases k <;> rfl
lemma Zbf {R S : Type} (rows : S → R) (d) (a b : Zh R) :
    Zc rows (comb d a b) = comb d (Zc rows a) (Zc rows b) := by unfold comb; split_ifs <;> rfl
lemma ZeT {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (Zc rows goal) s (ws.map (Zc rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, Zes, Zbf] at ih ⊢; exact Run.two op hd ka kb ih
lemma ZcU {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Zi (Zc rows goal)) {roots : List (Zh S)} {p bank L}
    (hp : Zn u roots p bank) (hs : supply u bank (ws.map (Zc rows)))
    (hl : ∀ q bs, Zn u roots q bs → Zd u bs (Zc rows goal) → L ≤ q) :
    L + mass (ws.map (Zc rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (ZeT rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Zy := Nat × Nat × List Nat × Bool
def Za (u : Bool) (R : List Nat) (T : Nat) (s : Zy) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ ZW R, Zd u (roots.map observe) (Zc f (observe a))) ∧
    ¬Zi (Zc f (observe (W T))) ∧
    ∀ p bank, Zn u (roots.map observe) p bank → Zd u bank (Zc f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def ZcV : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && ZcV xs
lemma ZgX {l : List Nat} (h : ZcV l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [ZcV, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def Zbi : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => Zbi vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
lemma ZbS (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
lemma ZhH (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    Zbi vs w r < 64 := by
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
lemma Zbp (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (Zbi vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [Zbi, ih _ _ hni, Zab, ZbS, decide_eq_false hne, Bool.and_false, Bool.or_false]
lemma ZeU (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (Zbi vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [Zbi, List.getElem_cons_zero]
      rw [Zbp vs _ _ v hv_not, Zab, ZbS, hw v (List.mem_cons_self ..), Zgb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [Zbi, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [Zab, ZbS, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def ZeV (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  ZcV vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := Zbi vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
lemma Ze {u R T E R' E' G d L vs w flip} (_hB : Zs T R E = true) (hB' : Zs G R' E' = true)
    (hL : ZR u R' G L) (h : ZeV u R T R' G d vs w flip = true) : Za u R T (d, L, vs, flip) := by
  have b' := Zbv hB'
  simp only [ZeV, ZgU, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := ZgX hnd
  let f : Row → Row := fun r => ⟨Zbi vs w r.val, ZhH vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := Zk _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ ZW R, Zd u ((ZW R').map observe) (Zc f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : Zc f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, Zk, Zbh ⟨vs[j], hi6⟩ (f r), Zbh ⟨j, hj6⟩ r]
        exact ZeU vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : Zc f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, Zbh ⟨i, hi6⟩ (f r)]
        exact Zbp vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, ZW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : Zc f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, Zk]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact ZaR b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zc f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, Zk]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => ZaR b'.2.2.2.2.2 (by rw [← ZaE (observe (W G))]; exact Zan hc)
  · cases flip
    · have obs : Zc f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, Zk]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zc f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, Zk]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := ZaI hu ha
      rw [ZaE] at ha'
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
def ZeW (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => ZeW u (bif ZbQ u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def ZeX (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Zh Row := Zc f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Zh Row)) (P : List Nat) : Prop := ∀ v ∈ P, Zd u bank (RF f v)
lemma Zbq (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := Zk _ _
lemma Zdr {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [Zk] at h; rw [Zbq, Zbq]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
lemma Zds {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [Zbq]; exact Nat.zero_testBit _
lemma ZgY {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
lemma ZkN {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [Zk] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [Zbq, Zbq]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
lemma Zgd {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Zi (RF f v) := by
      rw [← Zdr dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, Zds]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, ZgY dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
lemma Zni {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Zd u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← Zdr dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, Zds]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, ZgY dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, ZkN dom] at e
    have e' := ZaI hu e; rwa [ZaE] at e'
lemma ZgZ {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : ZbQ u o = true) (hr : Zn u roots p bank) (hP : PS u f bank P)
    (ha : Zd u bank (RF f a)) (hb : Zd u bank (RF f b)) :
    ∃ next, Zn u roots (p + 1) next ∧ PS u f next P ∧ Zd u next (RF f (nb o a b)) ∧ ∀ v, Zd u bank v → Zd u next v := by
  obtain ⟨e, he, heq⟩ := ZhG u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [Zdq, heq, Zdo, Zbf]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := ZcS (d := e) he ha hb
  refine ⟨_, Zn.two op hr hx hy, fun v hv => Zau _ (hP v hv), ?_, fun v hv => Zau _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
lemma ZfO {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Zd u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, Zds⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
lemma Zha {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Zn u roots p bank)
    (hP : PS u f bank P) : ∃ next, Zn u roots (p + cs.length) next ∧ PS u f next (ZeW u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Zn u roots (p + 1) next ∧ PS u f next (bif ZbQ u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : ZbQ u c.1
      · refine ⟨_, Zn.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => Zau _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := ZgZ c.1 _ _ ho hr hP (ZfO hP c.2.1) (ZfO hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev ZU := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def Zaw (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then Zaw u d P vs (Nat.add acc 1)
    else if avD u d P m then Zaw u d P vs acc
    else none
def Zbw (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def Zdt (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : ZU) : Bool :=
  match Zaw u c.1 c.2.2.2 rest 0 with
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
lemma Zbr {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Zd u bank (RF f v) :=
  Zni dom hP (by simpa only [av, avD] using h)
lemma Zbj {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), Zaw u d P l acc = some s0 →
      (∀ v ∈ l, Zd u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [Zaw, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold Zaw at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := Zbj dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Zbr dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := Zbj dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Zbr dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
lemma ZfP {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, Zba]; exact Nat.add_le_add (Zgd dom v) ih
lemma ZdV {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Zh Row)) :
    Zbw d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [Zbw, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (Zgd dom a) _
lemma ZfQ (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((ZS rest a b z ka kb).map observe).map (Zc f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [ZS, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def ZbT (u : Bool) (_R : List Nat) (T : Nat) (c : ZU) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Zh Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Zi (Zc f (observe (W T))) ∧ Zn u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Zn u (roots.map observe) p bank → Zd u bank (Zc f (observe (W T))) → c.2.1 ≤ p
lemma Zhb {u R T c k rest a b o ka kb} (hc : ZbT u R T c) (ho : ZbQ u o = true)
    (nd : (ZS rest a b (nb o a b) ka kb).Nodup)
    (h : Zdt u k rest a b (nb o a b) ka kb c = true) :
    Zj u (W T) k (ZS rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold Zdt at h
  cases hr0 : Zaw u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := Zbj dom hP rest 0 s0 hr0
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
        (sumc c.1 rest + cn c.1 (nb o a b)) + (Zbw c.1 ka a + Zbw c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = Zbw c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = Zbw c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Zn u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Zd u bank' (RF f (nb o a b)) ∧
        (∀ v, Zd u bank v → Zd u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (Zbw c.1 ka a + Zbw c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := ZgZ o a b ho hr hP (Zbr dom hP ha') (Zbr dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, Zbr dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((ZS rest a b (nb o a b) ka kb).map observe).map (Zc f)) := by
      rw [ZfQ]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Zd u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact Zbr dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact Zbr dom r2 (hka rfl)
        · exact kb' v hv
    have bound := ZcU f (ZhF run _ nd rfl) nc r1 supp lo
    rw [ZfQ, Zba] at bound
    have m1 := ZdV dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := ZdV dom kb b (rest.map (RF f))
    have m3 := ZfP dom rest
    have m4 := Zgd dom (nb o a b)
    omega
def ZL (u : Bool) (Z : List Zy) (c : Nat × List (Nat × Nat × Nat)) : ZU :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, ZeW u (ZeX s.1 s.2.2.1) c.2)
lemma Zt {u R T} {Z : List Zy} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, Za u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ZL u Z), ZbT u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (ZeX (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [Zdr dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := Zha q.2 (Zn.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [ZL, Nat.zero_add] using b1, b2, lo⟩
def ZaX (_l : List Nat) (v : Nat) : Nat := v
lemma Zhc : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (ZaX l a) = W (ZaX l b) → W a = W b := by
  intro l hl a b h
  exact h
def Zet (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
lemma Zge {u T k} (l : List Nat) (hT : Zet T l = true) (s : List Nat)
    (h : Zj u (W T) k ((s.map (ZaX l)).map W).toFinset) : Zj u (W T) k (s.map W).toFinset := by
  rw [show (s.map (ZaX l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def Zp (q : KwD) : KwM := q
def Zgf (_T : Nat) (_q : KwD) : Bool := false
def Zhd (_l : List Nat) (_q : KwM) : Bool := false
lemma ZhI {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : Zgf T q = true) (h : Zhd l (Zp q) = true) : Zj false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
lemma Zcd (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
lemma Zdu (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := Zcd (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
lemma ZaY {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
lemma ZaB (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := Zdu b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
lemma ZcC {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
lemma ZeY {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [ZG, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
lemma ZcD {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← ZeY hv]
  rw [ZaB, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
lemma ZaS {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
def ZK (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (ZK N m) (Nat.pow 2 N))
lemma Zcg (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (ZK N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [ZK, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := Zcg N m x hx
    change x * (1 + ZK N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (ZK N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * ZK N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + ZK N m * x * 2 ^ N < 2 ^ N + ZK N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = ZK N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * ZK N m + 1) * 2 ^ N := by rw [Nat.mul_comm (ZK N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
lemma Zch (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (ZK N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (ZK N (m + 1)) = 2 ^ N * Nat.mul x (ZK N m) + x := by
      change x * (1 + ZK N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (ZK N m)]
      rw [Nat.mul_comm (ZK N m) x, Nat.mul_comm (x * ZK N m) (2 ^ N)]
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
      exact Zch N m x hx i' j (by omega) hj
def ZX (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif Zcf w m then blkM else 0) (Nat.mul (ZX blkM pow2N w ms) pow2N)
lemma ZeZ (N w : Nat) : ∀ P : List Nat,
    ZX (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, ZX, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := ZeZ N w ps
    simp only [List.map_cons, ZX, List.length_cons, Nat.succ_mul, ZaA]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change ZX (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
lemma Zfa (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (ZX (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, ZX, Zab, ZaA]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (ZX (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (ZX (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show ZX (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          ZX (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (ZX (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show ZX (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        ZX (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact Zfa N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def ZA (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif Zcf w m then 1 else 0) (Nat.mul (ZA w ms) 2)
lemma ZbG (w : Nat) : ∀ Q : List Nat, ZA w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, ZA, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := ZbG w qs
    simp only [List.map_cons, ZA, List.length_cons, Nat.pow_succ, ZaA]
    change ((bif w.testBit q then 1 else 0) ||| (ZA w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
lemma ZcE (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (ZA w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, ZA, Zab, ZaA]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (ZA w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (ZA w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show ZA w (qs.map (Nat.pow 2)) * 2 = ZA w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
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
      change (ZA w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show ZA w (qs.map (Nat.pow 2)) * 2 = ZA w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact ZcE w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
lemma Zdv {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Zj uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := ZaS hlt hne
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
  · obtain ⟨v, hv, hvp, hvq⟩ := Zcc run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [Zk]; exact hpi.2) (by rw [Zk]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [Zk] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := ZaQ run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [Zk, Zk, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [Zk, Zk]; exact hw0 x hx
def ZbU : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: ZbU 15 [x] xs
  | n + 1, acc, x :: xs => ZbU n (x :: acc) xs
def Zb (l : List α) : List (List α) := ZbU 16 [] l
lemma Zhe {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ ZbU k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold ZbU at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold ZbU at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold ZbU at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
lemma Zhf {l b : List α} {x : α} (hb : b ∈ Zb l) (hx : x ∈ b) : x ∈ l := by
  rcases Zhe hb hx with h | h
  · cases h
  · exact h
def Zbk (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
lemma Zci {l : List α} {i : Nat} {x : α} (h : Zbk (Zb l) i = some x) : x ∈ l := by
  unfold Zbk at h
  cases hb : nth (Zb l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact Zhf (Zbo hb) (Zbo h)
abbrev ZB := List ZU × List KwD × List (List Nat) × List Nat × List Nat
def ZB.cuts (t : ZB) : List ZU := t.1
def ZB.kws (t : ZB) : List KwD := t.2.1
def ZB.perms (t : ZB) : List (List Nat) := t.2.2.1
def ZB.mts (t : ZB) : List Nat := t.2.2.2.1
def ZB.xts (t : ZB) : List Nat := t.2.2.2.2
def ZcW (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List ZU)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match Zbk cuts i with
    | some c => Zdt u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match Zbk kwms (Nat.sub i n0) with
      | some q => Zhd (ZQ rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), Zbk nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := ZQ rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => ZI w s) else kd.all (fun w => ZI (ZaX l w) s))
    | _, _ => false
def ZH : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match ZH ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def Zbl (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZU)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if ZcW u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def ZP (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZU)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match Zbl u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match Zbl u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match Zbl u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  Zbl u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def Zaq (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZU)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZI z0 s then some hs
      else ZP true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || ZI z1 s then some hs1
      else ZP true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || ZI z2 s then some hs2
      else ZP true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || ZI z3 s then some hs3
    else ZP true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZI z0 s then some hs
      else ZP false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || ZI z1 s then some hs1
    else ZP false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def ZcI (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZU)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match Zaq u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => ZcI u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def Zdw (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZU)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match ZcI u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => Zdw u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def ZkO (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := ZX blkM pow2N w PM
  let vw := Nat.mul (ZA w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def Zgg (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZU)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(ZI T s)) then none
  else
    let winfo := s.map (ZkO u blkM pow2N repM allM PM QM)
    Zdw u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (ZH winfo) 0 hs
def Zbx (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZU)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match Zgg u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => Zbx u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev ZC (u : Bool) (R : List Nat) (T : Nat) (t : ZB) : Prop :=
  (∀ c ∈ t.cuts, ZbT u R T c) ∧ t.kws.all (Zgf T) = true ∧ t.perms.all (Zet T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def ZcX (T : Nat) (t : ZB) : Bool :=
  t.kws.all (Zgf T) && t.perms.all (Zet T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
lemma Zz {u R T t} (hc : ∀ c ∈ t.cuts, ZbT u R T c) (h : ZcX T t = true) : ZC u R T t := by
  simp only [ZcX, ZgU, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
lemma Zgh {u R T t k next o rest a b ja jb i} (ht : ZC u R T t)
    (hn : ∀ s ∈ next, Zj u (W T) k (s.map W).toFinset)
    (ho4 : ZbQ u o = true) (nk : (ZS rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ ZQ rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : ZcW u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zb t.cuts) (Zb (t.kws.map Zp)) t.perms (Zb next) rest a b (nb o a b) ja jb i = true) :
    Zj u (W T) k (ZS rest a b (nb o a b) ja jb).toFinset := by
  unfold ZcW at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : Zbk (Zb next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ ZQ rest a b (nb o a b) ja jb, ZI (ZaX l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (Zbo hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [Zet, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← ZbR]
          apply Zge l hsym
          have hsub : (((ZQ rest a b (nb o a b) ja jb).map (ZaX l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((ZQ rest a b (nb o a b) ja jb).map (ZaX l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (ZaX l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, Zhc l hlt5 he⟩
            exact hgen _ (ZdT nk)
          have hcard : (s.map W).toFinset.card ≤ (((ZQ rest a b (nb o a b) ja jb).map (ZaX l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (Zci hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : Zbk (Zb (t.kws.map Zp)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← ZbR]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Zci hg)
          have hqok : Zgf T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (ZQ rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [ZcT]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [ZS, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact ZhI (ZdT nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : Zbk (Zb t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact Zhb (ht.1 q (Zci hg)) ho4 nk hi
def ZaL (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def Zu (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
lemma ZcY (u : Bool) (P Q : List Nat) : Zu u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
lemma ZM {u P Q m1 m2 l1 l2} (h1 : Zu u P Q m1 l1) (h2 : Zu u P Q m2 l2) :
    Zu u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [Zab, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
lemma Zar {u P Q x} (hx : ZaL u P Q x) : Zu u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
lemma ZiV (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (ZA w (Q.map (Nat.pow 2))) (ZK Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    ZaL u P Q (w, ZX (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (ZX (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (ZX (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := ZX (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (ZA w (Q.map (Nat.pow 2))) (ZK N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := ZeZ N w P
  have hvw : vw < 2 ^ (M * N) := Zcg N M (ZA w (Q.map (Nat.pow 2))) (ZbG w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact ZcC
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := Zfa N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [Zch N M (ZA w (Q.map (Nat.pow 2))) (ZbG w Q) i j hi hj, ZcE w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, ZcD hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, ZG, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, ZaK, etu, etv']
    simp only [↓reduceIte]
lemma ZdW (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, ZaL u P Q x) →
    Zu u P Q ((ZH ws).headD 0) (ws.map Prod.fst)
  | [], _ => ZcY u P Q
  | x :: xs, hxs => by
    have ih := ZdW u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := Zar (hxs x (List.mem_cons_self ..))
    unfold ZH
    cases hs : ZH xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [Zab, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact ZM hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using ZM hx ih
lemma ZcZ {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    Zu u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
lemma Zda {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    Zu u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ ZcC
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [ZG, ZcD hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [ZaK, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
lemma Zam (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (ZS rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [ZS, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
lemma ZbV {u : Bool} {R : List Nat} {T0 : Nat} {t : ZB} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : ZC u R T0 t) (hn : ∀ sx ∈ next, Zj u (W T0) k (sx.map W).toFinset)
    (ho4 : ZbQ u o = true) (nk : (ZS (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ ZQ (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : Zu u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (ZS (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : Zbl u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zb t.cuts) (Zb (t.kws.map Zp)) t.perms (Zb next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Zj u (W T0) k (ZS (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold Zbl at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : ZcW u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zb t.cuts) (Zb (t.kws.map Zp)) t.perms (Zb next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact Zgh ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact Zdv ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
lemma Zfb {u : Bool} {R : List Nat} {T0 : Nat} {t : ZB} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : ZC u R T0 t) (hn : ∀ sx ∈ next, Zj u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : Zu u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : Zu u t.mts t.xts kaM [a]) (hkb : Zu u t.mts t.xts kbM [b])
    (hkz : Zu u t.mts t.xts kz [nb o a b])
    (hchk : ZP u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zb t.cuts) (Zb (t.kws.map Zp)) t.perms (Zb next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Zj u (W T0) k (ZS (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : ZbQ u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [ZbQ, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (ZS (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := Zav jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, Zav ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases Zao hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases Zao h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ ZQ (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases Zgc hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold ZP at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := Zb t.cuts
  set kwms := Zb (t.kws.map Zp)
  set nx := Zb next
  set m0 := Nat.lor kRest kz
  cases h1 : Zbl u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : Zbl u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : Zbl u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact ZbV ht hn opk nk sub rlen_eq hfit (ZM hkR hkz) (Zam (prefWs ++ bsWs) a b z false false) hchk
        · exact ZbV ht hn opk nk sub rlen_eq hfit (by have h := ZM (ZM hkR hkz) hkb; rwa [List.append_assoc] at h) (Zam (prefWs ++ bsWs) a b z false true) h3
        · exact ZbV ht hn opk nk sub rlen_eq hfit (by have h := ZM (ZM hkR hkz) hka; rwa [List.append_assoc] at h) (Zam (prefWs ++ bsWs) a b z true false) h2
        · exact ZbV ht hn opk nk sub rlen_eq hfit (by have h := ZM (ZM hkR hkz) (ZM hka hkb); rwa [List.append_assoc] at h) (Zam (prefWs ++ bsWs) a b z true true) h1
lemma ZfG {u : Bool} {R : List Nat} {T : Nat} {t : ZB} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : ZC u R T t) (hn : ∀ sx ∈ next, Zj u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : ZaL u t.mts t.xts (a, ua, va, kaM)) (hb : ZaL u t.mts t.xts (b, ub, vb, kbM))
    (hkR : Zu u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : Zaq u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zb t.cuts) (Zb (t.kws.map Zp)) t.perms (Zb next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Zj u (W T) k (ZS (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    Zfb ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (Zar ha) (Zar hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold Zaq at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZI (Nat.land a b) s then some hs
        else ZP false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zb t.cuts) (Zb (t.kws.map Zp)) t.perms (Zb next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := Zaj hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZI (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := ZcZ (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [ZG, ZG, Zab, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ZG, ZG]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := Zaj hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZI (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := ZcZ (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [ZG, Zab, ZG, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [Zab, Zab]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZI (Nat.land a b) s then some hs
        else ZP true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zb t.cuts) (Zb (t.kws.map Zp)) t.perms (Zb next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZI (Nat.lor a b) s then some hs1
          else ZP true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (Zb t.cuts) (Zb (t.kws.map Zp)) t.perms (Zb next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZI (Nat.xor a (Nat.land a b)) s then some hs2
            else ZP true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (Zb t.cuts) (Zb (t.kws.map Zp)) t.perms (Zb next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := Zaj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZI (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := Zda (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [ZG, ZG]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := Zaj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZI (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := Zda (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [Zab, Zab]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := Zaj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZI (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := Zda (u := true) (z := nb 2 a b) (@ZaY ua ub _ ha.1) (@ZaY va vb _ ha.2.1) (fun i j hi hj => by
              rw [ZaB, ZaB, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [ZaK, ZG, ZaK, ZG]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := Zaj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || ZI (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := Zda (u := true) (z := nb 3 a b) (@ZaY ub ua _ hb.1) (@ZaY vb va _ hb.2.1) (fun i j hi hj => by
              rw [ZaB, ZaB, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [ZaK, ZG, ZaK, ZG]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
lemma ZfR {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZU)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaL u P Q x) → Zu u P Q prefK prefWs →
    ZcI u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (ZH ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      Zu u P Q kRest (pW ++ bW) ∧
      Zaq u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaL u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, ZaL u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := ZdW u P Q tl htl
      unfold ZcI at hgo
      cases hst : ZH tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZH l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZH; cases ZH tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZH (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZH; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : Zu u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := ZM hkP hsf_cov
        cases hpk_eq : Zaq u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : Zu u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZM (Zar hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : ZcI u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (ZH tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
lemma ZiW {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZU)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaL u P Q x) → Zu u P Q prefK prefWs →
    Zdw u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (ZH ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        Zu u P Q kRest (pW ++ bW) ∧
        Zaq u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        Zu u P Q kRest (pW ++ bW) ∧
        Zaq u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaL u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, ZaL u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold Zdw at hgo
      cases hst : ZH tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZH l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZH; cases ZH tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZH (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZH; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : ZcI u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : ZcI u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (ZH tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ZfR tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ZfR tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : Zu u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZM (Zar hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : Zdw u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (ZH tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
lemma ZkP {u R T E t k next s hs hs_out} (hB : Zs T R E = true) (ht : ZC u R T t)
    (hn : ∀ sx ∈ next, Zj u (W T) k (sx.map W).toFinset)
    (h : Zgg u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZK t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zb t.cuts) (Zb (t.kws.map Zp)) t.perms (Zb next) s hs = some hs_out) :
    Zj u (W T) (k + 1) (s.map W).toFinset := by
  have b := Zbv hB
  unfold Zgg at h
  dsimp only at h
  cases hpre : asc s && !(ZI T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := ZdU ha
    have lt := (ZeS ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := Zcq (lt x hx) b.1 e; subst this
      have : ZI x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (ZkO u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (ZK t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, ZaL u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact ZiV u t.mts t.xts (lt w hw)
    apply ZgW ndW hTm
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
    have hgo' : Zdw u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (Zb t.cuts) (Zb (t.kws.map Zp)) t.perms (Zb next)
        s [] winfo s (ZH winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := ZiW winfo s [] 0 hs hs_out hfst.symm hwinfo (ZcY u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        ZaL u t.mts t.xts (p1, u1, v1, k1) → ZaL u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        Zu u t.mts t.xts kRest (pW ++ bW) →
        Zaq u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zb t.cuts) (Zb (t.kws.map Zp)) t.perms (Zb next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Zj u (W T) k (ZS (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact ZfG ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold ZZ at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (Zdq d a c) fits
      have e : (ZZ (s.map W) (W a) (W c) d ka kb).toFinset = (ZS (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold ZZ ZS; rw [Zdq]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold ZZ at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := ZgN hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [Zdq]; exact (ZeN hd _ _).symm) fits
      have e : (ZZ (s.map W) (W a) (W c) d ka kb).toFinset = (ZS (pW ++ bW) c a (nb (ZbK d) c a) kb ka).toFinset := by
        unfold ZZ ZS; rw [Zdq, ZeN hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
lemma Zcj {u R T E t k next} (hB : Zs T R E = true) (ht : ZC u R T t)
    (hn : ∀ sx ∈ next, Zj u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    Zbx u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZK t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zb t.cuts) (Zb (t.kws.map Zp)) t.perms (Zb next) Ws hs = true →
    Zm u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold Zbx at hl
    cases h1 : Zgg u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZK t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (Zb t.cuts) (Zb (t.kws.map Zp)) t.perms (Zb next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact ZkP hB ht hn h1
      · exact Zcj hB ht hn ss hs' hl st hst
def Zhg (t : ZB) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ZK t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ZE (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : ZB)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List ZU)) (kwms : List (List KwM)) : Prop :=
  Zs T R E = true ∧ ZC u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = ZK t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = Zb t.cuts ∧ kwms = Zb (t.kws.map Zp)
lemma Zw {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : Zs T R E = true) (ht : ZC u R T t)
    (hc : Zhg t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    ZE u R T E t n0 n1 blkM M N pow2N repM allM PM QM (Zb t.cuts) (Zb (t.kws.map Zp)) := by
  simp only [Zhg, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
lemma Zf {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : ZE u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : Zm u T k next) (hnl : nl = next.length) (hnx : nx = Zb next)
    (h : Zbx u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    Zm u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact Zcj hB ht hI Wpart hs h
def Zdb (cs : List (List Nat)) (i : Nat) : Nat :=
  match Zbk cs i with | some v => v | none => 0
def Zfc : List Nat → List Nat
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
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: Zfc ws
def Zdx (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => Zdx v n (v :: acc)
def Zbm (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := Zdb pal b
      Zbm pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := Zdb pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        Zbm pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            Zbm pal prev n rest2 (Zdx prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else Zbm pal prev n rest (Zdx prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := Zdb pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            Zbm pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            Zbm pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            Zbm pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            Zbm pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def Zg (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  Zbm pal 0 tokens (Zfc ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ZN : List Sig := ZW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (ZN.getD i.val zero)
lemma ZiX : List.ofFn (fun i : Fin 6 => ZN.getD i.val zero) = ZN := rfl
lemma sampled (r : Row) : List.ofFn (sample r) = ZN.map (bit r) := by rw [← ZiX, List.map_ofFn]; rfl
lemma Zhh : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
lemma ZdX (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (Zk r (xN 0)).trans (Zbh 0 r)
  | ⟨1, _⟩ => exact (Zk r (xN 1)).trans (Zbh 1 r)
  | ⟨2, _⟩ => exact (Zk r (xN 2)).trans (Zbh 2 r)
  | ⟨3, _⟩ => exact (Zk r (xN 3)).trans (Zbh 3 r)
  | ⟨4, _⟩ => exact (Zk r (xN 4)).trans (Zbh 4 r)
  | ⟨5, _⟩ => exact (Zk r (xN 5)).trans (Zbh 5 r)
lemma Zhi (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (ZdX r)
  rw [he]; exact Zhh r
lemma Zfd (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [Zk]; simp only [fOf, Zhi]
lemma ZfS (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates ZN).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← ZgS, ZeQ _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def Zeu (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
lemma Zfe (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (Zeu b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [ZdX]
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
lemma ZfH (x : Fin 6 → Bool) :
    sample (Zeu (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [Zfe]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
lemma ZfI {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates ZN).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates ZN).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← ZfH x]
  change (C.wires (List.ofFn (sample (Zeu (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← ZfS C h C.output (Zeu (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', Zfd]
lemma Zhj (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
lemma Zax (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact Zhj g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma ZaT (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, Zv g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [Zv, h, Bool.true_eq_false] at this
private lemma Zdc (gs : List Gate) (h : gs.countP Zv = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ Zv g = true ∧
      (∀ x ∈ pre, Zv x = false) ∧ (∀ x ∈ post, Zv x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : Zv g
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
      have hz0 : gs.countP Zv = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : Zv x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma Zby (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma Zbz (p q : Nat) (hle : p &&& q = p) :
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
private lemma Zdd {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma Zbg (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma Zff (gs : List Gate) :
    gs.countP Zv + gs.countP (fun q => !Zv q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases Zv g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def Zgi (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
def Zo (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ Zo T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        Zo T n k (m - 1) (insert (neg a) U))
lemma Zo.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, Zo T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
lemma Zo.stop' {T : Sig} (n k m : Nat) (hp : proper T) : Zo T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
lemma Zo.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : Zo T n k m (insert (bin d a b) U)) :
    Zo T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma Zo.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : Zo T n k m (insert (neg a) U)) : Zo T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma Zo.mono {T : Sig} : ∀ {n k m S}, Zo T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → Zo T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
lemma Zo.proper_mem {T : Sig} {n k m S} (h : Zo T n k m S) : ∀ x ∈ S, proper x := by
  refine Zo.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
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
lemma Zo.size {T : Sig} {n k m S} (h : Zo T n k m S) : S.card ≤ k + 1 := by
  refine Zo.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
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
lemma Zo.diff {T : Sig} {n k m S} (h : Zo T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine Zo.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [Zai, Zai, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [ZY, ZY, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
lemma Zcr {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [Zai] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
lemma Zo.markov {T : Sig} {n k m S} (h : Zo T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine Zo.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (Zcr hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (Zcr hd h12) (Zcr hd h23) (Zcr hd h34)⟩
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
        · rw [ZY, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [ZY, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this
noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (Zc f (observe s))
lemma ZaM (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (Zc f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
lemma Zck (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (Zc f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
lemma Zah (f : Row → Row) (a : Sig) :
    Zc f (observe (neg a)) = inv (Zc f (observe a)) := by
  rw [ZfN]; rfl
lemma Zo.contract {T : Sig} {n k m S} (h : Zo T n k m S) (f : Row → Row)
    (nc : ¬Zi (Zc f (observe T))) :
    ∀ {roots : List (Zh Row)} {p bank}, Zn true roots p bank →
      (∀ s ∈ S, Zd true bank (Zc f (observe s))) →
      ∃ q next, Zn true roots q next ∧ Zd true next (Zc f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine Zo.ind (motive := fun k _ S => ∀ {roots : List (Zh Row)} {p bank}, Zn true roots p bank →
      (∀ s ∈ S, Zd true bank (Zc f (observe s))) →
      ∃ q next, Zn true roots q next ∧ Zd true next (Zc f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := ZcB roots d (Or.inl hd) hp ha hb
    rw [← Zbf, ← Zdo] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Zd true n1 (Zc f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Zck f hu] at le2
    have m1 := ZaM f a (insert b U)
    have m2 := ZaM f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Zd true bank (Zc f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [Zah]; exact ZaI rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Zck f hu, Zah, ZcG] at le2
    have m1 := ZaM f a U
    exact ⟨q, nx, r2, hT, by omega⟩
def ZaN (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
lemma Zde {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply Zad; intro r; rw [ZY, Zk, Zk, ZaK]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
lemma Zcs {T Tp : Nat} (h : ZaN T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [ZaN, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, Zde])
lemma ZdY {T Tp : Nat} (h : ZaN T Tp = true) (f : Row → Row) {bank : List (Zh Row)}
    (ha : Zd true bank (Zc f (observe (W T)))) : Zd true bank (Zc f (observe (W Tp))) := by
  rcases Zcs h with e | e
  · rwa [← e]
  · rw [e, Zah] at ha
    have := ZaI rfl ha; rwa [ZaE] at this
lemma ZkQ {T Tp : Nat} (h : ZaN T Tp = true) (f : Row → Row)
    (nc : ¬Zi (Zc f (observe (W Tp)))) : ¬Zi (Zc f (observe (W T))) := by
  rcases Zcs h with e | e
  · rwa [e]
  · rw [e, Zah]; intro hc; exact nc (ZaE (Zc f (observe (W Tp))) ▸ Zan hc)
def ZcJ (k : Nat) (l : List Nat) (c : ZU) : Bool :=
  match Zaw true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma Zgj (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
lemma ZhJ {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : ZU} (hc : ZbT true R Tp c) (hr : ZaN T Tp = true)
    (nd : (l.map W).Nodup) (h : ZcJ k l c = true) : ∀ n m, ¬Zo (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold ZcJ at h
  cases hr0 : Zaw true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := Zbj dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Zd true bank (Zc f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (ZkQ hr f nc) hreach hs
    have hb := lo q nx r2 (ZdY hr f hT)
    rw [Zgj f nd] at le2
    have := ZfP dom l
    omega
def tbP (w r : Nat) : Bool := Zcf w (Nat.pow 2 r)
lemma Zhk (w r : Nat) : tbP w r = w.testBit r := ZaA w r
def Zev (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma Zfg {T k m p q : Nat} {l : List Nat} (h : Zev T m p q l = true) :
    ∀ n, ¬Zo (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [Zev, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, Zhk] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, tp⟩, tq⟩, hl⟩ := h
  let r : Row := ⟨p, hp⟩
  let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (Zk r T).trans tp
  have ts : bit s (W T) = false := (Zk s T).trans tq
  cases hm : Nat.beq m 0
  · obtain ⟨v, hv, hne⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have c := hl x hx
    simp only [hm, Bool.cond_false, beq_iff_eq] at c
    exact hne (by rw [Zk, Zk]; exact c)
  · have lr : LeS (l.map W).toFinset r s := by
      intro e he hre
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have c := hl x hx
      simp only [hm, Bool.cond_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rw [Zk] at hre ⊢
      rcases c with c | c
      · change x.testBit p = true at hre; rw [c] at hre; exact Bool.noConfusion hre
      · exact c
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def Zdf (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
lemma ZdZ {T k m c : Nat} {l : List Nat} (h : Zdf T m c l = true) :
    ∀ n, ¬Zo (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [Zdf, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, Zhk, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, t1⟩, t2⟩, t3⟩, t4⟩, hl⟩ := h
  have l64 : ∀ x, x % 64 < 64 := fun x => Nat.mod_lt _ (by omega)
  let r1 : Row := ⟨c % 64, l64 _⟩
  let r2 : Row := ⟨c / 64 % 64, l64 _⟩
  let r3 : Row := ⟨c / 4096 % 64, l64 _⟩
  let r4 : Row := ⟨c / 262144 % 64, l64 _⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [Zk] at hre ⊢; exact hij x hx hre
  have imp : ∀ {a b : Bool}, (a = false ∨ b = true) → a = true → b = true := by
    intro a b h ha; rcases h with h | h
    · rw [ha] at h; exact Bool.noConfusion h
    · exact h
  exact (run.markov).2 hm r1 r2 r3 r4
    (le r1 r2 fun x hx => imp (hl x hx).1.1) (le r2 r3 fun x hx => imp (hl x hx).1.2) (le r3 r4 fun x hx => imp (hl x hx).2)
    ((Zk _ _).trans t1) ((Zk _ _).trans t2) ((Zk _ _).trans t3) ((Zk _ _).trans t4)
def ZaU (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: ZaU w xs
def ZfT (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || ZI z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def ZfU (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif ZI z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def ZbL (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then ZfT s k m a b (ZaU b (ZaU a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => ZfU s k m a (ZaU a s)) else [])
abbrev ZD := List Nat × Nat × Nat
def ZbM (T : Nat) (cuts : List ZU) (D : List ZD) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => ZcJ k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => ZI x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then Zev T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => Zdf T m c kid
  | none => false
def Zew (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then Zev T m (c / 64) (c % 64) kid else Zdf T m (c - 4096) kid)
def Zbc (T : Nat) (cuts : List ZU) (D : List ZD) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || Zew T CP kid m then Zbc T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif ZbM T cuts D CH kid k m h then Zbc T cuts D CH CP ks hs' else none
def Zex (T : Nat) (cuts : List ZU) (D : List ZD) (CH CP : List Nat) (e : ZD) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZI T e.1) then Zbc T cuts D CH CP (ZbL e.1 e.2.1 e.2.2) hs else none
def ZcQ (T : Nat) (cuts : List ZU) (D : List ZD) (CH CP : List Nat) : List ZD → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match Zex T cuts D CH CP e hs with
    | none => false
    | some hs' => ZcQ T cuts D CH CP es hs'
def Ziy (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else Zdb WS (c % B - 1) :: Ziy WS B f (c / B)
def Zas (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List ZD :=
  cs.map (fun c => (Ziy WS B 16 (c / 4), t - c % 4, c % 4))
def unW (n : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => n % 18446744073709551616 :: unW (n / 18446744073709551616) f
def Zae (nc nD : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | p, h :: hs =>
    bif Nat.ble 1048576 h then (nc + (p + (h - 1048576) - 128)) :: Zae nc nD (p + (h - 1048576) - 128) hs
    else h :: Zae nc nD (bif Nat.ble nc h && Nat.blt h (nc + nD) then h - nc else p) hs
def Ziz (T : Nat) (e : ZD) : Prop := ∀ n, ¬Zo (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def Zq (T : Nat) (D : List ZD) : Prop := ∀ e ∈ D, Ziz T e
lemma Zdg (T : Nat) : Zq T [] := fun _ h => by cases h
lemma Zx {T D1 D2} (h1 : Zq T D1) (h2 : Zq T D2) : Zq T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
lemma Zbs {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    Zbc T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || Zew T CP x.1 x.2.2) = true ∨
      ∃ h, ZbM T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold Zbc at hc
    cases he : (Nat.blt (k + 1) kid.length || Zew T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : ZbM T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact Zbs ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact Zbs ks hs r hc x hx
lemma ZhK {R : List Nat} {Tp T : Nat} {cuts : List ZU} {D : List ZD} {CH CP : List Nat}
    (hraw : ZaN T Tp = true) (hcuts : ∀ x ∈ cuts, ZbT true R Tp x) (hD : Zq T D)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || Zew T CP kid m) = true ∨ ∃ h, ZbM T cuts D CH kid k m h = true) :
    ∀ n, ¬Zo (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
      cases hb : Nat.blt c 4096
      · rw [hb] at hc; exact ZdZ hc n run
      · rw [hb] at hc; exact Zfg hc n run
  unfold ZbM at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact ZdZ h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact Zfg h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (Zbo hn)
        have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have := hsub x hx
          simp only [ZI, List.any_eq_true] at this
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
      exact ZhJ (hcuts c (Zbo hn)) hraw nd h n m run
lemma ZbW {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (ZaU w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := ZbW hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [ZaU, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (Zcq (h x (List.mem_cons_self ..)) hw h')
      simp only [ZaU, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
lemma Zfh (w : Nat) : ∀ (l : List Nat), ∀ x ∈ ZaU w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold ZaU at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (Zfh w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
lemma Zhl {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
lemma ZfV {z : Nat} {s : List Nat} (h : z ∈ s) : ZI z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
lemma ZhL (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
lemma Zfi {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : ZI z s = false := by
  cases hm1 : ZI z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)
lemma Zgk {R : List Nat} {Tp T : Nat} {cuts : List ZU} {D : List ZD} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaN T Tp = true) (hcuts : ∀ x ∈ cuts, ZbT true R Tp x) (hD : Zq T D)
    {e : ZD} {hs r : List Nat} (h : Zex T cuts D CH CP e hs = some r) : Ziz T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold Zex at h
  cases hst : (asc s && !(ZI T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := ZdU hasc
  have s64 := (ZeS hasc).2
  have allk := Zbs _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ ZbL s k m, (x.1.map W).Nodup → ∀ n, ¬Zo (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => ZhK hraw hcuts hD nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [Zcq (s64 a ha) hT ea] at ha
    rw [ZfV ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [Zcq (s64 a ha) hT ea] at ha
    rw [ZfV ha] at hTs; exact Bool.noConfusion hTs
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
        rw [Zdq]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, Zhl hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := ZaU y (ZaU x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := ZbW (s64 x hx) s s64'
        have h2 := ZbW (s64 y hy) (ZaU x s) (fun t ht => s64 t (Zfh _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ ZbL s k m := by
        unfold ZbL
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold ZfT
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || ZI (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, ZgV])⟩, Zfi hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, ZbP, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [Zbb (swnd.erase _), Zbb swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (Zcq (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, ZaF, ZaF, restS, Zeq]
        congr 1
        exact Zaz (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, Zav ka _ _ (Zav kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases Zao hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases Zao hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases Zao hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := Zde.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := ZaU a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := ZbW (s64 a ha) s s64'
    have kmem : kid ∈ ZbL s k m := by
      unfold ZbL
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold ZfU
      dsimp only; rw [Zfi hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, ZbP, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, ZaF, Zbb swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact ZhL (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, Zav ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases Zao hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
lemma Zfj {R : List Nat} {Tp T : Nat} {cuts : List ZU} {D : List ZD} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaN T Tp = true) (hcuts : ∀ x ∈ cuts, ZbT true R Tp x) (hD : Zq T D) :
    ∀ (D' : List ZD) (hs : List Nat), ZcQ T cuts D CH CP D' hs = true → Zq T D'
  | [], _, _ => Zdg T
  | e :: es, hs, h => by
    unfold ZcQ at h
    cases hst : Zex T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Zgk hT hraw hcuts hD hst
      · exact Zfj hT hraw hcuts hD es hs' h x hx
lemma ZcF {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
lemma Zgl (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (Zv g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (Zv g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : Zv g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => Zbu a)
    have r := ZhE false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold Zay represented at r; rw [Zbu] at r
      exact absurd hp (r.resolve_left hn)
    · rw [Zbu] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [Zv] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := ZbO hp
      exact ⟨w.getD i zero, ZcF rfl pa.1, pa, rfl⟩
lemma ZhM {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, Zo T n (gs.countP (fun g => !Zv g)) (gs.countP Zv) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, Zo.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !Zv g) = gs.countP (fun g => !Zv g) + (if Zv g then 0 else 1) := by
      rw [List.countP_cons]; try (cases Zv g <;> simp)
    have c2 : (g :: gs).countP Zv = gs.countP Zv + (if Zv g then 1 else 0) := by
      rw [List.countP_cons]; try (cases Zv g <;> simp)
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
      rcases Zgl w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply Zo.two' hd pa pb hab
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
        · apply Zo.one' pa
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
lemma ZfJ {T p0 p1 p2 p3 : Nat} (hnm : Zgi T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP Zv := by
  classical
  simp only [Zgi, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  have twoNots : 2 ≤ C.gates.countP Zv := by
    by_contra hlt2
    have hle1 : C.gates.countP Zv ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := Zhh ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP Zv) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, Zv g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        Zax C.gates (ZaT C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (Zbz p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP Zv = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := Zdc C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [Zv, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        Zax pre (ZaT pre lgpre hpre) (x p0) (x p1) rfl (Zbz p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        Zax pre (ZaT pre lgpre hpre) (x p1) (x p2) rfl (Zbz p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        Zax pre (ZaT pre lgpre hpre) (x p2) (x p3) rfl (Zbz p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [Zby, Zby]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [Zby, Zby]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := Zbg g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := Zbg g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := Zdd l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply Zax post (ZaT post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := Zbg g hgop hpre01 hv1
        have hstep01 := Zdd l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply Zax post (ZaT post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
lemma ZcR {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : ZaN T Tp = true) (hnm : Zgi T p0 p1 p2 p3 = true)
    (hB : Zs Tp [0, 1, 2, 3, 4, 5] E = true) (hf : ZR true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : Zq T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := ZfJ hnm C legal correct
  have hsum := Zff C.gates
  have b := Zbv hB
  have hT64 : T < 2 ^ 64 := by simp only [ZaN, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases Zcs hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply ZbO; rw [ZeO]; exact b.2.2.2.2.2
  have goalEq : (execute C.gates ZN).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (ZfS C legal C.output r).trans ((correct (sample r)).trans (Zfd T r).symm)
  obtain ⟨n, S, run, sub⟩ := ZhM C.gates ZN legal pT (ZcF goalEq pT.1)
  have eqS : S = ZN.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases Zcs hraw with e | e
        · rwa [e]
        · rw [e, ZY, ZY]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP Zv
  · have nc : ¬Zi (Zc id (observe (W T))) := ZaR pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (Zn.start (u := true) (roots := ZN.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (ZdY hraw id hT)
    omega
  · have m2 : C.gates.countP Zv = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = ZN.toFinset := by
      simp only [ZN, ZW, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xffffffff00000000
def w2 : Nat := 0xcccccccccccccccc
def w3 : Nat := 0xf0f0f0f0f0f0f0f0
def w4 : Nat := 0xff00ff00ff00ff00
def w5 : Nat := 0xffff0000ffff0000
def w6 : Nat := 0xffffffffff00ff00
def w7 : Nat := 0xffffaaaaffffaaaa
def w8 : Nat := 0x505050505050505
def w9 : Nat := 0xfafafafafafafafa
def w10 : Nat := 0x3333333333333333
def w11 : Nat := 0xffffccccffffcccc
def w12 : Nat := 0xaa00aa00aa00aa00
def w13 : Nat := 0xeeeeeeeeeeeeeeee
def w14 : Nat := 0xffffffffaaaaaaaa
def w15 : Nat := 0xc0c0c0c0c0c0c0c0
def w16 : Nat := 0xf0f00000f0f00000
def w17 : Nat := 0xfffff0f0fffff0f0
def w18 : Nat := 0xffffc0c0ffffc0c0
def w19 : Nat := 0xffffffff05050505
def w20 : Nat := 0xffffff00ffffff00
def w21 : Nat := 0xcccc0000cccc0000
def w22 : Nat := 0xf000f000f000f000
def w23 : Nat := 0xeaeaeaeaeaeaeaea
def w24 : Nat := 0xf0f0f0f0f000f000
def w25 : Nat := 0xf3f3f3f3f3f3f3f3
def w26 : Nat := 0xffff3333ffff3333
def w27 : Nat := 0xffffeeeeffffeeee
def w28 : Nat := 0xafafafafafafafaf
def w29 : Nat := 0xff05ff05ff05ff05
def w30 : Nat := 0xff000000ff00
def w31 : Nat := 0x5050505050505050
def w32 : Nat := 0xa0a0a0a0a0a0a0a0
def w33 : Nat := 0xff000000ff000000
def w34 : Nat := 0xffaaffaaffaaffaa
def w35 : Nat := 0xfff0fff0fff0fff0
def w36 : Nat := 0xfffffffff0f0f0f0
def w37 : Nat := 0xffffffffffff0000
def w38 : Nat := 0xf0f0a0a0f0f0a0a0
def w39 : Nat := 0xfa00fa00fa00fa00
def w40 : Nat := 0x111100001111
def w41 : Nat := 0xfafafafafa00fa00
def w42 : Nat := 0xfffffffffa00fa00
def w43 : Nat := 0xa0a0a0a0a0a0a0a
def w44 : Nat := 0xf000f000f000f0
def w45 : Nat := 0x5555000055550000
def w46 : Nat := 0x8888888888888888
def w47 : Nat := 0xaaaa0000aaaa
def w48 : Nat := 0xcccc0000cccc
def w49 : Nat := 0xaaaa0000aaaa0000
def w50 : Nat := 0xcc00cc00cc00cc00
def w51 : Nat := 0xbbbbbbbbbbbbbbbb
def w52 : Nat := 0xcccccccccc00cc00
def w53 : Nat := 0xfafaaaaafafaaaaa
def w54 : Nat := 0xfafafafa00000000
def w55 : Nat := 0x1515151515151515
def w56 : Nat := 0xffffffffff05ff05
def w57 : Nat := 0x505050505ff05ff

def ZcK : Nat := 3327647950551526958
def Zfk : List Nat := [0,1,2]
def ZkR : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
lemma Zaf : Zs ZcK Zfk ZkR = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkS : List Zy := []
lemma ZiY : ∀ p ∈ ZkS, Za true Zfk ZcK p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zoq : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zgm : ZB := (Zoq.map (ZL true ZkS),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Znj : ZC true Zfk ZcK Zgm := Zz (Zt ZiY (by decide +kernel)) (by decide +kernel)
def Znk : List Nat := [2,4,8,32]
def Znl : List Nat := [1,16,64,128]
def ZkT := Zb Zgm.cuts
def ZkU := Zb (Zgm.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkV : ZE true Zfk ZcK ZkR Zgm 0 0 15 4 4 16 4369 65535 Znk Znl ZkT ZkU := Zw Zaf Znj (by decide +kernel)
set_option maxRecDepth 16384 in
def Zor : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zfl : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkW : Zm true ZcK 2 Zfl := Zf (nl := 0) (nx := []) (Zg Zor 0 []) ZkV (Zl true ZcK 1) rfl rfl (by decide +kernel)
def Zpg := Zb Zfl
set_option maxRecDepth 16384 in
lemma Zph : 1 = Zfl.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zak : ZR true Zfk ZcK 3 := Zr Zaf ZkW (by decide +kernel)

def ZbH : Nat := 776882790012029640
def ZcL : List Nat := [0,1,2,3]
def ZkX : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZaG : Zs ZbH ZcL ZkX = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZkY : Za true ZcL ZbH (43690,3,[1,3,2],false) := Ze (w := 1) ZaG Zaf Zak (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZkZ : Za true ZcL ZbH (52428,3,[0,2,3],false) := Ze (w := 2) ZaG Zaf Zak (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZhN : List Zy := [(43690,3,[1,3,2],false),(52428,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZiZ : ∀ p ∈ ZhN, Za true ZcL ZbH p := by
  intro p hp
  simp only [ZhN, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ZkY
  · exact ZkZ
set_option maxRecDepth 16384 in
def Zos : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def Zgn : ZB := (Zos.map (ZL true ZhN),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Znm : ZC true ZcL ZbH Zgn := Zz (Zt ZiZ (by decide +kernel)) (by decide +kernel)
def Znn : List Nat := [8,64,128,512,2048]
def Zno : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def Zla := Zb Zgn.cuts
def Zlb := Zb (Zgn.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zhm : ZE true ZcL ZbH ZkX Zgn 2 2 2047 5 11 2048 17600780175361 36028797018963967 Znn Zno Zla Zlb := Zw ZaG Znm (by decide +kernel)
set_option maxRecDepth 16384 in
def Zlc : List (List Nat) := [[0,3,1,2]]
set_option maxRecDepth 16384 in
def Zfm : List (List Nat) := [[0xcc00cc00cc00cc,w0,w3,w4],[w43,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zld : Zm true ZbH 3 Zfm := Zf (nl := 0) (nx := []) (Zg Zlc 0 []) Zhm (Zl true ZbH 2) rfl rfl (by decide +kernel)
def Zle := Zb Zfm
set_option maxRecDepth 16384 in
lemma Zlf : 2 = Zfm.length := rfl
set_option maxRecDepth 16384 in
def Zfn : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zlg : Zm true ZbH 4 Zfn := Zf (nl := 2) (nx := Zle) (Zg Zlc 4 [12816]) Zhm Zld Zlf rfl (by decide +kernel)
def Zpi := Zb Zfn
set_option maxRecDepth 16384 in
lemma Zpj : 1 = Zfn.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zbt : ZR true ZcL ZbH 5 := Zr ZaG Zlg (by decide +kernel)

def Zcl : Nat := 38545029388103808
def Zdy : List Nat := [0,1,2,3,4]
def Zlh : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
lemma Zfo : Zs Zcl Zdy Zlh = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zli : Za true Zdy Zcl (3435973836,5,[0,2,3,4],false) := Ze (w := 2) Zfo ZaG Zbt (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZhO : List Zy := [(3435973836,5,[0,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zja : ∀ p ∈ ZhO, Za true Zdy Zcl p := by
  intro p hp
  simp only [ZhO, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zli
set_option maxRecDepth 16384 in
def Zot : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zgo : ZB := (Zot.map (ZL true ZhO),[],[[]],[7,12,13,14,15,19,23],[0,1,2,3,4,5,6,8,9,10,11,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Znp : ZC true Zdy Zcl Zgo := Zz (Zt Zja (by decide +kernel)) (by decide +kernel)
def Znq : List Nat := [128,4096,8192,16384,32768,524288,8388608]
def Znr : List Nat := [1,2,4,8,16,32,64,256,512,1024,2048,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zlj := Zb Zgo.cuts
def Zlk := Zb (Zgo.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zll : ZE true Zdy Zcl Zlh Zgo 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) Znq Znr Zlj Zlk := Zw Zfo Znp (by decide +kernel)
set_option maxRecDepth 16384 in
def Zou : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zfp : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zlm : Zm true Zcl 5 Zfp := Zf (nl := 0) (nx := []) (Zg Zou 2 [2272]) Zll (Zl true Zcl 4) rfl rfl (by decide +kernel)
def Zpk := Zb Zfp
set_option maxRecDepth 16384 in
lemma Zpl : 1 = Zfp.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zln : ZR true Zdy Zcl 6 := Zr Zfo Zlm (by decide +kernel)

def ZcM : Nat := 12442509728149187756
def Zfq : List Nat := [0,1,2]
def Zlo : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma ZbX : Zs ZcM Zfq Zlo = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlp : List Zy := []
lemma Zjb : ∀ p ∈ Zlp, Za true Zfq ZcM p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zov : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zgp : ZB := (Zov.map (ZL true Zlp),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zns : ZC true Zfq ZcM Zgp := Zz (Zt Zjb (by decide +kernel)) (by decide +kernel)
def Znt : List Nat := [4,8,32,128]
def Znu : List Nat := [1,2,16,64]
def Zlq := Zb Zgp.cuts
def Zlr := Zb (Zgp.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zls : ZE true Zfq ZcM Zlo Zgp 0 0 15 4 4 16 4369 65535 Znt Znu Zlq Zlr := Zw ZbX Zns (by decide +kernel)
set_option maxRecDepth 16384 in
def Zow : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zfr : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zlt : Zm true ZcM 2 Zfr := Zf (nl := 0) (nx := []) (Zg Zow 0 []) Zls (Zl true ZcM 1) rfl rfl (by decide +kernel)
def Zpm := Zb Zfr
set_option maxRecDepth 16384 in
lemma Zpn : 1 = Zfr.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZcN : ZR true Zfq ZcM 3 := Zr ZbX Zlt (by decide +kernel)

def Zcm : Nat := 9851774511022115000
def Zdz : List Nat := [0,1,2,3]
def Zlu : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma Zfs : Zs Zcm Zdz Zlu = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zlv : Za true Zdz Zcm (255,3,[0,2,1],false) := Ze (w := 0) Zfs ZbX ZcN (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZhP : List Zy := [(255,3,[0,2,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjc : ∀ p ∈ ZhP, Za true Zdz Zcm p := by
  intro p hp
  simp only [ZhP, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zlv
set_option maxRecDepth 16384 in
def Zox : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zgq : ZB := (Zox.map (ZL true ZhP),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Znv : ZC true Zdz Zcm Zgq := Zz (Zt Zjc (by decide +kernel)) (by decide +kernel)
def Znw : List Nat := [8,16,32,128,2048,32768]
def Znx : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def Zlw := Zb Zgq.cuts
def Zlx := Zb (Zgq.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zly : ZE true Zdz Zcm Zlu Zgq 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 Znw Znx Zlw Zlx := Zw Zfs Znv (by decide +kernel)
set_option maxRecDepth 16384 in
def Zoy : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zft : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zlz : Zm true Zcm 3 Zft := Zf (nl := 0) (nx := []) (Zg Zoy 1 [0]) Zly (Zl true Zcm 2) rfl rfl (by decide +kernel)
def Zpo := Zb Zft
set_option maxRecDepth 16384 in
lemma Zpp : 1 = Zft.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZlA : ZR true Zdz Zcm 4 := Zr Zfs Zlz (by decide +kernel)

def ZcO : Nat := 12609708415564820222
def Zfu : List Nat := [0,1,2,3]
def ZlB : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma ZhQ : Zs ZcO Zfu ZlB = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlC : List Zy := []
lemma Zjd : ∀ p ∈ ZlC, Za true Zfu ZcO p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zoz : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zgr : ZB := (Zoz.map (ZL true ZlC),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zny : ZC true Zfu ZcO Zgr := Zz (Zt Zjd (by decide +kernel)) (by decide +kernel)
def Znz : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def ZnA : List Nat := [1,256,4096,16384]
def ZlD := Zb Zgr.cuts
def ZlE := Zb (Zgr.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZlF : ZE true Zfu ZcO ZlB Zgr 0 0 15 12 4 16 18764998447377 281474976710655 Znz ZnA ZlD ZlE := Zw ZhQ Zny (by decide +kernel)
set_option maxRecDepth 16384 in
def ZoA : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zfv : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZlG : Zm true ZcO 3 Zfv := Zf (nl := 0) (nx := []) (Zg ZoA 0 []) ZlF (Zl true ZcO 2) rfl rfl (by decide +kernel)
def Zpq := Zb Zfv
set_option maxRecDepth 16384 in
lemma Zpr : 1 = Zfv.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoB : ZR true Zfu ZcO 4 := Zr ZhQ ZlG (by decide +kernel)

def Zcn : Nat := 264027556895392682
def ZdA : List Nat := [0,1,2,3]
def ZlH : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zgs : Zs Zcn ZdA ZlH = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZlI : Za true ZdA Zcn (3855,3,[0,3,1],false) := Ze (w := 0) Zgs Zaf Zak (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZhR : List Zy := [(3855,3,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zje : ∀ p ∈ ZhR, Za true ZdA Zcn p := by
  intro p hp
  simp only [ZhR, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZlI
set_option maxRecDepth 16384 in
def ZoC : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zgt : ZB := (ZoC.map (ZL true ZhR),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZnB : ZC true ZdA Zcn Zgt := Zz (Zt Zje (by decide +kernel)) (by decide +kernel)
def ZnC : List Nat := [2,8,32,128,256,512]
def ZnD : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def ZlJ := Zb Zgt.cuts
def ZlK := Zb (Zgt.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZlL : ZE true ZdA Zcn ZlH Zgt 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 ZnC ZnD ZlJ ZlK := Zw Zgs ZnB (by decide +kernel)
set_option maxRecDepth 16384 in
def ZoD : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zfw : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZlM : Zm true Zcn 3 Zfw := Zf (nl := 0) (nx := []) (Zg ZoD 1 [0]) ZlL (Zl true Zcn 2) rfl rfl (by decide +kernel)
def Zps := Zb Zfw
set_option maxRecDepth 16384 in
lemma Zpt : 1 = Zfw.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoE : ZR true ZdA Zcn 4 := Zr Zgs ZlM (by decide +kernel)

def Zco : Nat := 12465028069888666876
def ZdB : List Nat := [0,1,2,3]
def ZlN : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma Zgu : Zs Zco ZdB ZlN = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZlO : Za true ZdB Zco (65280,3,[0,1,2],false) := Ze (w := 8) Zgu ZbX ZcN (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZhS : List Zy := [(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjf : ∀ p ∈ ZhS, Za true ZdB Zco p := by
  intro p hp
  simp only [ZhS, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZlO
set_option maxRecDepth 16384 in
def ZoF : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zgv : ZB := (ZoF.map (ZL true ZhS),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZnE : ZC true ZdB Zco Zgv := Zz (Zt Zjf (by decide +kernel)) (by decide +kernel)
def ZnF : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def ZnG : List Nat := [1,2,256,512,4096,16384]
def ZlP := Zb Zgv.cuts
def ZlQ := Zb (Zgv.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZlR : ZE true ZdB Zco ZlN Zgv 1 1 63 10 6 64 18300341342965825 1152921504606846975 ZnF ZnG ZlP ZlQ := Zw Zgu ZnE (by decide +kernel)
set_option maxRecDepth 16384 in
def ZoG : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zfx : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZlS : Zm true Zco 3 Zfx := Zf (nl := 0) (nx := []) (Zg ZoG 1 [0]) ZlR (Zl true Zco 2) rfl rfl (by decide +kernel)
def Zpu := Zb Zfx
set_option maxRecDepth 16384 in
lemma Zpv : 1 = Zfx.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoH : ZR true ZdB Zco 4 := Zr Zgu ZlS (by decide +kernel)

def Zal : Nat := 9851868261568273916
def ZaO : List Nat := [0,1,2,3,4]
def ZlT : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
lemma ZaV : Zs Zal ZaO ZlT = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZlU : Za true ZaO Zal (4294901760,4,[0,1,2,3],false) := Ze (w := 16) ZaV Zfs ZlA (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZlV : Za true ZaO Zal (65535,4,[1,2,3,0],false) := Ze (w := 0) ZaV ZhQ ZoB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZlW : Za true ZaO Zal (858993459,4,[2,0,4,3],false) := Ze (w := 0) ZaV Zgs ZoE (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZlX : Za true ZaO Zal (16711935,4,[0,2,1,4],false) := Ze (w := 0) ZaV Zgu ZoH (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZlY : Za true ZaO Zal (286331153,3,[2,3,4],false) := Ze (w := 0) ZaV Zaf Zak (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZlZ : Za true ZaO Zal (5570645,3,[2,1,4],false) := Ze (w := 0) ZaV Zaf Zak (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zma : Za true ZaO Zal (251662080,3,[4,0,1],true) := Ze (w := 8) ZaV Zaf Zak (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zmb : Za true ZaO Zal (4042260480,3,[3,1,0],true) := Ze (w := 20) ZaV Zaf Zak (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zmc : Za true ZaO Zal (4042322160,5,[3,4,1,0],true) := Ze (w := 4) ZaV ZaG Zbt (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZhT : List Zy := [(4294901760,4,[0,1,2,3],false),(65535,4,[1,2,3,0],false),(858993459,4,[2,0,4,3],false),(16711935,4,[0,2,1,4],false),(286331153,3,[2,3,4],false),(5570645,3,[2,1,4],false),(251662080,3,[4,0,1],true),(4042260480,3,[3,1,0],true),(4042322160,5,[3,4,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjg : ∀ p ∈ ZhT, Za true ZaO Zal p := by
  intro p hp
  simp only [ZhT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZlU
  · exact ZlV
  · exact ZlW
  · exact ZlX
  · exact ZlY
  · exact ZlZ
  · exact Zma
  · exact Zmb
  · exact Zmc
set_option maxRecDepth 16384 in
def ZoI : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
set_option maxRecDepth 16384 in
def Zgw : ZB := (ZoI.map (ZL true ZhT),[],[[]],[2,3,4,5,6,7,8,10,11,12,14,15,19,20,21,23,27,31],[0,1,9,13,16,17,18,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZnH : ZC true ZaO Zal Zgw := Zz (Zt Zjg (by decide +kernel)) (by decide +kernel)
def ZnI : List Nat := [4,8,16,32,64,128,256,1024,2048,4096,16384,32768,524288,1048576,2097152,8388608,134217728,2147483648]
def ZnJ : List Nat := [1,2,512,8192,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def Zmd := Zb Zgw.cuts
def Zme := Zb (Zgw.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zfy : ZE true ZaO Zal ZlT Zgw 9 9 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) ZnI ZnJ Zmd Zme := Zw ZaV ZnH (by decide +kernel)
set_option maxRecDepth 16384 in
def ZhU : List (List Nat) := [[4,6,5,8,7,0,1,2,9,3,13,12,10,14,11]]
set_option maxRecDepth 16384 in
def Zfz : List (List Nat) := [[w0,w2,0xccfcccfcccfcccfc,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zmf : Zm true Zal 4 Zfz := Zf (nl := 0) (nx := []) (Zg ZhU 1 [1]) Zfy (Zl true Zal 3) rfl rfl (by decide +kernel)
def Zmg := Zb Zfz
set_option maxRecDepth 16384 in
lemma Zmh : 1 = Zfz.length := rfl
set_option maxRecDepth 16384 in
def ZfA : List (List Nat) := [[w44,w0,w2,w4,w5],[0x3030303030303030,w0,w2,w4,w5],[0x3300330033003300,w0,w2,w3,w5],[w45,w0,w2,w3,w4],[w0,w2,w3,w4,w7],[w0,w2,w3,0xffccffccffccffcc,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zmi : Zm true Zal 5 ZfA := Zf (nl := 1) (nx := Zmg) (Zg ZhU 43 [0xe0111e4910e21e18,0xe020e055001e2111,0xe0220e0440e0221,0x2e12e01]) Zfy Zmf Zmh rfl (by decide +kernel)
def Zmj := Zb ZfA
set_option maxRecDepth 16384 in
lemma Zmk : 6 = ZfA.length := rfl
set_option maxRecDepth 16384 in
def ZfB : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zml : Zm true Zal 6 ZfB := Zf (nl := 6) (nx := Zmj) (Zg ZhU 33 [0x30b65a52e20e32e0,0x65573b972b171b2e,0x65562e481e3]) Zfy Zmi Zmk rfl (by decide +kernel)
def Zpw := Zb ZfB
set_option maxRecDepth 16384 in
lemma Zpx : 1 = ZfB.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zmm : ZR true ZaO Zal 7 := Zr ZaV Zml (by decide +kernel)

def ZbI : Nat := 9849522676848167088
def ZcP : List Nat := [0,1,2,3]
def Zmn : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
lemma ZbJ : Zs ZbI ZcP Zmn = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zmo : Za true ZcP ZbI (43690,3,[1,2,3],false) := Ze (w := 1) ZbJ ZbX ZcN (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zmp : Za true ZcP ZbI (61680,3,[3,1,0],true) := Ze (w := 4) ZbJ Zaf Zak (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZhV : List Zy := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjh : ∀ p ∈ ZhV, Za true ZcP ZbI p := by
  intro p hp
  simp only [ZhV, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Zmo
  · exact Zmp
set_option maxRecDepth 16384 in
def ZoJ : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def Zgx : ZB := (ZoJ.map (ZL true ZhV),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZnK : ZC true ZcP ZbI Zgx := Zz (Zt Zjh (by decide +kernel)) (by decide +kernel)
def ZnL : List Nat := [16,32,128,2048,32768]
def ZnM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def Zmq := Zb Zgx.cuts
def Zmr := Zb (Zgx.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zhn : ZE true ZcP ZbI Zmn Zgx 2 2 2047 5 11 2048 17600780175361 36028797018963967 ZnL ZnM Zmq Zmr := Zw ZbJ ZnK (by decide +kernel)
set_option maxRecDepth 16384 in
def Zms : List (List Nat) := [[3,0,1,2]]
set_option maxRecDepth 16384 in
def ZfC : List (List Nat) := [[w44,w0,w2,w4],[w46,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zmt : Zm true ZbI 3 ZfC := Zf (nl := 0) (nx := []) (Zg Zms 0 []) Zhn (Zl true ZbI 2) rfl rfl (by decide +kernel)
def Zmu := Zb ZfC
set_option maxRecDepth 16384 in
lemma Zmv : 2 = ZfC.length := rfl
set_option maxRecDepth 16384 in
def ZfD : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zmw : Zm true ZbI 4 ZfD := Zf (nl := 2) (nx := Zmu) (Zg Zms 4 [12816]) Zhn Zmt Zmv rfl (by decide +kernel)
def Zpy := Zb ZfD
set_option maxRecDepth 16384 in
lemma Zpz : 1 = ZfD.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZdC : ZR true ZcP ZbI 5 := Zr ZbJ Zmw (by decide +kernel)

def ZbA : Nat := 12153241773730757888
def Zct : List Nat := [0,1,2,3,4]
def ZiA : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,9,13),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
lemma Zdh : Zs ZbA Zct ZiA = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zji : Za true Zct ZbA (252645135,5,[1,0,3,4],false) := Ze (w := 0) Zdh ZbJ ZdC (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zgy : List Zy := [(252645135,5,[1,0,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZhW : ∀ p ∈ Zgy, Za true Zct ZbA p := by
  intro p hp
  simp only [Zgy, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zji
set_option maxRecDepth 16384 in
def ZnN : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zey : ZB := (ZnN.map (ZL true Zgy),[],[[]],[8,10,11,12,13,14,15,19,21,23,27,29,31],[0,1,2,3,4,5,6,7,9,16,17,18,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zmx : ZC true Zct ZbA Zey := Zz (Zt ZhW (by decide +kernel)) (by decide +kernel)
def Zmy : List Nat := [256,1024,2048,4096,8192,16384,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def Zmz : List Nat := [1,2,4,8,16,32,64,128,512,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def Zjj := Zb Zey.cuts
def Zjk := Zb (Zey.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjl : ZE true Zct ZbA ZiA Zey 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) Zmy Zmz Zjj Zjk := Zw Zdh Zmx (by decide +kernel)
set_option maxRecDepth 16384 in
def ZnO : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZdD : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjm : Zm true ZbA 5 ZdD := Zf (nl := 0) (nx := []) (Zg ZnO 2 [2272]) Zjl (Zl true ZbA 4) rfl rfl (by decide +kernel)
def ZoK := Zb ZdD
set_option maxRecDepth 16384 in
lemma ZoL : 1 = ZdD.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZiB : ZR true Zct ZbA 6 := Zr Zdh Zjm (by decide +kernel)

def ZbB : Nat := 150289495656624
def Zcu : List Nat := [0,1,2,3,4]
def ZiC : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
lemma Zez : Zs ZbB Zcu ZiC = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zjn : Za true Zcu ZbB (65535,5,[0,1,2,3],false) := Ze (w := 0) Zez ZbJ ZdC (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zgz : List Zy := [(65535,5,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZhX : ∀ p ∈ Zgz, Za true Zcu ZbB p := by
  intro p hp
  simp only [Zgz, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zjn
set_option maxRecDepth 16384 in
def ZnP : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZeA : ZB := (ZnP.map (ZL true Zgz),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZmA : ZC true Zcu ZbB ZeA := Zz (Zt ZhX (by decide +kernel)) (by decide +kernel)
def ZmB : List Nat := [16,32,128,2048,32768]
def ZmC : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zjo := Zb ZeA.cuts
def Zjp := Zb (ZeA.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjq : ZE true Zcu ZbB ZiC ZeA 1 1 134217727 5 27 134217728 (ofL [18014398643699713,281474978807808]) (ofL [1152921504606846975,1152921504606846975,32767]) ZmB ZmC Zjo Zjp := Zw Zez ZmA (by decide +kernel)
set_option maxRecDepth 16384 in
def ZnQ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZdE : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjr : Zm true ZbB 5 ZdE := Zf (nl := 0) (nx := []) (Zg ZnQ 2 [2528]) Zjq (Zl true ZbB 4) rfl rfl (by decide +kernel)
def ZoM := Zb ZdE
set_option maxRecDepth 16384 in
lemma ZoN : 1 = ZdE.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZnR : ZR true Zcu ZbB 6 := Zr Zez Zjr (by decide +kernel)

def ZbC : Nat := 202102117111825102
def Zcv : List Nat := [0,1,2,3]
def ZiD : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZeB : Zs ZbC Zcv ZiD = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zjs : Za true Zcv ZbC (3855,3,[0,1,3],false) := Ze (w := 0) ZeB Zaf Zak (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZgA : List Zy := [(3855,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZhY : ∀ p ∈ ZgA, Za true Zcv ZbC p := by
  intro p hp
  simp only [ZgA, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zjs
set_option maxRecDepth 16384 in
def ZnS : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZeC : ZB := (ZnS.map (ZL true ZgA),[],[[]],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZmD : ZC true Zcv ZbC ZeC := Zz (Zt ZhY (by decide +kernel)) (by decide +kernel)
def ZmE : List Nat := [2,4,8,64,128,512]
def ZmF : List Nat := [1,16,32,256,1024,2048,4096,8192,16384,32768]
def Zjt := Zb ZeC.cuts
def Zju := Zb (ZeC.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjv : ZE true Zcv ZbC ZiD ZeC 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 ZmE ZmF Zjt Zju := Zw ZeB ZmD (by decide +kernel)
set_option maxRecDepth 16384 in
def ZnT : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZdF : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjw : Zm true ZbC 3 ZdF := Zf (nl := 0) (nx := []) (Zg ZnT 1 [0]) Zjv (Zl true ZbC 2) rfl rfl (by decide +kernel)
def ZoO := Zb ZdF
set_option maxRecDepth 16384 in
lemma ZoP : 1 = ZdF.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZnU : ZR true Zcv ZbC 4 := Zr ZeB Zjw (by decide +kernel)

def ZbD : Nat := 1080317444951510782
def Zcw : List Nat := [0,1,2,3]
def ZiE : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma Zdi : Zs ZbD Zcw ZiE = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zjx : Za true Zcw ZbD (13107,3,[0,2,3],false) := Ze (w := 0) Zdi Zaf Zak (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZgB : List Zy := [(13107,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZhZ : ∀ p ∈ ZgB, Za true Zcw ZbD p := by
  intro p hp
  simp only [ZgB, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zjx
set_option maxRecDepth 16384 in
def ZnV : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZeD : ZB := (ZnV.map (ZL true ZgB),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZmG : ZC true Zcw ZbD ZeD := Zz (Zt ZhZ (by decide +kernel)) (by decide +kernel)
def ZmH : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def ZmI : List Nat := [1,256,4096,8192,16384,32768]
def Zjy := Zb ZeD.cuts
def Zjz := Zb (ZeD.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjA : ZE true Zcw ZbD ZiE ZeD 1 1 63 10 6 64 18300341342965825 1152921504606846975 ZmH ZmI Zjy Zjz := Zw Zdi ZmG (by decide +kernel)
set_option maxRecDepth 16384 in
def ZnW : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZdG : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjB : Zm true ZbD 3 ZdG := Zf (nl := 0) (nx := []) (Zg ZnW 1 [0]) ZjA (Zl true ZbD 2) rfl rfl (by decide +kernel)
def ZoQ := Zb ZdG
set_option maxRecDepth 16384 in
lemma ZoR : 1 = ZdG.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZiF : ZR true Zcw ZbD 4 := Zr Zdi ZjB (by decide +kernel)

def ZbE : Nat := 646276407923050744
def Zcx : List Nat := [0,1,2,3]
def ZiG : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma ZeE : Zs ZbE Zcx ZiG = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZjC : Za true Zcx ZbE (52428,3,[0,2,3],false) := Ze (w := 2) ZeE Zaf Zak (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZgC : List Zy := [(52428,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zia : ∀ p ∈ ZgC, Za true Zcx ZbE p := by
  intro p hp
  simp only [ZgC, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZjC
set_option maxRecDepth 16384 in
def ZnX : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZeF : ZB := (ZnX.map (ZL true ZgC),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZmJ : ZC true Zcx ZbE ZeF := Zz (Zt Zia (by decide +kernel)) (by decide +kernel)
def ZmK : List Nat := [8,16,32,64,128,2048]
def ZmL : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def ZjD := Zb ZeF.cuts
def ZjE := Zb (ZeF.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjF : ZE true Zcx ZbE ZiG ZeF 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 ZmK ZmL ZjD ZjE := Zw ZeE ZmJ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZnY : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZdH : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjG : Zm true ZbE 3 ZdH := Zf (nl := 0) (nx := []) (Zg ZnY 1 [0]) ZjF (Zl true ZbE 2) rfl rfl (by decide +kernel)
def ZoS := Zb ZdH
set_option maxRecDepth 16384 in
lemma ZoT : 1 = ZdH.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZnZ : ZR true Zcx ZbE 4 := Zr ZeE ZjG (by decide +kernel)

def ZaC : Nat := 48694810205028268
def ZaZ : List Nat := [0,1,2,3,4]
def ZiH : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
lemma Zbn : Zs ZaC ZaZ ZiH = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZjH : Za true ZaZ ZaC (1431655765,4,[1,3,2,4],false) := Ze (w := 0) Zbn ZeB ZnU (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZjI : Za true ZaZ ZaC (2863311530,4,[1,2,3,4],false) := Ze (w := 1) Zbn Zdi ZiF (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZjJ : Za true ZaZ ZaC (3435973836,4,[4,3,2,0],true) := Ze (w := 2) Zbn Zfs ZlA (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZjK : Za true ZaZ ZaC (858993459,4,[0,2,3,4],false) := Ze (w := 0) Zbn ZeE ZnZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZjL : Za true ZaZ ZaC (255,3,[0,1,2],false) := Ze (w := 0) Zbn ZbX ZcN (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZgD : List Zy := [(1431655765,4,[1,3,2,4],false),(2863311530,4,[1,2,3,4],false),(3435973836,4,[4,3,2,0],true),(858993459,4,[0,2,3,4],false),(255,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zib : ∀ p ∈ ZgD, Za true ZaZ ZaC p := by
  intro p hp
  simp only [ZgD, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ZjH
  · exact ZjI
  · exact ZjJ
  · exact ZjK
  · exact ZjL
set_option maxRecDepth 16384 in
def Zoa : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
set_option maxRecDepth 16384 in
def ZeG : ZB := (Zoa.map (ZL true ZgD),[],[[]],[2,3,5,7,8,9,10,11,12,13,14,15,18,19,21,23],[0,1,4,6,16,17,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZmM : ZC true ZaZ ZaC ZeG := Zz (Zt Zib (by decide +kernel)) (by decide +kernel)
def ZmN : List Nat := [4,8,32,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,8388608]
def ZmO : List Nat := [1,2,16,64,65536,131072,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZjM := Zb ZeG.cuts
def ZjN := Zb (ZeG.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjO : ZE true ZaZ ZaC ZiH ZeG 5 5 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) ZmN ZmO ZjM ZjN := Zw Zbn ZmM (by decide +kernel)
set_option maxRecDepth 16384 in
def Zob : List (List Nat) := [[4,0,1,2,3]]
set_option maxRecDepth 16384 in
def ZdI : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjP : Zm true ZaC 5 ZdI := Zf (nl := 0) (nx := []) (Zg Zob 8 [0x3e0431221]) ZjO (Zl true ZaC 4) rfl rfl (by decide +kernel)
def ZoU := Zb ZdI
set_option maxRecDepth 16384 in
lemma ZoV : 1 = ZdI.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZiI : ZR true ZaZ ZaC 6 := Zr Zbn ZjP (by decide +kernel)

def ZbY : Nat := 12154274953883855020
def Zdj : List Nat := [0,1,2,3]
def ZiJ : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZgE : Zs ZbY Zdj ZiJ = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZiK : List Zy := []
lemma Zic : ∀ p ∈ ZiK, Za true Zdj ZbY p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zoc : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZeH : ZB := (Zoc.map (ZL true ZiK),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZmP : ZC true Zdj ZbY ZeH := Zz (Zt Zic (by decide +kernel)) (by decide +kernel)
def ZmQ : List Nat := [4,8,32,128,2048,8192,32768]
def ZmR : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def ZjQ := Zb ZeH.cuts
def ZjR := Zb (ZeH.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjS : ZE true Zdj ZbY ZiJ ZeH 0 0 511 7 9 512 18049651735527937 9223372036854775807 ZmQ ZmR ZjQ ZjR := Zw ZgE ZmP (by decide +kernel)
set_option maxRecDepth 16384 in
def Zod : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZdJ : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjT : Zm true ZbY 3 ZdJ := Zf (nl := 0) (nx := []) (Zg Zod 0 []) ZjS (Zl true ZbY 2) rfl rfl (by decide +kernel)
def ZoW := Zb ZdJ
set_option maxRecDepth 16384 in
lemma ZoX : 1 = ZdJ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zoe : ZR true Zdj ZbY 4 := Zr ZgE ZjT (by decide +kernel)

def ZbZ : Nat := 17220338886723170042
def Zdk : List Nat := [0,1,2,3]
def ZiL : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZgF : Zs ZbZ Zdk ZiL = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZiM : List Zy := []
lemma Zid : ∀ p ∈ ZiM, Za true Zdk ZbZ p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zof : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZeI : ZB := (Zof.map (ZL true ZiM),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZmS : ZC true Zdk ZbZ ZeI := Zz (Zt Zid (by decide +kernel)) (by decide +kernel)
def ZmT : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def ZmU : List Nat := [1,4,256,4096]
def ZjU := Zb ZeI.cuts
def ZjV := Zb (ZeI.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjW : ZE true Zdk ZbZ ZiL ZeI 0 0 15 12 4 16 18764998447377 281474976710655 ZmT ZmU ZjU ZjV := Zw ZgF ZmS (by decide +kernel)
set_option maxRecDepth 16384 in
def Zog : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZdK : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjX : Zm true ZbZ 3 ZdK := Zf (nl := 0) (nx := []) (Zg Zog 0 []) ZjW (Zl true ZbZ 2) rfl rfl (by decide +kernel)
def ZoY := Zb ZdK
set_option maxRecDepth 16384 in
lemma ZoZ : 1 = ZdK.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zoh : ZR true Zdk ZbZ 4 := Zr ZgF ZjX (by decide +kernel)

def Zac : Nat := 12153152197892811656
def ZaD : List Nat := [0,1,2,3,4]
def ZiN : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
lemma ZaP : Zs Zac ZaD ZiN = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZjY : Za true ZaD Zac (855651072,3,[4,2,0],true) := Ze (w := 8) ZaP Zaf Zak (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZjZ : Za true ZaD Zac (251662080,3,[4,1,0],true) := Ze (w := 8) ZaP Zaf Zak (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zka : Za true ZaD Zac (65535,4,[0,3,1,2],false) := Ze (w := 0) ZaP ZgE Zoe (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zkb : Za true ZaD Zac (2863311530,4,[1,2,3,4],false) := Ze (w := 1) ZaP ZgF Zoh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zkc : Za true ZaD Zac (572662306,3,[2,3,4],false) := Ze (w := 1) ZaP ZbX ZcN (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zkd : Za true ZaD Zac (858993459,5,[0,2,3,4],false) := Ze (w := 0) ZaP ZbJ ZdC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zke : Za true ZaD Zac (3855,3,[0,3,1],false) := Ze (w := 0) ZaP ZbX ZcN (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZgG : List Zy := [(855651072,3,[4,2,0],true),(251662080,3,[4,1,0],true),(65535,4,[0,3,1,2],false),(2863311530,4,[1,2,3,4],false),(572662306,3,[2,3,4],false),(858993459,5,[0,2,3,4],false),(3855,3,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zie : ∀ p ∈ ZgG, Za true ZaD Zac p := by
  intro p hp
  simp only [ZgG, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZjY
  · exact ZjZ
  · exact Zka
  · exact Zkb
  · exact Zkc
  · exact Zkd
  · exact Zke
set_option maxRecDepth 16384 in
def Zoi : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(5,[(2,2,3)])]
set_option maxRecDepth 16384 in
def ZeJ : ZB := (Zoi.map (ZL true ZgG),[],[[]],[3,7,8,9,11,13,15,19,21,23,27,29,31],[0,1,2,4,5,6,10,12,14,16,17,18,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZmV : ZC true ZaD Zac ZeJ := Zz (Zt Zie (by decide +kernel)) (by decide +kernel)
def ZmW : List Nat := [8,128,256,512,2048,8192,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def ZmX : List Nat := [1,2,4,16,32,64,1024,4096,16384,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def Zkf := Zb ZeJ.cuts
def Zkg := Zb (ZeJ.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZdL : ZE true ZaD Zac ZiN ZeJ 8 8 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) ZmW ZmX Zkf Zkg := Zw ZaP ZmV (by decide +kernel)
set_option maxRecDepth 16384 in
def ZgH : List (List Nat) := [[5,1,0,7,4,6,8,2,3,9,11,12,13,10]]
set_option maxRecDepth 16384 in
def ZdM : List (List Nat) := [[w47,w30,w0,w2,w3],[w0,w2,0xf0f0fafaf0f0fafa,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkh : Zm true Zac 4 ZdM := Zf (nl := 0) (nx := []) (Zg ZgH 1 [1]) ZdL (Zl true Zac 3) rfl rfl (by decide +kernel)
def Zki := Zb ZdM
set_option maxRecDepth 16384 in
lemma Zkj : 2 = ZdM.length := rfl
set_option maxRecDepth 16384 in
def ZdN : List (List Nat) := [[w47,w0,w2,w3,w4,w5],[w30,w0,w2,w3,w4,w5],[w30,w0,w2,w3,w5],[w43,w0,w2,w3,w4,w5],[w12,w0,w2,w3,w4,w5],[w0,w2,w3,w5,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkk : Zm true Zac 5 ZdN := Zf (nl := 2) (nx := Zki) (Zg ZgH 20 [0x2111e36722332619,0x271e13e]) ZdL Zkh Zkj rfl (by decide +kernel)
def Zkl := Zb ZdN
set_option maxRecDepth 16384 in
lemma Zkm : 6 = ZdN.length := rfl
set_option maxRecDepth 16384 in
def ZdO : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkn : Zm true Zac 6 ZdO := Zf (nl := 6) (nx := Zkl) (Zg ZgH 26 [0x46878220b1a811e4,0x2b91b21e52e1ee04,2]) ZdL Zkk Zkm rfl (by decide +kernel)
def Zpa := Zb ZdO
set_option maxRecDepth 16384 in
lemma Zpb : 1 = ZdO.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZiO : ZR true ZaD Zac 7 := Zr ZaP Zkn (by decide +kernel)

def stop_T : Nat := 5787200584213917188
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,1,9),(4,2,18),(5,6,38)]
set_option maxHeartbeats 0 in
lemma stop_B : Zs stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma stop_s_0 : Za true stop_R stop_T (3689348814741910323,6,[2,4,3,0,5],false) := Ze (w := 0) stop_B Zfo Zln (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_1 : Za true stop_R stop_T (14757170082422194176,5,[2,3,0,5],false) := Ze (w := 18) stop_B ZaG Zbt (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_2 : Za true stop_R stop_T (14757395258967641292,7,[5,0,4,2,3],true) := Ze (w := 2) stop_B ZaV Zmm (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_3 : Za true stop_R stop_T (3472328296227680304,5,[3,4,5,0],false) := Ze (w := 4) stop_B ZaG Zbt (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_4 : Za true stop_R stop_T (264913582878960,5,[1,3,0,5],false) := Ze (w := 4) stop_B ZaG Zbt (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_5 : Za true stop_R stop_T (6148914691236517205,6,[2,3,5,1,4],false) := Ze (w := 0) stop_B Zdh ZiB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_6 : Za true stop_R stop_T (3689292520605548544,5,[2,3,0,5],false) := Ze (w := 16) stop_B ZaG Zbt (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_7 : Za true stop_R stop_T (71777214294589695,6,[5,2,1,4,0],false) := Ze (w := 0) stop_B Zez ZnR (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_8 : Za true stop_R stop_T (18374966859414961920,6,[2,1,4,0,5],false) := Ze (w := 8) stop_B Zbn ZiI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_9 : Za true stop_R stop_T (1431655765,5,[3,2,1,4],false) := Ze (w := 0) stop_B ZbJ ZdC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_10 : Za true stop_R stop_T (4294967295,7,[3,0,2,1,4],false) := Ze (w := 0) stop_B ZaP ZiO (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List Zy := [(3689348814741910323,6,[2,4,3,0,5],false),(14757170082422194176,5,[2,3,0,5],false),(14757395258967641292,7,[5,0,4,2,3],true),(3472328296227680304,5,[3,4,5,0],false),(264913582878960,5,[1,3,0,5],false),(6148914691236517205,6,[2,3,5,1,4],false),(3689292520605548544,5,[2,3,0,5],false),(71777214294589695,6,[5,2,1,4,0],false),(18374966859414961920,6,[2,1,4,0,5],false),(1431655765,5,[3,2,1,4],false),(4294967295,7,[3,0,2,1,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_Z_ok : ∀ p ∈ stop_Z, Za true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(5,[]),(6,[]),(7,[(2,2,4)]),(8,[(2,1,3)]),(9,[]),(4,[]),(7,[(2,1,4)]),(8,[(2,0,3)]),(1,[(2,0,2)]),(2,[(3,1,3)]),(5,[(2,3,4)]),(9,[(2,2,3)]),(7,[]),(8,[]),(7,[(1,3,4)]),(8,[(1,2,3)]),(8,[(2,1,2)]),(7,[(2,2,3)]),(10,[(2,3,4)]),(10,[])]
set_option maxRecDepth 16384 in
def stop_t : ZB := (stop_C.map (ZL true stop_Z),[],[[]],[2,9,10,11,13,14,15,25,27,28,29,30,31,34,38,42,46,52,54,60,62],[0,1,3,4,5,6,7,8,12,16,17,18,19,20,21,22,23,24,26,32,33,35,36,37,39,40,41,43,44,45,47,48,49,50,51,53,55,56,57,58,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_tp : ZC true stop_R stop_T stop_t := Zz (Zt stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,512,1024,2048,8192,16384,32768,33554432,134217728,268435456,536870912,1073741824,2147483648,17179869184,274877906944,4398046511104,70368744177664,4503599627370496,18014398509481984,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,2,8,16,32,64,128,256,4096,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,67108864,4294967296,8589934592,34359738368,68719476736,137438953472,549755813888,1099511627776,2199023255552,8796093022208,17592186044416,35184372088832,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,9007199254740992,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := Zb stop_t.cuts
def stop_K16 := Zb (stop_t.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_cfg : ZE true stop_R stop_T stop_E stop_t 24 24 8796093022207 21 43 8796093022208 (ofL [8796093022209,67108864,4503599627371008,34359738368,262144,17592186044418,134217728,9007199254742016,68719476736,524288,35184372088836,268435456,18014398509484032,137438953472,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := Zw stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[8,9,4,3,1,5,2,13,23,15,22,12,17,11,16,14],[24,10,0,25,20,6,7,19,21,18,30,26,27,29,28]]
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := [[w48,w31,w0,w4,w5,w1],[w0,0xaaaaeeeeaaaaeeee,w3,w4,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_6 : Zm true stop_T 6 stop_d_6 := Zf (nl := 0) (nx := []) (Zg stop_P 24 [0x90b0b0e10b0b4b4b,0x390e490e4990e30e,2451]) stop_cfg (Zl true stop_T 5) rfl rfl (by decide +kernel)
def stop_x_6 := Zb stop_d_6
set_option maxRecDepth 16384 in
lemma stop_n_6 : 2 = stop_d_6.length := rfl
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := [[w48,w0,w3,w4,w5,w1],[0x4444444444444444,w0,w3,w4,w5,w1],[w31,w0,w2,w3,w4,w5,w1],[w31,w0,w2,w4,w5,w1],[w45,w0,w2,w3,w4,w1],[w0,w2,w3,w4,w7,w1],[w0,w2,w9,w4,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_7 : Zm true stop_T 7 stop_d_7 := Zf (nl := 2) (nx := stop_x_6) (Zg stop_P 137 [0x5b2e300fe48b7b7b,0x11e912e4db9b9b4b,0x200fe50e47ea00fe,0x3e37e01e59e302fe,0x5e01e1abbbbbab22,0x2b2b6b111e3221e3,0x2b6b0e71e33e02e1,0x706fe010b0b16b2b,0x7e010b0b12e75b5e,0x451e102fe0ee11e5,0xfe23e05e11e045,0x1cbcbeb00fe41e21,0x35e27e01e41e01e4,0xe102fe31e17e3be2,32257]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := Zb stop_d_7
set_option maxRecDepth 16384 in
lemma stop_n_7 : 7 = stop_d_7.length := rfl
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := [[w0,w2,w3,w4,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_8 : Zm true stop_T 8 stop_d_8 := Zf (nl := 7) (nx := stop_x_7) (Zg stop_P 39 [0x3b1c0c2fb128b2e6,0xe03c122c523b1b1b,0x11b1b3b2e65b9e61,0x7e81b443b1e82e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := Zb stop_d_8
set_option maxRecDepth 16384 in
lemma stop_n_8 : 1 = stop_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_L : ZR true stop_R stop_T 9 := Zr stop_B stop_l_8 (by decide +kernel)

def ZbF : Nat := 48128544536722600
def Zcy : List Nat := [0,1,2,3,4]
def ZiP : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
lemma ZeK : Zs ZbF Zcy ZiP = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zko : Za true Zcy ZbF (252645135,5,[0,1,3,4],false) := Ze (w := 0) ZeK ZaG Zbt (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZgI : List Zy := [(252645135,5,[0,1,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zif : ∀ p ∈ ZgI, Za true Zcy ZbF p := by
  intro p hp
  simp only [ZgI, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zko
set_option maxRecDepth 16384 in
def Zoj : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZeL : ZB := (Zoj.map (ZL true ZgI),[],[[]],[3,5,7,10,11,12,13,14,15,17,19,21,23],[0,1,2,4,6,8,9,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZmY : ZC true Zcy ZbF ZeL := Zz (Zt Zif (by decide +kernel)) (by decide +kernel)
def ZmZ : List Nat := [8,32,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608]
def Zna : List Nat := [1,2,4,16,64,256,512,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zkp := Zb ZeL.cuts
def Zkq := Zb (ZeL.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkr : ZE true Zcy ZbF ZiP ZeL 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) ZmZ Zna Zkp Zkq := Zw ZeK ZmY (by decide +kernel)
set_option maxRecDepth 16384 in
def Zok : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZdP : List (List Nat) := [[w0,w2,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zks : Zm true ZbF 5 ZdP := Zf (nl := 0) (nx := []) (Zg Zok 2 [2272]) Zkr (Zl true ZbF 4) rfl rfl (by decide +kernel)
def Zpc := Zb ZdP
set_option maxRecDepth 16384 in
lemma Zpd : 1 = ZdP.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zol : ZR true Zcy ZbF 6 := Zr ZeK Zks (by decide +kernel)

def Zca : Nat := 48414434739880108
def Zdl : List Nat := [0,1,2,3]
def ZiQ : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZgJ : Zs Zca Zdl ZiQ = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZiR : List Zy := []
lemma Zig : ∀ p ∈ ZiR, Za true Zdl Zca p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zom : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZeM : ZB := (Zom.map (ZL true ZiR),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Znb : ZC true Zdl Zca ZeM := Zz (Zt Zig (by decide +kernel)) (by decide +kernel)
def Znc : List Nat := [4,8,32,128]
def Znd : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def Zkt := Zb ZeM.cuts
def Zku := Zb (ZeM.kws.map Zp)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkv : ZE true Zdl Zca ZiQ ZeM 0 0 4095 4 12 4096 68736258049 281474976710655 Znc Znd Zkt Zku := Zw ZgJ Znb (by decide +kernel)
set_option maxRecDepth 16384 in
def Zon : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZdQ : List (List Nat) := [[w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkw : Zm true Zca 3 ZdQ := Zf (nl := 0) (nx := []) (Zg Zon 0 []) Zkv (Zl true Zca 2) rfl rfl (by decide +kernel)
def Zpe := Zb ZdQ
set_option maxRecDepth 16384 in
lemma Zpf : 1 = ZdQ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zoo : ZR true Zdl Zca 4 := Zr ZgJ Zkw (by decide +kernel)

def ZF : Nat := 12659543489495634427
set_option maxHeartbeats 0 in
lemma Zkx : ZF < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zky : ZaN ZF stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zkz : Za true stop_R stop_T (3689348814741910323,6,[2,4,3,0,5],false) := Ze (w := 0) stop_B Zfo Zln (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZkA : Za true stop_R stop_T (17361641481138401520,6,[3,1,4,5,0],false) := Ze (w := 4) stop_B ZeK Zol (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZkB : Za true stop_R stop_T (14757395258967641292,7,[5,0,4,2,3],true) := Ze (w := 2) stop_B ZaV Zmm (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZkC : Za true stop_R stop_T (6148914691236517205,6,[2,3,5,1,4],false) := Ze (w := 0) stop_B Zdh ZiB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZkD : Za true stop_R stop_T (3689292520605548544,5,[2,3,0,5],false) := Ze (w := 16) stop_B ZaG Zbt (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZkE : Za true stop_R stop_T (4294967295,7,[3,0,2,1,4],false) := Ze (w := 0) stop_B ZaP ZiO (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZkF : Za true stop_R stop_T (1431655765,5,[3,2,1,4],false) := Ze (w := 0) stop_B ZbJ ZdC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZkG : Za true stop_R stop_T (18374966859414961920,6,[2,1,4,0,5],false) := Ze (w := 8) stop_B Zbn ZiI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZkH : Za true stop_R stop_T (3472328296227680304,5,[3,4,5,0],false) := Ze (w := 4) stop_B ZaG Zbt (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZkI : Za true stop_R stop_T (23925738098196565,5,[5,2,1,4],false) := Ze (w := 0) stop_B ZbJ ZdC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zih : Za true stop_R stop_T (264913582878960,5,[1,3,0,5],false) := Ze (w := 4) stop_B ZaG Zbt (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zii : Za true stop_R stop_T (23925738092625920,3,[2,1,4],false) := Ze (w := 32) stop_B ZbX ZcN (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zij : Za true stop_R stop_T (14757170082422194176,5,[2,3,0,5],false) := Ze (w := 18) stop_B ZaG Zbt (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zik : Za true stop_R stop_T (13889101254044418048,3,[3,5,0],false) := Ze (w := 22) stop_B Zaf Zak (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zil : Za true stop_R stop_T (202116108,3,[4,0,3],true) := Ze (w := 2) stop_B Zaf Zak (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zim : Za true stop_R stop_T (14699749187159851008,3,[2,0,5],false) := Ze (w := 26) stop_B Zaf Zak (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zin : Za true stop_R stop_T (17294086455919964160,4,[1,4,0,5],false) := Ze (w := 12) stop_B Zdi ZiF (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zio : Za true stop_R stop_T (263882790727680,3,[1,0,5],false) := Ze (w := 12) stop_B Zaf Zak (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zip : Za true stop_R stop_T (3458817291183992832,3,[4,0,5],false) := Ze (w := 12) stop_B Zaf Zak (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ziq : Za true stop_R stop_T (18374966855136706560,4,[2,1,4,0],false) := Ze (w := 40) stop_B ZgJ Zoo (by decide +kernel)
set_option maxRecDepth 16384 in
def ZgK : List Zy := [(3689348814741910323,6,[2,4,3,0,5],false),(17361641481138401520,6,[3,1,4,5,0],false),(14757395258967641292,7,[5,0,4,2,3],true),(6148914691236517205,6,[2,3,5,1,4],false),(3689292520605548544,5,[2,3,0,5],false),(4294967295,7,[3,0,2,1,4],false),(1431655765,5,[3,2,1,4],false),(18374966859414961920,6,[2,1,4,0,5],false),(3472328296227680304,5,[3,4,5,0],false),(23925738098196565,5,[5,2,1,4],false),(264913582878960,5,[1,3,0,5],false),(23925738092625920,3,[2,1,4],false),(14757170082422194176,5,[2,3,0,5],false),(13889101254044418048,3,[3,5,0],false),(202116108,3,[4,0,3],true),(14699749187159851008,3,[2,0,5],false),(17294086455919964160,4,[1,4,0,5],false),(263882790727680,3,[1,0,5],false),(3458817291183992832,3,[4,0,5],false),(18374966855136706560,4,[2,1,4,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zir : ∀ p ∈ ZgK, Za true stop_R stop_T p := by
  intro p hp
  simp only [ZgK, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zkz
  · exact ZkA
  · exact ZkB
  · exact ZkC
  · exact ZkD
  · exact ZkE
  · exact ZkF
  · exact ZkG
  · exact ZkH
  · exact ZkI
  · exact Zih
  · exact Zii
  · exact Zij
  · exact Zik
  · exact Zil
  · exact Zim
  · exact Zin
  · exact Zio
  · exact Zip
  · exact Ziq
set_option maxRecDepth 16384 in
def Zop : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,1,3)]),(3,[]),(4,[]),(5,[(0,1,3),(1,2,5)]),(6,[]),(7,[]),(8,[]),(2,[]),(9,[]),(10,[(1,0,2)]),(6,[(3,0,1)]),(11,[]),(12,[]),(2,[(1,3,4)]),(7,[(1,1,3)]),(13,[]),(14,[]),(2,[(1,0,4)]),(12,[(1,1,3)]),(15,[]),(3,[(1,3,4)]),(10,[]),(10,[(1,1,3)]),(8,[(1,0,2)]),(5,[]),(16,[]),(6,[(0,0,1)]),(6,[(1,2,3)]),(9,[(1,2,3)]),(17,[]),(2,[(1,1,3),(1,0,4)]),(18,[]),(2,[(0,1,4)]),(4,[(1,1,3)]),(2,[(1,0,1)]),(19,[]),(5,[(0,3,4)]),(5,[(1,3,4)]),(5,[(1,2,4)]),(5,[(1,0,4)]),(5,[(0,0,3)]),(5,[(0,0,4)]),(5,[(2,3,4)])]
set_option maxRecDepth 16384 in
def ZfE : List ZU := Zop.map (ZL true ZgK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZfK : ∀ x ∈ ZfE, ZbT true stop_R stop_T x := Zt Zir (by decide +kernel)
set_option maxRecDepth 16384 in
def Zne : List Nat := [1308,4063,1154,522,4094,3124,386,2876,203,2633,2342,194,422,3444,3774,781,3754,398,1561,2,73,1564,1332,1503,14366880,2900096,15913862,9990272,11182657,7189128,13785478,3462022,15901249,3965830,9062788,3967366]
set_option maxRecDepth 16384 in
def Znf : List Nat := [14229632,8937600,2654785,6653700,7151744,2695296,6623809,3029380,6722113,8986752,7405696,12235459,7090304,2363520,3420288,6566016,13656192,2371712,7185027,3428928,7185030,7185286,16491398,7185042,6623808,15893056,4094342]
set_option maxRecDepth 16384 in
def Zaa : List (List Nat) := [[6,4,1,3,10,0,8,17,2,18,7,13,21,24,20,11],[23,19,14,29,25,27,1048705,9,22,5,28,1048706,26,1048707,1048702,33],[30,1785,2463,12,1048710,1048703,1048722,31,1048709,1048711,1048691,36,889,1048696,1048701,1048698],[1048708,34,1048699,864,35,1048693,1048712,436,1220,1048681,309,1048717,903,2493,842,1048726],[2189,32,2228,2381,333,16,1048671,1048704,2424,1048713,1048700,1048694,2602,1048716,1048688,1204],[1048714,1048684,365,1048660,39,2411,1048767,1048772,37,4166,42,1746,44,1048697,2641,1048692],[1133,38,2870,40,1048654,2257,1048665,1048679,933,1048667,2402,4143,4144,1048695,1048720,1048718],[2218,270,397,2319,1048719,294,2150,1048690,1048715,1048725,4221,4223,1048733,884,1048680,1048678],[2271,1048739,2709,3000,3780,525,1048760,1048687,2385,1048673,2513,15,1780,1048647,1048765,914],[339,1682,1048642,919,466,1250,1048683,1815,1234,1048779,1048771,1048727,1048745,1048734,841,4142],[4167,4168,1120,4169,4170,1165,4164,1144,4171,4172,4173,1254,2474,4174,4175,1048723],[4176,4177,4178,4179,4180,4181,269,326,4222,4224,4225,4226,4227,4228,4229,628],[3681,1545,308,1048744,1048749,43,1652,1048689,4206,1048730,1048758,1293,1048751,1048750,2529,1048741],[1048664,1048754,203,1048728,1048740,395,2219,1048686,1048748,338,1163,1048672,1048685,1048757,1048668,1048630],[1048649,1048731,1048724,1048732,1048677,1048670,41,363,1048763,1048650,1048721,555,1048648,2258,1048764,3810],[1323,1048662,1048658,1048778,1048639,1048634,1048682]]
lemma capStep {D D' : List ZD} (hD : Zq ZF D) (hs : List Nat) (h : ZcQ ZF ZfE D Znf Zne D' hs = true) : Zq ZF D' := Zfj Zkx Zky ZfK hD D' hs h
set_option maxRecDepth 16384 in
def ZV : List (List Nat) := [[w0,w1,w5,w2,w3,w4,w6,w7,w8,w9,w10,w11,w13,w12,w14,w19],[w18,w15,w17,w16,w28,w29,w27,w23,w25,w26,w24,w22,w21,w40,w41,w42],[w39,w20,w37,w38,w32,w33,w34,w35,w36,w56,w57,w55,w54,w52,w51,w53],[w49,w50,0x50f050f050f050f,0x3333333333ff33ff,0xf0f0f000f0f0f000,0xf0f0f0f0f0f00000,0xffffffffc0c0c0c0,0xffffffffcc00cc00,0xfffffffff000f000,0xfffffffff0f00000,0xffffffffff000000,0xffff8888ffff8888,0xffffa0a0ffffa0a0,0xffffaa00ffffaa00,0xffff0000ff000000,0xf8f8f8f8f8f8f8f8],[0xfaf0faf0faf0faf0,0xfafaf0f0fafaf0f0,w46]]
def ZkJ : List ZD := Zas ZV 128 6 [0x404060855]
set_option maxHeartbeats 0 in
lemma ZfW : Zq ZF ZkJ := capStep (Zdg ZF) (Zae 45 0 0 (Zg Zaa 5 (unW 0x36f0b707 1))) (by decide +kernel)
def Zea : List ZD := Zas ZV 128 7 [0xe084050279,0x42030a0279,0x40cf840225,0x20203040225,0x420b040225,0x40081840225,0x54081840225,0xe401840225,0x54401840225,0x200c30d0225,0x40cb0d0225,0x4304060225,0x45c4060225,0xe086030225,0x4203042a25]
set_option maxHeartbeats 0 in
lemma Zho : Zq ZF Zea := capStep ZfW (Zae 45 1 0 (Zg Zaa 118 (unW 0x707c0f0771e8b1e2b78b7db774b0e768bdb0e76778cf2f4b446630f0b4b006600b30f0b2b0b8c0b0b2b0b0b430f2b1e00b46f2b00b0b2b1e8c0b2b2b1e48c0b8cf2f7440e730f0b70077c0f0742b2bfbfbabfb2b8c2b2b8b74b7db2e73b3b1b8b8b2e3b 13))) (by decide +kernel)
def Zeb : List ZD := Zas ZV 128 7 [0x40c28402ad,0x40c50402ad,0x7040c28402b1,0x222182811c2d,0x7040c298022d,0xf0444305022d,0xe08885022d,0x200c3042a05]
set_option maxHeartbeats 0 in
lemma Zhp : Zq ZF Zeb := capStep ZfW (Zae 45 1 0 (Zg Zaa 43 (unW 0x30f0b5b04b13fc0f7000e93b9b3b99b3b99b16513f03f0e2b9b0efbab0bab03f2b2b9bfbfb2bfbab0b 6))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZkK : List ZD := (Zea ++ Zeb)
set_option maxRecDepth 16384 in
lemma ZbN : Zq ZF ZkK := (Zx Zho Zhp)
def Zec : List ZD := Zas ZV 128 8 [0x4203050279,0x206182150225,0x210182840225,0x7040c2840225,0x40d0840225,0x6196840225,0x210185040225,0x7040c5040225,0x206583040225,0x2100c3040225,0x2440c3040225,0x10040c3040225,0x7040c3040225,0x23040c3040225,0x200c3040225]
set_option maxHeartbeats 0 in
lemma Zhq : Zq ZF Zec := capStep ZbN (Zae 45 23 0 (Zg Zaa 279 (unW 0xb8d4bdc0b0b74b665b1e60b04d700b0fc605e233f207ff6fe6f0b40d0f86703000b20b70b4b50f0d6fab486ccab403032e00b20bab40b8d8d4b0b0ac0b0b4f0f00b086605b031e0c6fb6f0e200b08daba6f96f86f867434477272e01e48786e0f0e70e37721e70b07d0f4bd0fab4745b80e64430e42276f66f20b3dab2b1e01e2b9b1e01e2b2e0771e40e7332e74b2e05b1e69e06e2e1f20b4b23f1e4665b1e65e4667e20bab001e2b9b3e02b2b02b0e077440e71e37731705b0074b4486e1f2d73340f02256f11ac1b8b1178b0e175c8bdb1bdbbb7dbae1 28))) (by decide +kernel)
def Zed : List ZD := Zas ZV 128 8 [0x4203040225,0x40cb040225,0xe081840225,0x2061828d0225,0x2061850d0225,0x40c30d0225,0x4301860225,0x40c30402cd,0x2061828402b1,0x1030c149011c2d,0x7820618292022d,0x7040c292022d,0x7040c2ae022d,0x70420284022d,0x21018504022d]
set_option maxHeartbeats 0 in
lemma Zhr : Zq ZF Zed := capStep ZbN (Zae 45 23 0 (Zg Zaa 234 (unW 0x4773377301b3b9d1e03b9d03b9f1f1b9b1b91b9b9b0e90c3b999d9bac9b0e99b0cbb11f12755d127f5e1f111f887852e044005b1e67e39e28874b0ccc8b8874b8bdb0e80c74b5cdb5b5b60e84b665b5b65b2e0444e85e3ac004b63d468832e064b64460e83353f53f66860e064b640e83317f8366350b2b000b9b00ec60f2b9e0ac0b2bbb002b2b9b2b074b0cab8c7d0f4b665b1e68c44d74ab43c666e22e04400e0f77445e3ac007701f447743f3 22))) (by decide +kernel)
def Zee : List ZD := Zas ZV 128 8 [0x7040c504022d,0x20618298022d,0x444305022d,0x7040c28402d1,0x1030c642840239,0x11a06182840239,0x22218284023a,0x22630305023a,0x7040c2845e05,0x7040c2980806,0x704202940806,0x704202a40806,0x2101829b0806,0x7042029b0806,0x7820618c850805]
set_option maxHeartbeats 0 in
lemma Zhs : Zq ZF Zee := capStep ZbN (Zae 45 23 0 (Zg Zaa 104 (unW 0x73ffb73f002f3b02f3b3cbbeb3b0c7f099b6b9b03b2b1e06b9063f1163d63f167b6d51681528b7fa7fa97f87f77ff1f1b9b67f957fa11bb1b911660e1660c90e11bac0e6ae547f1e1889111f11f837f4e59b09b60f9b1e09b2b0 12))) (by decide +kernel)
def Zef : List ZD := Zas ZV 128 8 [0x7040cc850805,0x7040d8050806,0x40cf850806,0x782340c3050805,0xf04443050806,0x704681850805,0x40081850806,0xe088850806,0x40c51f0806,0x400818a0806,0xf044c6060a06,0xe086080a06,0xe08b880a06,0xe0898c0a06,0x4304061406]
set_option maxHeartbeats 0 in
lemma Zht : Zq ZF Zef := capStep ZbN (Zae 45 23 0 (Zg Zaa 118 (unW 0x7d3f7768b7767db772e93b92b7d3e3b1b8b8b3e3b1b8b3b3b8ba3f2c2b9b0e2b1e4c3f2b7dab9b0b2b2b42b2b9bfbfbabfbbb0e9b3f0e93b9b99b2b1e483f1b8d3b91b6b6b99b12f3b3b9b6bdcb3fa3f8d0d93fab9b42b0b0e2b9bfbfb2bfbeb002f09983f3b999b2e99d2b2b9 14))) (by decide +kernel)
def Zeg : List ZD := Zas ZV 128 8 [0x45c4061406,0xe086031406]
set_option maxHeartbeats 0 in
lemma Zhu : Zq ZF Zeg := capStep ZbN (Zae 45 23 0 (Zg Zaa 19 (unW 0x60f21f0e2b60f2b1e8bad721f778b0e74b7db 3))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZkL : List ZD := ((Zec ++ Zed) ++ (Zee ++ (Zef ++ Zeg)))
set_option maxRecDepth 16384 in
lemma ZaW : Zq ZF ZkL := (Zx (Zx Zhq Zhr) (Zx Zhs (Zx Zht Zhu)))
def Zeh : List ZD := Zas ZV 128 9 [0x206182840225,0x206185040225,0x40c3040225,0x1030c142014a2d,0x1030c142011c2d,0x1030c14201622d,0x20618292022d,0x1030c14e04022d,0x1030c14a04022d,0x1030c98284022d,0x1034e18284022d,0x7820618284022d,0x3820618284022d,0x21018284022d,0x7040c284022d]
set_option maxHeartbeats 0 in
lemma Zhv : Zq ZF Zeh := capStep ZaW (Zae 45 62 0 (Zg Zaa 471 (unW 0xa1b3b0a9903b9abb6b906b96b93c9a001c03c3b061f9b06b90a990dc6b9ec9951f6b011ac1b0117011747e103435d737b139e1311b70f038fa1b29a985a56ba6b4ca341ba04c6b581ba9ab4c10a0020850ded28f0e0585dbc0a014a241b854c4f3f441b58ab47c1b41f18f08f1b07c2417c84851143447c17c5158119f7f6ce7f204f70a42e187b8516737b60e121515819ddcd04fd7f901496854464346256586114d4c911262112655ec12e5bb90e14c22f626ec00fe50110e303a3623388351135358046dad3f3f3303113362338835bbe3f353580960e3031133a388356235358f0f0dc0c0ad4809c8686039cad3439c832c7d25b2bdec2824d700cab07422bb01e25b0e23c422805b8686226203fc734333f83ae270bbab0742200e25b0e242805b868622620331f73432232bc838e2522 39))) (by decide +kernel)
def Zei : List ZD := Zas ZV 128 9 [0x20618504022d,0x2180c3050296,0x1030c14212023a,0x1030c1421d023a,0x1030c14a04023a,0x1130618284023a,0x2180c305023a,0x206182845e05,0x78206182842406,0x7040c2842406,0x7040c2846406,0x78206182843a06,0x7040c2843a06,0x7040c2845c06,0x206182980806]
set_option maxHeartbeats 0 in
lemma Zhw : Zq ZF Zei := capStep ZaW (Zae 45 62 0 (Zg Zaa 273 (unW 0x2d72d521f10beb1e1a4228850f871f8588559132f32f86854d6bec1b78faa0b6b6b0beb3b1b1b9f1f1b9b6b1b06b1b10f952f6b9a1b0beb3b962f3b2b6b3b010f52f0b590f6b86b0beb3b41b3e4044f0e950f971f99a90beb00f3b0e99d9b943f034f50f71f0b5d3f90f11bb4c01160116655100fe50311343663cb5cb556d8b5c6dc0f5c0edbfd1bdbdb8b988dbdb11db4b5b6db946c00ffd23127b6c6dfd12737b52f68ffd58f1687b542f71f9cfd32f128750e9680f948fdb24f6db9988991194b1b970bb4c074260262664e82680314f73432e861e8228688 28))) (by decide +kernel)
def Zej : List ZD := Zas ZV 128 9 [0x7040c29c0806,0x78206182940806,0x210182940806,0x7040c2940806,0x206182a40806,0x210182a40806,0x206182b50806,0x2061829b0806,0x7040c29b0806,0x206182b60806,0x20618c850805,0x40d0850806,0x206198050806,0x210185050806,0x7040c5050806]
set_option maxHeartbeats 0 in
lemma Zhx : Zq ZF Zej := capStep ZaW (Zae 45 62 0 (Zg Zaa 340 (unW 0x81f2b9ba98fab2b00eb03b2b0bab000e2b99b2b9b0e024f0e081f772e0171e400774477b177354f0e377d0beb3372a476c0e727217787857974b0e760b4b9c1e44e2665b661d66224e40e246611bbab911572f3e50e210e25517e551f90e1ab23f0e50e2cb55190b170b212a4118517737b9ddcdaa0b1b0beb3b2e9fb9bbabab099aadd0b1bcdaa4214b00a299859bbfbabab391a71a0beb12a2111d1d8517737b1bb76c1170b0740e17b7b117737b1976c1170beb3312a40e187b8517727b91b96c3b9a90beb0e96b1e94d2b9c09188f76c1270b0740e17b7b117737b26c0b00d90f80f9dd20beb3b491d1d93e404 30))) (by decide +kernel)
def Zek : List ZD := Zas ZV 128 9 [0x7040d3050806,0x210a03050806,0x2340c3050805,0x782260c3050806,0x37040c3050806,0x38040c3050806,0x39040c3050806,0x3a040c3050806,0x3b040c3050806,0x4f03050806,0x4f43050806,0x4f83050806,0x2904203050806,0x704203050806,0x4443050806]
set_option maxHeartbeats 0 in
lemma Zhy : Zq ZF Zek := capStep ZaW (Zae 45 62 0 (Zg Zaa 325 (unW 0x61f5112c1b911660e16650f5511e565500f90e11b4d0e67b551b11b070f003b40bfc1b40b11b3b403032e07170b40a4f0070b1703000e10e0110011441f46e1ae30e10e0110011446e1ae35110e0110011665513e58e3551b1a4b00b010b43b2994f8594f1b431e47124ba40b2178570b30e0b914b84f00b020b4dd2a998584f9432e451172f00b080b42672f0e5174f74f5434164511a40b28610e510b3160b2010f6cdc90f80f55110f10c1b12f5517c1660e5161660e5cb15e500f12f0e50e11b64f0e6cb5570b007171b7cd4477b14343441b7c7c17c0beb7c1b41b7c6b491e4044 29))) (by decide +kernel)
def Zel : List ZD := Zas ZV 128 9 [0x7040df850806,0x704201850806,0x7044c1850806,0xe084050806,0x40c3400806,0x40c5210806,0x40c3410806,0x40c3420806,0x61852d0806,0x2100c30a0806,0x2440c30a0806,0x7040c30a0806,0x23040c30a0806,0x42030a0806,0xe0818a0806]
set_option maxHeartbeats 0 in
lemma Zhz : Zq ZF Zel := capStep ZaW (Zae 45 62 0 (Zg Zaa 340 (unW 0x51feded0b2b000b2dab0e02b2b0b9b0029f60f2b2b9b9e0e0fede4f2e0440e0770e40019f7744775e3bb7709f000b407c2700b86703000cab4c0b4b70f00ab42ab02b486ccab403032e0bb770b010fab41f4472748674d4fd4f34492f772e01e4020e748786f8f0e7354f0e3c4f2674b2e22e05b1e6229e062e0443e2005b1e6224e30e20e3bc262e0445e2005b1e6224e30e20e392f260b4b2e2e8f1e4665b66221d665e466d8f251100eb113e25583e54e30e2855c8f0b1b0e00b0c003b31f0b1b00ac0e3b9d9e03ba1b0beb1b10f1b6c3b993bbc3b982f3b03b2b3b3ba1b00eb00b1b003b93b31f6b3b93bb4f0e3b00b8f1e01b41faa0b0beb1b1b91b1b6b1b91ba8f1b1b02b1b 34))) (by decide +kernel)
def Zem : List ZD := Zas ZV 128 9 [0x206182941a06,0x206185051a06,0x206a03051a06,0x29040c3051a06,0x7040c3051a06,0x4203051a06,0xe081851a06,0x40c30a1a06,0x2180c3053806,0x2180d3860a06,0xf04301860a06,0x704301860a06,0x4304060a06,0x45c4060a06,0x44c6060a06]
set_option maxHeartbeats 0 in
lemma ZhA : Zq ZF Zem := capStep ZaW (Zae 45 62 0 (Zg Zaa 332 (unW 0x5e12c1b91e1660e166bc93e11b49f0e625f3e13d1b8b2e178b3e175c8bdb1bdb5d7db6e13d1b8b1e178b3e175c8bdb1e11bdb5d7db6b86b14b70f91b96b3b1b696b1b1b91bdb5c6b1b1b8bcc0d88b14b1b0e8b690d64f90f9db0e8b80f8b80f1b1b981b14b0e1b691b1bfd1bdb5c99dd96cd1b6991d81d91194b95c5c5b5c9bbbb82e0440e064b6446e82e3a2f33a2f36b0b1b000b9003b90b6b0e06b96b998e07b11e0140017b4400117b447b7b315f3339f0e315f36b14b70f00a0f469a0f486b06ba0f4032e0714b640a4f004b874b030005f600614ba0f4bcd464b805f4636bc682e014b64460064b642e833f4ff4fa2f337b94b6c164b0b0a0f414b7b84b84b7b4b73 33))) (by decide +kernel)
def Zen : List ZD := Zas ZV 128 9 [0xe086030a06,0x4301861406]
set_option maxHeartbeats 0 in
lemma ZhB : Zq ZF Zen := capStep ZaW (Zae 45 62 0 (Zg Zaa 65 (unW 0x859f5b8874b0ccc8b8874b65b5b0e8664b65b5b8bdb0e8bb74b5cdb6b96b993b1b3b91b1e96b90c3b91b8b8b91f96b96b7d3b2b35f2b9 7))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZkM : List ZD := ((Zeh ++ (Zei ++ Zej)) ++ ((Zek ++ Zel) ++ (Zem ++ Zen)))
set_option maxRecDepth 16384 in
lemma ZfX : Zq ZF ZkM := (Zx (Zx Zhv (Zx Zhw Zhx)) (Zx (Zx Zhy Zhz) (Zx ZhA ZhB)))
def Zdm : List ZD := Zas ZV 128 10 [0x20618284022d,0x20618284030e,0x206182840296,0x20618284023a,0x2061828402c6,0x206182842406,0x206182846406,0x206182843a06,0x2061829c0806,0x206182940806,0x206185050806,0x206193050806,0x2069c3050806,0x206a03050806,0x2100c3050806]
set_option maxHeartbeats 0 in
lemma ZgL : Zq ZF Zdm := capStep ZfX (Zae 45 92 0 (Zg Zaa 738 (unW 0xe100e1016af1b01140e14170210c0e15af17411cb18151bc6e10365f1334306f737b13674b221c01e25b22ea0e25b295fa22665b662252aa22d1f4e4f742232aa0e2f5f664af0b0aa001a40ea0aa0b01bcc2a40ea0b0e5f1b1b8a50ea1b4c0344355fa334434433af20f14b2da4d5f1a12af4044b5b20f14ba420e40b15b120f1a1cb484514b10e414a0e433e4181f26702cab074221c01e25b0e23c41e200e25b0e242805b86862250e26203b0f734345f232c1f83c2f14b1afcc914b5b29c5f1225b29e3f704ba744b7b15b1617b1211cb5b87b51ac900f14bcced5b29b0f734bc1f7b1ed0b9b5fa4a5fa4292995fa220af40410e40b6b4f96a62685f85f84562e4a0e420e430e4651d2f1bb1b62f120f1661616655f9f13e57b0e5a0e520e5bd62f0e11b22f0e6cb557b1e511c2fa4116611a655155e9fa1e5d9f0e510e520e5440e1a40e6cb5540e5c9f511c2f4c9112621126b9f5511e5a9f25501f0e599f11e5a0e59c90e14c42f626cb5589f0e575f11e0140014b44015b11414b1a1f3365f17e300e3a0e3b1f21e3cb8335331f2e0a400bb3ca44002c6dbba46db2f2e355fa5e300e301f11e3b1f21e3cb83353fc2e04420292400b2f964626a1f4e345f2320e300e3bb11e3a0e3cb833535110e0110011665513e57e379f53500e501f11e5a0e569f21e511c0c2c1c1bb61c1bb6bb85cb858587d53c1cbd17d9cad21f681fcb8558ec5858bc5840f58 66))) (by decide +kernel)
def Zdn : List ZD := Zas ZV 128 10 [0x2260c3050806,0x2440c3050806,0xf040c3050806,0x29040c3050806,0x7040c3050806,0x23040c3050806,0x4203050806,0xe081850806,0x40c30a0806,0x40c3051a06,0x4301860a06]
set_option maxHeartbeats 0 in
lemma ZgM : Zq ZF Zdn := capStep ZfX (Zae 45 92 0 (Zg Zaa 462 (unW 0xcb8cb15b5d3d91f8cb15b5b91f8cbcb9c15b5b3c3c91fcb8cb2c15bb1fabfe5f5b9bfcb7b00cbb07b42c07b3c3d480cb8cb8cb8cb033c7b3439c8bf3bbc3f25f3c02cbb00c422c025b244f480bc868626035dfc343c1f837bfa40f1c0a34f1c014fdca75f6b0b1f6b2c6bb2fa001c00cfc026fe2f0c1f6b092f10dcbb01440f01ad6bf47b193f117b17b1034326fe2f316f7b315bf01e1411c0b0120f121b0f10b4bf01170b8159e131000e10b03bf707b11b0f1a5ba0b02bf0a0aabda2aeca0b01bccaa1bfa8a5a0b035f6b1baab0fa6b4caa30040fc1b0aa002dab040f6b06225b20b022421c0b074b0bf00e25b2e252605b1e61e23200b5f700b00e2f5f60e2f12e0a4e0d1f422e0fafeafd1f48050e0daf0d2c0d40dfccaf03300a1f30300a1f30030e1011d2f10ead5f1a17baf21aaf0e1aa5fa118155e1d1f41131e1aabd747b0e122021d2f19af1b82f2242120f122c5f11e211225216f3e1228af82f22320e11b7af0e27b11 46))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zis : List ZD := (Zdm ++ Zdn)
set_option maxRecDepth 16384 in
lemma Zit : Zq ZF Zis := (Zx ZgL ZgM)
def Ziu : List ZD := [([0, 1, 2, 3, 4, 5].map xN, 9, 2)]
set_option maxHeartbeats 0 in
lemma Ziv : Zq ZF Ziu := capStep Zit (Zae 45 26 0 (Zg Zaa 36 (unW 0x61f3c1c2c2c1cdc22f2c1c9cf0fdcc4fcb1cbccbbbcbbbcb42ff0f1cec51f2de0f61f00fbdbbf06fcbbb 6))) (by decide +kernel)
lemma Ziw : Zq ZF [([0, 1, 2, 3, 4, 5].map xN, 9, 2)] := Ziv

def T_raw : Nat := 12659543489495634427
def wit : Circuit := ⟨[⟨.or, [5,3]⟩, ⟨.and, [0,5]⟩, ⟨.or, [1,4]⟩, ⟨.and, [2,8]⟩, ⟨.not, [1]⟩, ⟨.or, [9,0]⟩, ⟨.or, [4,11]⟩, ⟨.or, [12,10]⟩, ⟨.and, [6,11]⟩, ⟨.not, [14]⟩, ⟨.or, [7,15]⟩, ⟨.and, [16,13]⟩], 17⟩
lemma wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
lemma wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := ZfI wit_legal (by decide +kernel)
lemma upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
lemma lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact ZcR (T := T_raw) (Tp := stop_T) (V := 12) (Lf := 9) (p0 := 0) (p1 := 2) (p2 := 3) (p3 := 11) (by decide +kernel) (by decide +kernel) stop_B (by change ZR true stop_R stop_T 9; exact stop_L) (by decide) Ziw h hlt

end PEqualNP.Outside.V_meta_127178__k12_aux

theorem PEqualNP.Outside.V_meta_127178__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659543489495634427 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659543489495634427 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127178__k12_aux.upper, PEqualNP.Outside.V_meta_127178__k12_aux.lower⟩
