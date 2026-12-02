import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130073__k13
open PEqualNP.CircuitLowerBounds
theorem engine_credit_MiguelTorresPerez_V_meta_126997_k12_Apache2 : True := trivial
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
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
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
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
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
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
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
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
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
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
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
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
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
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
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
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
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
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
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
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
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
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
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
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
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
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
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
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
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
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
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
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
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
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
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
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
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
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
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 17361641481138401520
def w1 : Nat := 12297829382473034410
def w2 : Nat := 14757395258967641292
def w3 : Nat := 18446462603027742720
def w4 : Nat := 18374966859414961920
def w5 : Nat := 18446744069414584320
def w6 : Nat := 14699973487531969536
def w7 : Nat := 18374686483949813760
def w8 : Nat := 18446462598732840960
def w9 : Nat := 1080880403494997760
def w10 : Nat := 2497847057451721386
def w11 : Nat := 3435973836
def w12 : Nat := 17294086455919964160
def w13 : Nat := 17361376567555522560
def w14 : Nat := 57421771435671756
def w15 : Nat := 17197820544983690922
def w16 : Nat := 57646071807790284
def w17 : Nat := 14699749187159851008
def w18 : Nat := 3746770585305219072
def w19 : Nat := 225179981368524
def w20 : Nat := 18446744072850558156
def w21 : Nat := 723401728380766730
def w22 : Nat := 11574427654092267680
def w23 : Nat := 18432332555757604044
def w24 : Nat := 71776119077928960
def w25 : Nat := 18442505391958978800
def w26 : Nat := 67818908009165040
def w27 : Nat := 18432388630850633676
def w28 : Nat := 224300372118528
def w29 : Nat := 18446727516357980400
def w30 : Nat := 187649984473770
def w31 : Nat := 3674993371882992384
def w32 : Nat := 18446500712854201002
def w33 : Nat := 868082074056920076
def w34 : Nat := 1085086035472220160
def w35 : Nat := 6124988953138320640
def w36 : Nat := 12295003594639319200
def w37 : Nat := 67555025218437360
def w38 : Nat := 13889313184910721216
def w39 : Nat := 14699973484109365248
def w40 : Nat := 14757170082422194176
def w41 : Nat := 18442521884633399280
def w42 : Nat := 225176545447116
def w43 : Nat := 4294901760
def w44 : Nat := 4919131752989213764
def w45 : Nat := 18085043209519168250
def w46 : Nat := 224303794670592
def w47 : Nat := 281470681743360
def w48 : Nat := 3746713415867891712
def w49 : Nat := 5787213827046133840
def w50 : Nat := 723578337436019370
def w51 : Nat := 9838263505978427528
def w52 : Nat := 12297641735351828480
def w53 : Nat := 17216961135462248174
def w54 : Nat := 18446744072837188608
def w55 : Nat := 262417916030634
def w56 : Nat := 48038393173158570
def w57 : Nat := 12249790989299875840
def w58 : Nat := 18084954904991541930
def w59 : Nat := 18446462602155393024
def w60 : Nat := 18446518892869189632
def w61 : Nat := 1081144286285725440
def w62 : Nat := 17361640450346250240
def w63 : Nat := 18446650248717314730
def w64 : Nat := 18446686903399861248
def w65 : Nat := 4919281870686178508
def w66 : Nat := 17365598692207165440
def w67 : Nat := 18446519769042518016
def w68 : Nat := 18446686902527511552
def w69 : Nat := 18446742978492890880
def w70 : Nat := 12249977906276641280
def w71 : Nat := 17294102948594384640
def w72 : Nat := 17364755143450165452
def w73 : Nat := 280375465148160
def w74 : Nat := 281474117717196
def w75 : Nat := 1080863910820577280
def w76 : Nat := 1084522862180368332
def w77 : Nat := 5497853135693827148
def w78 : Nat := 6125175870115086080
def w79 : Nat := 13889326430589865164
def w80 : Nat := 14700011601653329578
def w81 : Nat := 14757395255531667456
def w82 : Nat := 17293822573129236480
def w83 : Nat := 18226332609794863344
def w84 : Nat := 18378908608601456640
def w85 : Nat := 18422818335611355050
def w86 : Nat := 18446462599591821312
def w87 : Nat := 18446687778714209484
def w88 : Nat := 264917625139440
def w89 : Nat := 1152640029898506240
def w90 : Nat := 6845575888801652480
def w91 : Nat := 17294087486712115440
def w92 : Nat := 17577817561837401072
def w93 : Nat := 18062524867779689130
def w94 : Nat := 18085032171453214960
def w95 : Nat := 18229710309516177648
def w96 : Nat := 18446744069414636748
def w97 : Nat := 264913582878960
def w98 : Nat := 768614333720210090
def w99 : Nat := 3472328296227680304
def w100 : Nat := 3746713419290443776
def w101 : Nat := 3746994885677285376
def w102 : Nat := 12320347724212513530
def w103 : Nat := 14699749188032200704
def w104 : Nat := 14700030654419042304
def w105 : Nat := 17216923606038006988
def w106 : Nat := 17510262536618963712
def w107 : Nat := 17721945944086347760
def w108 : Nat := 18446744070559908932
def w109 : Nat := 3422604288
def w110 : Nat := 768438411859724970
def w111 : Nat := 2459565876494606882
def w112 : Nat := 2497996591033133738
def w113 : Nat := 3689348813882916864
def w114 : Nat := 3746751529116902058
def w115 : Nat := 3746770588741192908
def w116 : Nat := 3746994885690707148
def w117 : Nat := 4539697694678990592
def w118 : Nat := 5787390436101386480
def w119 : Nat := 6872211557990727680
def w120 : Nat := 11574438692158220970
def w121 : Nat := 12249978636421081770
def w122 : Nat := 12321754755499010730
def w123 : Nat := 14757170082422246604
def w124 : Nat := 14974412466062085324
def w125 : Nat := 17197745778192984746
def w126 : Nat := 17578393774649966592
def w127 : Nat := 17582039750862237936
def w128 : Nat := 17654379923751630080
def w129 : Nat := 18374910783466294272
def w130 : Nat := 18442240478376099840
def w131 : Nat := 18442520853841248000
def w132 : Nat := 18446537658726630468
def w133 : Nat := 18446744072277895850
def w134 : Nat := 18446744073709486080
def w135 : Nat := 4008636142
def w136 : Nat := 720586935663331840
def w137 : Nat := 868294004923223244
def w138 : Nat := 922126094231669964
def w139 : Nat := 3526372316402430192
def w140 : Nat := 3674937296789962752
def w141 : Nat := 6147501797319659600
def w142 : Nat := 6147507294877799760
def w143 : Nat := 6148820867675914240
def w144 : Nat := 6148914689804861440
def w145 : Nat := 10127624197330734220
def w146 : Nat := 12610271374108307200
def w147 : Nat := 13892704130311179468
def w148 : Nat := 17072280789786094828
def w149 : Nat := 17149969068787297792
def w150 : Nat := 17216698429492559872
def w151 : Nat := 17351508227355635916
def w152 : Nat := 17361377598347673840
def w153 : Nat := 17578661999602102512
def w154 : Nat := 17721934948970067440
def w155 : Nat := 17723071912712929280
def w156 : Nat := 18014673391583296000
def w157 : Nat := 18082217421685453040
def w158 : Nat := 18226345803934399728
def w159 : Nat := 18229670572478745804
def w160 : Nat := 18229723555195321596
def w161 : Nat := 18374966858559310848
def w162 : Nat := 18377512271783528970
def w163 : Nat := 18378345435309604812
def w164 : Nat := 18396162471486049356
def w165 : Nat := 18446462602168762368
def w166 : Nat := 18446462603027795148
def w167 : Nat := 18446650250148948650
def w168 : Nat := 18446686899104907264
def w169 : Nat := 225176558816460
def w170 : Nat := 262709978263278
def w171 : Nat := 264914403913968
def w172 : Nat := 281470681795584
def w173 : Nat := 57421774858276044
def w174 : Nat := 70369817935872250
def w175 : Nat := 70932570320928972
def w176 : Nat := 360293467831665920
def w177 : Nat := 360304462947946240
def w178 : Nat := 720763587668257450
def w179 : Nat := 723402415575534250
def w180 : Nat := 864704322795998208
def w181 : Nat := 1083695196212432650
def w182 : Nat := 1148435428713435120
def w183 : Nat := 2497847059733457578
def w184 : Nat := 2498071357823839914
def w185 : Nat := 3689292520605548544
def w186 : Nat := 4957562467527740620
def w187 : Nat := 6124895494649937920
def w188 : Nat := 6866947422733225036
def w189 : Nat := 11596945995831746800
def w190 : Nat := 12658122850304700330
def w191 : Nat := 14699973484109417472
def w192 : Nat := 14699973488387620608
def w193 : Nat := 14699973488404319232
def w194 : Nat := 14757170078986272768
def w195 : Nat := 14757170958595522764
def w196 : Nat := 16927600444109941482
def w197 : Nat := 17197596244611572394
def w198 : Nat := 17307386354731069488
def w199 : Nat := 17307597460963651632
def w200 : Nat := 17364467268972116730
def w201 : Nat := 17365032426538859772
def w202 : Nat := 17365862574997893120
def w203 : Nat := 17365863605790044400
def w204 : Nat := 17509995355293351936
def w205 : Nat := 18374388447579140336
def w206 : Nat := 18374742559042843392
def w207 : Nat := 18374910784321932288
def w208 : Nat := 18419899089289257120
def w209 : Nat := 18428941610357145792
def w210 : Nat := 18442256971050520320
def w211 : Nat := 18446462599605190656
def w212 : Nat := 18446686899104959488
def w213 : Nat := 18446727516560093424
def w214 : Nat := 18446730827777765616
def w215 : Nat := 18446744069414636544
def w216 : Nat := 3435921408
def w217 : Nat := 4294945450
def w218 : Nat := 4294954188
def w219 : Nat := 187647702772394
def w220 : Nat := 224303808040140
def w221 : Nat := 224595856903236
def w222 : Nat := 229045510918224
def w223 : Nat := 262705969688302
def w224 : Nat := 281470681795788
def w225 : Nat := 281474976645120
def w226 : Nat := 2825787833715210
def w227 : Nat := 47851476196393130
def w228 : Nat := 47888860162171562
def w229 : Nat := 57702146900819916
def w230 : Nat := 67553994426286080
def w231 : Nat := 71776849222369450
def w232 : Nat := 71777149870080240
def w233 : Nat := 72041032660807920
def w234 : Nat := 72056494543077120
def w235 : Nat := 720856316012199680
def w236 : Nat := 721325953506257442
def w237 : Nat := 723390690314813440
def w238 : Nat := 730157230902610466
def w239 : Nat := 759571812652321418
def w240 : Nat := 864971504121609984
def w241 : Nat := 868082898690641100
def w242 : Nat := 922337200464252108
def w243 : Nat := 1080867209355461376
def w244 : Nat := 1081091509727579904
def w245 : Nat := 1085102528146640640
def w246 : Nat := 1138513281163251660
def w247 : Nat := 2497847060874325674
def w248 : Nat := 2516987651352882926
def w249 : Nat := 3617008641903833650
def w250 : Nat := 3689292524041469952
def w251 : Nat := 3689348817318890700
def w252 : Nat := 3689573990428311552
def w253 : Nat := 3742759503334011888
def w254 : Nat := 3746713414995542016
def w255 : Nat := 3746770585318588620
def w256 : Nat := 3746770586177568768
def w257 : Nat := 3746770588727823360
def w258 : Nat := 3746937716240010240
def w259 : Nat := 4340410370284600380
def w260 : Nat := 4921392383256185932
def w261 : Nat := 5764695485306654720
def w262 : Nat := 5826620925090222300
def w263 : Nat := 6124999948254600960
def w264 : Nat := 6845564893685372160
def w265 : Nat := 8286749760128316160
def w266 : Nat := 9982943851654580874
def w267 : Nat := 11529390970613309440
def w268 : Nat := 11529495424217972480
def w269 : Nat := 11574251045037015040
def w270 : Nat := 11577242446809702570
def w271 : Nat := 11577253441925982890
def w272 : Nat := 11595903641628503276
def w273 : Nat := 11719107999768421026
def w274 : Nat := 12250071364765024000
def w275 : Nat := 12252616777133591050
def w276 : Nat := 12285961073571430528
def w277 : Nat := 12295014589755599520
def w278 : Nat := 12297641736783462400
def w279 : Nat := 12297923203170304000
def w280 : Nat := 13527405908887011328
def w281 : Nat := 13527612317570695168
def w282 : Nat := 13902824189954408688
def w283 : Nat := 14699749183737298944
def w284 : Nat := 14699749187159903232
def w285 : Nat := 14699973487531917312
def w286 : Nat := 14700029562624999168
def w287 : Nat := 14700030657841646592
def w288 : Nat := 14703351238792891404
def w289 : Nat := 14738254668489084040
def w290 : Nat := 14754017507706719424
def w291 : Nat := 14757170083281174528
def w292 : Nat := 14757170371048505412
def w293 : Nat := 14757395255531719884
def w294 : Nat := 14757395258967588864
def w295 : Nat := 14757451549668016128
def w296 : Nat := 14916149568230969088
def w297 : Nat := 15046755950319947984
def w298 : Nat := 15875430926332779600
def w299 : Nat := 15914838024376868060
def w300 : Nat := 16204198715729174752
def w301 : Nat := 17197820543842822826
def w302 : Nat := 17216395977895505132
def w303 : Nat := 17216736831667577582
def w304 : Nat := 17216961131453612032
def w305 : Nat := 17339123139398922400
def w306 : Nat := 17361641481340514544
def w307 : Nat := 17365019026240893132
def w308 : Nat := 17365019232399323388
def w309 : Nat := 17506321826814554866
def w310 : Nat := 17654204001891144960
def w311 : Nat := 17654390918867910400
def w312 : Nat := 17721664537829048320
def w313 : Nat := 18014662396467015680
def w314 : Nat := 18062513142518968320
def w315 : Nat := 18086081096956422894
def w316 : Nat := 18216212550151634124
def w317 : Nat := 18229710309314064624
def w318 : Nat := 18374686483094175744
def w319 : Nat := 18374702976624234240
def w320 : Nat := 18374873400926579200
def w321 : Nat := 18374910780043689984
def w322 : Nat := 18374950366740541440
def w323 : Nat := 18374967890207113200
def w324 : Nat := 18378077429350272012
def w325 : Nat := 18379188984066604800
def w326 : Nat := 18389041707765399552
def w327 : Nat := 18389228770771053090
def w328 : Nat := 18397485201154441040
def w329 : Nat := 18398892232440938240
def w330 : Nat := 18422537230001766400
def w331 : Nat := 18442241509168251120
def w332 : Nat := 18442508690493862896
def w333 : Nat := 18446462601596108800
def w334 : Nat := 18446479095702163200
def w335 : Nat := 18446500716276753066
def w336 : Nat := 18446650245854003200
def w337 : Nat := 18446687775278235648
def w338 : Nat := 18446687779573189836
def w339 : Nat := 18446725308711104238
def w340 : Nat := 18446727516526407920
def w341 : Nat := 18446727516610621680
def w342 : Nat := 18446729758365119226
def w343 : Nat := 18446743196663860224
def w344 : Nat := 18446744070273564672
def w345 : Nat := 18446744070846218240
def w346 : Nat := 18446744072850505728

def s0_T : Nat := 3182967604875373612
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,32]
def s0_QM : List Nat := [1,2,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 2 5 32 33 1023 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w2,w300],[w299,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w53,w0],[w111,w2,w0],[w22,w2,w0],[w49,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 7668058320836127338
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1]],[3,5,6],[2,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,32,64]
def s1_QM : List Nat := [4,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 3 3 8 73 511 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,5]]
def s1_d_1 : List (List Nat) := [[w1,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w1,w38,w2],[w1,w38],[w33,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 3) (nx := s1_x_2) (decHints s1_P 5 [270640]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 10995706271387654296
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[3,4],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,16]
def s2_QM : List Nat := [1,2,4,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 2 5 32 33 1023 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w249,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w1,w2,w45],[w99,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [4656]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 2893606913523066920
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1]],[3,5],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,32]
def s3_QM : List Nat := [2,4,16,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 2 4 16 17 255 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w51,w22],[w21,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w51,w1,w0],[w21,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [4656]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,2,5],[0,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,32]
def s4_QM : List Nat := [1,16,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 3 3 8 73 511 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 3233633873789201632
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false),(6148914691236517205,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_3
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(0,0,2),(0,0,1)]),(0,[]),(1,[]),(1,[(0,0,1)]),(2,[]),(1,[(0,0,2)]),(3,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[5,6,7,10,13],[0,2,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [32,64,128,1024,8192]
def s5_QM : List Nat := [1,4,16,256,512,4096,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 8 8 255 5 8 256 4311810305 1099511627775 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,5,3,6,8,10,4,7,9,1]]
def s5_d_3 : List (List Nat) := [[w1,w38,w6,w0],[w1,w2,w296,w0],[w99,w1,w6,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 3 [160]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 3 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w1,w38,w2,w0,w4],[w99,w1,w2,w0,w4],[w1,w6,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 3) (nx := s5_x_3) (decHints s5_P 21 [16429206235659065137,6627840]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 3 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 3) (nx := s5_x_4) (decHints s5_P 16 [7104574845142372659,1506]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 7957419012188434030
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[0],[]],[1,2,3,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64]
def s6_QM : List Nat := [1,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 5 2 4 341 1023 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w273,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w22,w1,w2],[w21,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [4146]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 4485090715960753726
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[1],[]],[1,2,3,4,5],[0,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32]
def s7_QM : List Nat := [1,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 3 5 2 4 341 1023 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w2,w309]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w2,w53,w0],[w21,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12306]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3385069721987198714
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(2,[]),(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,7,9,10,11,13],[0,2,8,12,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,128,512,1024,2048,8192]
def s8_QM : List Nat := [1,4,256,4096,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 31 7 5 32 1108378657 34359738367 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,2,5,4,0,3,6]]
def s8_d_3 : List (List Nat) := [[w6,w15,w0,w4],[w1,w6,w12,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w1,w6,w0,w4],[w1,w2,w12,w0,w4],[w9,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 8 [8891928131]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 3 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (decHints s8_P 13 [1234514281993490912,6]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 9262356915991249034
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,3,7,15],[0,5,6,9,11])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,128,32768]
def s9_QM : List Nat := [1,32,64,512,2048]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 4 5 32 33825 1048575 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 12609708415564820222
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,2,4,10,11,13],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,16,1024,2048,8192]
def s10_QM : List Nat := [1,256,4096,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 6 4 16 1118481 16777215 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 4539134736135503614
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,2,4,6,7,9,11,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,16,64,128,512,2048,8192]
def s11_QM : List Nat := [1,256,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 15 8 4 16 286331153 4294967295 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1504]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 3241515293398019324
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[2,4,7,11,13],[0,12,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,16,128,2048,8192]
def s12_QM : List Nat := [1,4096,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 7 5 3 8 4681 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [1504]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 3385299519917457402
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (18374686483949813760,3,[0,1,2],false) := mkSlice (w := 24) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(18374686483949813760,3,[0,1,2],false),(4919131752989213764,4,[2,3,4],false),(14757170082422194176,4,[0,2,3],false),(18446462603027742720,6,[0,1,2,3],false),(18374966859414961920,4,[4,2,1,0],true),(3689348814741910323,4,[0,2,3,4],false),(1229782938247303441,3,[2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(6148914691236517205,5,[1,2,3,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2)]),(2,[(1,0,2)]),(2,[(2,0,2)]),(3,[(0,2,3),(0,1,3)]),(1,[]),(4,[]),(5,[]),(3,[(3,0,2),(2,1,4)]),(6,[]),(3,[]),(3,[(0,1,3),(3,0,3)]),(3,[(0,1,2),(1,0,4)]),(7,[(0,1,3)]),(3,[(2,1,2)]),(3,[(0,1,3),(1,0,4)]),(3,[(0,1,3),(2,0,4)]),(3,[(3,2,3)]),(3,[(0,0,3)]),(3,[(3,1,3)]),(2,[]),(3,[(0,1,3)]),(3,[(0,2,3)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(3,[(1,0,3)]),(3,[(3,0,3)]),(3,[(0,1,2)]),(3,[(2,1,3)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(8,[(0,2,3)]),(7,[(0,2,3)]),(8,[]),(7,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,6,8,9,10,12,14,15,17,20,22,23,25,26,27,29],[0,2,16,18,24,28,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,64,256,512,1024,4096,16384,32768,131072,1048576,4194304,8388608,33554432,67108864,134217728,536870912]
def s13_QM : List Nat := [1,4,65536,262144,16777216,268435456,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 35 35 255 18 8 256 (ofL [72340172838076673,4521260802379792,65793]) (ofL [1152921504606846975,1152921504606846975,16777215]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[5,6,7,0,1,9,10,17,35,21,29,23,25,36,22,39],[24,26,37,38,41,45,48,30,42,44,47,49,53,56,60,68],[13,19,50,51,61,62,63,64,65,67,69,70,73,74,75,79],[94,14,15,40,43,46,52,54,55,57,58,66,71,72,4,8],[11,16,27,32,34,59,76,77,78,84,85,86,90,91,92,95],[96,99,105,107,108,2,3,12,18,20,28,31,33,80,81,82],[83,87,88,89,93,97,98,100,101,102,103,104,106,109,110,111],[112,113,114]]
def s13_d_3 : List (List Nat) := [[w1,w2,w204,w41],[w102,w2,w126,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 2 = s13_d_3.length := rfl
def s13_d_4_0 : List (List Nat) := [[w35,w6,w0,w45,w3],[w35,w2,w12,w45,w3],[w35,w2,w0,w45,w7],[w9,w1,w2,w45,w7],[w176,w1,w2,w0,w7],[w265,w1,w0,w4,w3],[w145,w1,w0,w7,w4],[w1,w146,w2,w0,w7],[w1,w298,w0,w4,w3],[w9,w49,w1,w2,w7],[w181,w1,w2,w0,w7],[w1,w2,w0,w312,w4],[w1,w2,w0,w154,w7],[w35,w1,w6,w0,w7],[w35,w1,w2,w0,w84],[w35,w1,w17,w0,w7],[w2,w196,w0,w7,w4],[w117,w1,w2,w0,w7],[w1,w38,w2,w7,w41],[w102,w38,w2,w4,w3],[w1,w2,w106,w41,w3],[w1,w2,w0,w204,w4],[w1,w2,w126,w4,w41],[w37,w1,w2,w126,w4],[w240,w1,w2,w0,w4],[w33,w1,w2,w7,w41],[w33,w102,w2,w4,w3],[w2,w15,w0,w7,w4],[w139,w15,w0,w4,w3],[w6,w15,w0,w7,w4],[w10,w0,w158,w4,w3],[w10,w6,w0,w7,w4],[w9,w1,w6,w0,w7],[w9,w31,w1,w0,w7],[w182,w1,w2,w0,w3],[w142,w1,w2,w0,w7],[w9,w1,w2,w0,w84],[w1,w190,w2,w0,w7],[w9,w1,w17,w0,w7],[w9,w140,w1,w0,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 2) (nx := s13_x_3) (decHints s13_P 9 [57461162315395]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_1 : List (List Nat) := [[w187,w1,w17,w0,w4],[w2,w125,w0,w7,w4],[w17,w125,w0,w7,w4],[w112,w17,w0,w7,w4],[w140,w1,w82,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 2) (nx := s13_x_3) (decHints s13_P 5 [3508906467827]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4 : List (List Nat) := (s13_d_4_0 ++ s13_d_4_1)
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append s13_l_4_0 s13_l_4_1)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 45 = s13_d_4.length := by decide +kernel
def s13_d_5_0 : List (List Nat) := [[w49,w2,w0,w45,w4,w3],[w35,w2,w0,w45,w4,w3],[w1,w6,w0,w45,w4,w3],[w1,w2,w12,w45,w4,w3],[w9,w1,w2,w45,w4,w3],[w1,w2,w0,w156,w4,w3],[w176,w1,w2,w0,w4,w3],[w1,w2,w0,w45,w7,w4],[w49,w145,w1,w0,w4,w3],[w145,w1,w0,w4,w3],[w261,w1,w2,w0,w4,w3],[w1,w146,w2,w0,w4,w3],[w49,w1,w6,w0,w4,w3],[w49,w1,w2,w12,w4,w3],[w9,w49,w1,w2,w4,w3],[w49,w1,w2,w0,w7,w4],[w1,w6,w0,w85,w3],[w1,w289,w0,w4,w3],[w1,w2,w12,w0,w85,w3],[w1,w2,w305,w0,w4,w3],[w181,w1,w2,w0,w4,w3],[w1,w2,w0,w7,w85],[w1,w2,w0,w4,w330],[w1,w2,w0,w154,w4,w3],[w189,w1,w2,w0,w4,w3],[w35,w1,w6,w0,w4,w3],[w35,w1,w6,w0,w3],[w35,w1,w2,w12,w0,w3],[w37,w35,w1,w2,w0,w3],[w35,w1,w2,w0,w7,w4],[w35,w1,w2,w0,w7],[w2,w196,w0,w4,w3],[w117,w1,w2,w0,w4,w3],[w1,w38,w2,w4,w41,w3],[w37,w1,w38,w2,w4,w3],[w1,w38,w2,w0,w7,w4],[w1,w2,w0,w106,w4,w3],[w1,w2,w0,w126,w4],[w33,w1,w2,w4,w41,w3],[w37,w33,w1,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 45) (nx := s13_x_4) (decHints s13_P 147 [5443465158157107456,12974633933964675963,16934271112825553145,13529378572671412,16477296861777104437,14988646116044772400,5764912155318156138,12757659990132479365,14066003215476527435,13627905802055582279,2385989798546166208,2797399603851480528,15406209659018538332,68011279310]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := [[w33,w1,w2,w0,w7,w4],[w2,w15,w0,w4,w3],[w1,w2,w0,w158,w4,w3],[w139,w1,w2,w0,w4,w3],[w1,w6,w2,w0,w7,w4],[w6,w15,w0,w4,w3],[w10,w6,w0,w4,w3],[w1,w6,w0,w158,w4,w3],[w139,w1,w6,w0,w4,w3],[w1,w6,w12,w0,w4,w3],[w9,w1,w6,w0,w4,w3],[w1,w6,w0,w7,w4],[w1,w2,w0,w308,w4,w3],[w1,w2,w199,w0,w4,w3],[w1,w2,w0,w4,w326],[w31,w1,w12,w0,w4,w3],[w9,w31,w1,w0,w4,w3],[w31,w1,w0,w7,w4],[w1,w2,w0,w93,w4,w3],[w9,w1,w2,w12,w0,w3],[w1,w2,w12,w0,w41,w3],[w1,w2,w12,w0,w7,w4],[w142,w1,w2,w0,w4,w3],[w1,w290,w0,w4,w3],[w1,w2,w0,w7,w41],[w1,w2,w0,w4,w130],[w1,w102,w2,w0,w4,w3],[w102,w2,w0,w4,w3],[w1,w288,w0,w4,w3],[w1,w2,w0,w4,w84],[w37,w9,w1,w2,w0,w3],[w1,w190,w2,w0,w4,w3],[w9,w1,w2,w0,w7,w4],[w9,w1,w2,w0,w7],[w187,w1,w2,w0,w7,w4],[w1,w17,w2,w0,w7,w4],[w1,w17,w0,w7,w4],[w140,w1,w0,w7,w4],[w1,w2,w82,w0,w7,w4],[w75,w1,w2,w0,w7,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 45) (nx := s13_x_4) (decHints s13_P 171 [15762634018146992835,15132864543615271191,2511950870608659799,18144376241488531232,4914477296050302000,4954490796294160065,9205607554238989070,13961389618274115793,10248447646068325939,3535095019455324245,1499349095675920323,15122727678518800911,5099395239367537458,2253062275630955535,4121973315619074286,3725449767205156052]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5 : List (List Nat) := (s13_d_5_0 ++ s13_d_5_1)
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append s13_l_5_0 s13_l_5_1)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 80 = s13_d_5.length := by decide +kernel
def s13_d_6 : List (List Nat) := [[w1,w2,w0,w45,w4,w3],[w49,w1,w2,w0,w4,w3],[w1,w2,w0,w4,w85,w3],[w35,w1,w2,w0,w4,w3],[w1,w38,w2,w0,w4,w3],[w33,w1,w2,w0,w4,w3],[w1,w6,w2,w0,w4,w3],[w1,w6,w0,w4,w3],[w14,w1,w2,w0,w4,w3],[w31,w1,w0,w4,w3],[w1,w2,w12,w0,w4,w3],[w1,w2,w0,w4,w41,w3],[w37,w1,w2,w0,w4,w3],[w9,w1,w2,w0,w4,w3],[w1,w2,w0,w7,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 80) (nx := s13_x_5) (decHints s13_P 478 [12961371833751339744,795812819534285575,13261934449812771213,15067549080460537344,13092240223167964602,3316258760412941237,13623408166059049217,1282700992477978641,1950535494940025309,13824557582086183917,72105003682144505,13595359482440596494,68117405735087052,17754012239344313824,1007763988112605296,1220776768997033743,16293462767151670818,30748036430955008,1093265444353126642,153368816068730925,3409839891013443616,14105709533940135251,1010265523870558473,17503786345134239378,2751463123855730945,3454808532759619375,692992561430536200,13987917736540400686,12723495910729970406,16208490426918484154,2178464385602924831,17370448985970512927,79709173052165282,16260834753809197569,210194712070856608,1009105388495164145,12758242414374629153,13596669502413669372,4539941496122634524,16662013574520113585,1573852076301141169,213772683389638431,3695138465306966031,15280111879784055359,5572065669302927171,4554093544054276127,4116151466760294903,102]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
theorem s13_n_6 : 15 = s13_d_6.length := rfl
def s13_d_7 : List (List Nat) := [[w1,w2,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 15) (nx := s13_x_6) (decHints s13_P 36 [193795560381149487,12721829680211603579,12514164634709462457,33400935595003]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 9870352142957185274
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,3,4,11],[0,2,8,9,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,2048]
def s14_QM : List Nat := [1,4,256,512,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 31 4 5 32 33825 1048575 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 770127287490185904
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(0,2,3)]),(0,[(3,0,2),(1,1,3)]),(1,[]),(0,[]),(1,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(0,[(3,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,5,7,9],[0,1,3,6,8,10,12,13,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,32,128,512]
def s15_QM : List Nat := [1,2,8,64,256,1024,4096,8192,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 12 12 511 4 9 512 134480385 68719476735 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[3,2,20,5,9,10,12,13,14,15,16,17,18,19,0,1],[4,6,7,8,11,21,22,23]]
def s15_d_3 : List (List Nat) := [[w1,w2,w0,w156],[w174,w1,w2,w0],[w1,w2,w154,w4],[w189,w1,w2,w4],[w2,w0,w93,w4],[w110,w2,w0,w4],[w277,w2,w0,w4],[w142,w2,w0,w4],[w37,w9,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [19259]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 9 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w22,w1,w2,w0,w4],[w1,w2,w0,w45,w4],[w21,w1,w2,w0,w4],[w49,w1,w2,w0,w4],[w70,w1,w2,w0,w4],[w1,w2,w0,w4,w85],[w227,w1,w2,w0,w4],[w35,w1,w2,w0,w4],[w1,w2,w12,w0,w4],[w1,w2,w0,w4,w41],[w37,w1,w2,w0,w4],[w9,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 9) (nx := s15_x_3) (decHints s15_P 42 [555825218488326913,13366777156890832913,1301558069632764841,32]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 12 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 12) (nx := s15_x_4) (decHints s15_P 23 [12803938904591884544,14680515564319878658]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 9852337469565601978
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,3,4,11],[0,6,8,9,13])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,2048]
def s16_QM : List Nat := [1,64,256,512,8192]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 31 4 5 32 33825 1048575 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 12172289627275438316
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[2,5,11],[0,1,4,9,10])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,32,2048]
def s17_QM : List Nat := [1,2,16,512,1024]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 31 3 5 32 1057 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 1148998387256922098
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s18_B s7_B s7_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[1,4,7,8],[0,3,12,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,16,128,256]
def s18_QM : List Nat := [1,8,4096,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 15 4 4 16 4369 65535 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [2784]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 9763952978238146432
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s19_B s1_B s1_L (by decide +kernel)
def s19_Z : List SliceD := [(18374966859414961920,4,[2,0,1],true)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[7,9,10],[1,2,3,5,6,11,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [128,512,1024]
def s19_QM : List Nat := [2,4,8,32,64,2048,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 255 3 8 256 65793 16777215 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [1248]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 789249383839562274
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (12297641735351828480,4,[2,3,1],true) := mkSlice (w := 17) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (11574427654092267680,4,[3,4,1],true) := mkSlice (w := 5) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (1229782938247303441,4,[2,4,3],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (9838263505978427528,4,[3,2,4],false) := mkSlice (w := 3) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (3689348814741910323,6,[0,2,4,3],false) := mkSlice (w := 0) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (6148914691236517205,6,[2,1,4,3],false) := mkSlice (w := 0) s20_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SliceProp true s20_R s20_T (71777214294589695,4,[4,2,0,1],false) := mkSlice (w := 0) s20_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_12 : SliceProp true s20_R s20_T (1085102592571150095,4,[0,3,4,1],false) := mkSlice (w := 0) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_13 : SliceProp true s20_R s20_T (1085086035472220160,3,[1,3,0],true) := mkSlice (w := 16) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_14 : SliceProp true s20_R s20_T (281470681808895,4,[3,0,2,1],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_15 : SliceProp true s20_R s20_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_16 : SliceProp true s20_R s20_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_17 : SliceProp true s20_R s20_T (12297829382473034410,5,[2,4,3,1],true) := mkSlice (w := 1) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(3472328296227680304,4,[0,3,4],false),(12297641735351828480,4,[2,3,1],true),(11574427654092267680,4,[3,4,1],true),(3674993371882992384,3,[0,2,4],false),(1229782938247303441,4,[2,4,3],false),(9838263505978427528,4,[3,2,4],false),(14757170082422194176,4,[0,2,3],false),(3689348814741910323,6,[0,2,4,3],false),(6148914691236517205,6,[2,1,4,3],false),(14757395258967641292,6,[0,2,3,4],false),(4919131752989213764,4,[2,3,4],false),(71777214294589695,4,[4,2,0,1],false),(1085102592571150095,4,[0,3,4,1],false),(1085086035472220160,3,[1,3,0],true),(281470681808895,4,[3,0,2,1],false),(14699973487531969536,3,[0,2,4],false),(17361641481138401520,5,[0,1,3,4],false),(12297829382473034410,5,[2,4,3,1],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_17
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,1,2),(3,0,3)]),(2,[(1,0,2),(3,1,3)]),(2,[(3,0,2)]),(1,[(3,1,2)]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[(1,1,2)]),(7,[(3,2,3)]),(2,[(1,0,2)]),(7,[(0,1,3)]),(8,[(1,1,3)]),(9,[(3,1,2),(2,3,4)]),(10,[]),(9,[(0,1,3)]),(11,[]),(7,[(0,1,3),(1,0,4)]),(7,[(0,1,2),(1,0,4)]),(8,[(2,1,3)]),(9,[(3,1,2)]),(12,[]),(13,[]),(2,[]),(1,[]),(8,[]),(8,[(3,0,3),(2,2,4)]),(0,[(2,0,2)]),(2,[(3,1,2)]),(14,[]),(8,[(1,2,3),(0,0,4)]),(6,[(2,0,1)]),(8,[(0,0,3)]),(7,[(3,0,3)]),(7,[(1,0,2)]),(7,[(3,0,2)]),(8,[(0,0,3),(1,1,3)]),(9,[(0,1,2)]),(8,[(2,0,3),(1,1,3)]),(7,[(0,2,3)]),(9,[(0,1,2),(2,0,4)]),(7,[(0,1,3),(2,0,4)]),(9,[(0,1,3),(0,1,2)]),(8,[(2,2,3)]),(9,[(1,1,2)]),(9,[(2,1,2)]),(8,[(3,0,3)]),(1,[(1,0,2)]),(15,[]),(1,[(3,0,2)]),(8,[(0,2,3),(2,0,4)]),(9,[(1,0,1)]),(16,[]),(17,[]),(7,[]),(9,[]),(7,[(1,0,1)]),(8,[(2,0,3)]),(8,[(0,0,2)]),(8,[(0,2,3)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,5,11,12,13,14,15,16,20,21,22,23,25,27],[0,3,4,6,7,8,10,18,19,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,32,2048,4096,8192,16384,32768,65536,1048576,2097152,4194304,8388608,33554432,134217728]
def s20_QM : List Nat := [1,8,16,64,128,256,1024,262144,524288,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 61 61 32767 14 15 32768 (ofL [35185445863425,35185445863425,35185445863425,32769]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,25,5,7,17,8,24,22,30,23,26,4,3,20,13,55],[56,6,15,33,38,65,69,78,19,40,60,63,64,66,67,68],[71,76,77,79,80,82,83,9,44,58,70,73,74,75,81,95],[107,11,53,61,72,85,97,103,114,1,10,12,21,54,59,62],[84,88,89,91,92,93,96,99,100,101,102,104,106,110,112,113],[115,116,126,127,129,130,133,141,16,18,32,49,86,87,90,94],[98,105,109,111,117,118,119,120,123,125,128,134,135,136,2,14],[27,28,39,42,45,46,48,52,108,121,122,124,131,132,142,143],[148,149,29,31,34,35,36,37,41,43,47,50,51,57,137,138],[139,140,144,145,146,147,150,151,152,153,154,155]]
def s20_d_4 : List (List Nat) := [[w76,w1,w12,w4,w3],[w238,w151,w0,w4,w3],[w1,w151,w13,w4,w3],[w178,w0,w66,w4,w27],[w9,w76,w1,w4,w3],[w76,w0,w58,w4,w3],[w50,w76,w0,w4,w3],[w24,w76,w1,w0,w4],[w14,w24,w1,w12,w13],[w0,w72,w58,w4,w3],[w50,w0,w72,w4,w3],[w0,w72,w315,w4,w3],[w236,w0,w72,w4,w3],[w1,w0,w72,w4,w69],[w24,w1,w0,w72,w4],[w1,w62,w307,w4,w3],[w14,w179,w62,w4,w3],[w1,w2,w13,w202,w4],[w1,w2,w62,w66,w4],[w50,w2,w4,w210,w3],[w0,w58,w4,w163,w3],[w175,w61,w1,w0,w3],[w61,w1,w0,w163,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 7 [3108436208180944]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 23 = s20_d_4.length := rfl
def s20_d_5_0 : List (List Nat) := [[w262,w1,w0,w4,w3],[w1,w0,w4,w327,w3],[w89,w1,w0,w4,w27,w3],[w1,w12,w13,w4,w27,w3],[w34,w1,w12,w4,w27,w3],[w1,w0,w4,w27,w130,w3],[w1,w0,w4,w84,w27,w3],[w1,w151,w0,w4,w3],[w1,w0,w66,w4,w27,w3],[w1,w0,w66,w4,w27],[w9,w1,w13,w4,w27,w3],[w13,w0,w58,w4,w27,w3],[w50,w13,w0,w4,w27,w3],[w76,w1,w13,w0,w4,w3],[w76,w1,w0,w4,w3],[w24,w1,w13,w0,w4,w27],[w26,w1,w0,w4,w27,w3],[w229,w1,w0,w4,w3],[w1,w91,w0,w4,w27,w3],[w14,w0,w93,w4,w3],[w14,w89,w1,w0,w4,w3],[w14,w1,w12,w13,w4,w3],[w14,w24,w1,w12,w0,w3],[w14,w1,w0,w4,w84,w3],[w14,w37,w1,w0,w7,w3],[w1,w13,w0,w72,w4,w3],[w1,w0,w72,w4,w3],[w14,w13,w0,w58,w4,w3],[w14,w0,w58,w4,w3],[w14,w50,w13,w0,w4,w3],[w14,w1,w13,w0,w4,w69],[w14,w24,w1,w13,w0,w4],[w97,w14,w24,w1,w0,w4],[w14,w26,w1,w0,w4,w3],[w14,w1,w62,w0,w4,w3],[w14,w1,w62,w4,w3],[w14,w1,w152,w0,w4,w3],[w14,w122,w0,w4,w3],[w14,w1,w91,w0,w4,w3],[w138,w0,w93,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_0 : LevelN true s20_T 5 s20_d_5_0 := levelStep_fast (nl := 23) (nx := s20_x_4) (decHints s20_P 139 [12928456902425190912,10163723592900760886,2161996168244830412,17599817124257205280,12910751108758765635,17654126292205286343,16549476510011878865,2247828705291719872,795730591859597822,15695146941925759931,15794895474446684704,12804525514458252251,7791837790747081649,2860667437349647074,40587354546]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_1 : List (List Nat) := [[w182,w1,w2,w4,w3],[w1,w2,w12,w4,w130,w3],[w24,w1,w2,w12,w13,w4],[w1,w2,w0,w202,w4,w3],[w1,w2,w0,w4,w331,w3],[w9,w1,w2,w4,w84,w3],[w1,w2,w0,w66,w4,w69],[w178,w2,w0,w66,w4],[w1,w2,w13,w4,w210,w3],[w50,w9,w2,w13,w4,w3],[w9,w1,w13,w159,w4,w3],[w9,w1,w2,w13,w4,w69],[w24,w9,w1,w2,w13,w4],[w9,w1,w2,w62,w4,w3],[w137,w0,w58,w4,w3],[w2,w0,w58,w4,w131,w3],[w61,w2,w0,w58,w4,w3],[w50,w2,w0,w4,w131,w3],[w50,w61,w2,w0,w4,w3],[w61,w1,w0,w159,w4,w3],[w175,w1,w13,w0,w4,w3],[w1,w13,w0,w4,w163,w3],[w137,w61,w1,w0,w4,w3],[w24,w233,w1,w2,w0,w4],[w97,w24,w121,w2,w0,w4],[w1,w0,w4,w23,w25,w3],[w26,w1,w0,w4,w23,w3],[w16,w26,w1,w0,w4,w3],[w26,w24,w1,w2,w0,w4],[w234,w1,w2,w0,w4],[w179,w2,w62,w4,w3],[w241,w1,w62,w4,w3],[w24,w1,w2,w152,w0,w4],[w122,w2,w91,w0,w4,w3],[w121,w2,w0,w203,w4,w3],[w121,w2,w91,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_1 : LevelN true s20_T 5 s20_d_5_1 := levelStep_fast (nl := 23) (nx := s20_x_4) (decHints s20_P 97 [13892226181803761890,14285167764222244360,2695909075970006041,12931232073267349697,7744808962496345981,12405080513524531846,8073758229030660925,14924779102989787665,9295683747718361591,8]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5 : List (List Nat) := (s20_d_5_0 ++ s20_d_5_1)
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := (LevelN_append s20_l_5_0 s20_l_5_1)
def s20_x_5 := toC16 s20_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_5 : 76 = s20_d_5.length := by decide +kernel
def s20_d_6_0 : List (List Nat) := [[w1,w2,w0,w156,w4,w3],[w174,w1,w2,w0,w4,w3],[w1,w2,w0,w4,w328,w3],[w1,w146,w2,w0,w4,w3],[w14,w49,w1,w0,w4,w3],[w14,w1,w0,w4,w85,w3],[w14,w35,w1,w0,w4,w3],[w14,w1,w0,w4,w3,w167],[w1,w2,w0,w320,w4,w3],[w231,w1,w2,w0,w4,w3],[w1,w2,w0,w4,w329,w3],[w274,w1,w2,w0,w4,w3],[w14,w143,w1,w0,w4,w3],[w1,w12,w0,w4,w27,w3],[w1,w0,w4,w27,w41,w3],[w37,w1,w0,w4,w27,w3],[w9,w1,w0,w4,w27,w3],[w1,w13,w0,w4,w27,w3],[w34,w1,w0,w4,w27,w3],[w1,w0,w7,w4,w27,w3],[w24,w1,w0,w4,w27,w3],[w14,w1,w12,w0,w4,w3],[w14,w37,w1,w0,w4,w3],[w14,w1,w13,w0,w4,w3],[w97,w14,w1,w0,w4,w3],[w14,w1,w0,w7,w4,w3],[w14,w1,w0,w4,w3,w69],[w73,w14,w1,w0,w4,w3],[w14,w24,w1,w0,w4,w3],[w2,w12,w0,w93,w4,w3],[w2,w0,w93,w4,w3],[w110,w2,w12,w0,w4,w3],[w1,w12,w0,w316,w4,w3],[w138,w1,w12,w0,w4,w3],[w37,w1,w2,w12,w4,w3],[w37,w1,w2,w0,w4,w3],[w1,w2,w82,w0,w4,w3],[w89,w1,w2,w0,w4,w3],[w1,w2,w12,w4,w41,w3],[w1,w2,w12,w13,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_0 : LevelN true s20_T 6 s20_d_6_0 := levelStep_fast (nl := 76) (nx := s20_x_5) (decHints s20_P 849 [1264257025147330817,13697100351868560128,6980893896444090336,16239526167443284814,4836324928410215175,136038213557948772,1011904605901242915,2585542150597588194,16369234116999372978,2164917722099593218,230441010049846066,3110637207636882179,5923152571575362867,16592443019919113749,1433884315629030932,3882417760848979502,18545496471528162,4518500295979701222,16191357797809521123,4844540261373686194,2450175162629368911,3459802498729621936,2328972602671902240,4347418612907260723,12911870847223068479,1031329541899161091,13911356405774797744,4255122342478024197,16519806332474019011,208674233074405842,2368958494315824398,6127917777158352962,558520275348508896,1018347063143121381,4492551744118268131,1009058302890085970,12982642163544097988,276219311702088498,3684628441955221536,2428092163679978027,157365342038577154,3130272286157833550,4994968834159063855,17874511003924825122,2472488338159952016,17654125981047533060,806904378849946528,2453981121427211275,5551672742009954901,1031892765144452875,795786232609170722,16572680428893617408,12876412761539740960,13549963646751146018,17528930101793624306,11981279554436134113,16388149637574366310,4676687028013644225,4572397479734758735,10884709819566460488,2163825928574809145,308902174169601364,5097247128068292660,504968209546364011,2162262184362414686,4701760083582914050,1027669552026199201,2320209303918167159,5148688340321634065,3390967393932140638,69526412609876337,8071032688841698332,226020357732113]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_1 : List (List Nat) := [[w34,w1,w2,w12,w4,w3],[w24,w1,w2,w12,w0,w4,w3],[w1,w2,w0,w7,w4,w41,w3],[w73,w1,w2,w0,w4,w41,w3],[w1,w2,w0,w4,w130,w3],[w1,w2,w12,w0,w4,w3],[w230,w1,w2,w0,w4,w3],[w1,w2,w0,w4,w84,w3],[w37,w9,w1,w2,w4,w3],[w37,w1,w2,w0,w7,w4,w3],[w1,w2,w0,w4,w334],[w1,w2,w0,w66,w4,w3],[w1,w2,w0,w66,w4],[w9,w1,w2,w13,w4,w3],[w9,w1,w2,w0,w4,w3,w69],[w24,w9,w1,w2,w0,w4,w3],[w2,w13,w0,w58,w4,w3],[w2,w0,w58,w4,w3],[w50,w2,w13,w0,w4,w3],[w1,w13,w0,w159,w4,w3],[w137,w1,w13,w0,w4,w3],[w1,w2,w13,w0,w4,w131,w3],[w1,w2,w0,w4,w131,w3],[w61,w1,w2,w13,w0,w4,w3],[w61,w1,w2,w0,w4,w3],[w1,w2,w13,w0,w4,w69],[w24,w1,w2,w13,w0,w4],[w1,w2,w0,w322,w4,w3],[w232,w1,w2,w0,w4,w3],[w1,w2,w13,w0,w4,w3],[w1,w2,w0,w4,w323,w3],[w1,w2,w0,w319,w4,w3],[w97,w24,w1,w2,w0,w4],[w1,w2,w0,w4,w325,w3],[w1,w2,w71,w0,w4,w3],[w1,w0,w7,w4,w23,w3],[w16,w1,w0,w7,w4,w3],[w1,w2,w0,w7,w4,w25,w3],[w26,w1,w2,w0,w7,w4,w3],[w26,w1,w2,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_1 : LevelN true s20_T 6 s20_d_6_1 := levelStep_fast (nl := 76) (nx := s20_x_5) (decHints s20_P 723 [12330458175022665952,15857772557779407072,4551179068066020389,252448059762814729,16586230904579362622,16144916344393964098,1013908532067111232,2483489050776963746,217596907807710761,207729637668757395,9253566935862799,16239429197564882722,9432347522696035845,1246055341188310554,15272241102930170340,5214404074706700006,6921487752465801233,16166812190664712735,6706515288066621984,3409059170252615711,17859929462032306770,8797527341048387409,1217784862953403935,16388865002844983526,8896782476536569446,8180950553417135979,1257101839723100719,12966843506171807894,3387541509330459455,17655614134177284848,8133769161974277603,10882785182153142367,5827781119745093768,8093534753898231952,3666512949536651079,16285298969031421984,3386989633053200000,1479279452137435897,16433636140875202721,10484631106031206673,16808593072817000929,6369797311612662256,1263286633650718853,18218336207674240136,6133340726075724865,1017881788061455840,1031327482865652448,8071614095006126304,1041424557733318880,4985556140606492704,17384705206149973764,24174901514567940,2368996903693120785,3747107129970786574,16794275816544289248,2182028593750061890,12988914886242554885,5828314391472522928,17507777667469352741,1026876833376313156,4825538142084866304,2449053508]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_2 : List (List Nat) := [[w24,w1,w2,w0,w7,w4],[w24,w1,w2,w0,w4,w3],[w1,w2,w0,w7,w4,w69],[w1,w2,w62,w0,w4,w3],[w1,w2,w62,w4,w3],[w245,w1,w2,w4,w3],[w1,w2,w152,w0,w4,w3],[w1,w2,w0,w7,w4,w3],[w73,w24,w1,w2,w0,w4],[w24,w122,w2,w0,w4,w3],[w122,w2,w0,w4,w3],[w24,w121,w2,w0,w4,w3],[w24,w1,w2,w0,w203,w4,w3],[w24,w1,w2,w91,w0,w4,w3],[w1,w2,w91,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_2 : LevelN true s20_T 6 s20_d_6_2 := levelStep_fast (nl := 76) (nx := s20_x_5) (decHints s20_P 254 [16232259429345399010,1301944921232548130,4797475055416252450,1905833131193221601,5556969358227746862,2148822913560748117,5930974981466967966,11393493698040500014,1432238141570289632,1441228141479604350,5981309934491485214,1018113065131115534,2427986526004711953,4568389630220701998,16216936150988824848,3329619396172603423,2590154669591238630,17731385191318061282,2315958787183682067,10097686297672384834,8226125161229855759,9]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6 : List (List Nat) := (s20_d_6_0 ++ (s20_d_6_1 ++ s20_d_6_2))
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := (LevelN_append s20_l_6_0 (LevelN_append s20_l_6_1 s20_l_6_2))
def s20_x_6 := toC16 s20_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_6 : 95 = s20_d_6.length := by decide +kernel
def s20_d_7 : List (List Nat) := [[w1,w2,w0,w45,w4,w3],[w49,w1,w2,w0,w4,w3],[w1,w2,w0,w4,w85,w3],[w35,w1,w2,w0,w4,w3],[w1,w2,w0,w4,w3,w167],[w143,w1,w2,w0,w4,w3],[w1,w0,w4,w27,w3],[w14,w1,w0,w4,w3],[w1,w2,w12,w0,w4,w3],[w1,w2,w0,w4,w41,w3],[w37,w1,w2,w0,w4,w3],[w9,w1,w2,w0,w4,w3],[w1,w2,w13,w0,w4,w3],[w1,w2,w0,w4,w3,w341],[w97,w1,w2,w0,w4,w3],[w34,w1,w2,w0,w4,w3],[w1,w2,w0,w7,w4,w3],[w1,w2,w0,w4,w3,w69],[w73,w1,w2,w0,w4,w3],[w24,w1,w2,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 95) (nx := s20_x_6) (decHints s20_P 805 [15743877649017880490,17442193563216575143,6570326668236139040,10177602857659003487,1564350233989673185,1013521991461023774,1023126831102943516,16861756351434646443,12602952140334521877,1491568980136164890,7974152696406872078,16374065913534521569,6789424166234840674,16598917124613071692,7935275343213891599,1615051629199779299,1722114694797525758,3329201616408754974,6592262895582819131,11262178149738597182,5430090228530756949,4335607632338365214,1084171980500585515,1108151792328289541,9291822574137292295,10045476772110109579,11599506480944605366,6921754952065810523,701083925396586742,15496441081296957595,15546696828133142939,11046783872872183396,18365728758624579343,2314618008325710016,13972038950775579382,2255582148501180110,954641563057065569,10875189000837951174,4582732287325646342,2262891081159298426,5404854307309103506,2191052972636631782,16175889787507569439,17605120828285940474,11743469256209404001,7018316496232313615,6995794546186718998,5468478279980635392,17358369333903024183,17580882025988968913,8135439298642935087,9682987030764023055,16575214858144936433,1613380494496714753,1422602154004131630,16218853009943236622,15052487908162348272,17573435941218373210,4543569347029296817,13837844316004937729,13263524755984571912,18091426032207467807,13108621854056845819,18356308908380063838,1368735596475140917,7346883251832455909,1015580975175619688,17874246300939043320,12561154392812675521,8499103326297780777,4967916727944971761,135489785127302113,5697517457592344907,10584973108429585941,17413192489633091615,12523771537582846389,7525056882568979720,6123804231708639071,16222489353129825554,1308030863298340130,1261562470199136081,100469944121592607]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_x_7 := toC16 s20_d_7
theorem s20_n_7 : 20 = s20_d_7.length := rfl
def s20_d_8 : List (List Nat) := [[w1,w2,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 20) (nx := s20_x_7) (decHints s20_P 42 [11821853202391456587,13093286600205519372,13093306293068019124,15696680550103561652,705038431369220560]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)

def s21_T : Nat := 11023291240018516218
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (3689348814741910323,3,[2,0,3],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false),(17361641481138401520,4,[3,0,1],true),(3689348814741910323,3,[2,0,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(3,0,2)]),(2,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,6,11,12],[0,2,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,64,2048,4096]
def s21_QM : List Nat := [1,4,256,512,1024,8192,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 4 4 127 4 7 128 2113665 268435455 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[1,0,2,3,4,5,6]]
def s21_d_3 : List (List Nat) := [[w1,w2,w149,w0],[w1,w2,w297,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 2 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w1,w2,w53,w0,w4],[w111,w1,w2,w0,w4],[w49,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 2) (nx := s21_x_3) (decHints s21_P 8 [570445844]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 3 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 3) (nx := s21_x_4) (decHints s21_P 13 [16221404975373235523,7]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 12948046500200494
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,2,5],[0,4,7,9,10,13])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,32]
def s22_QM : List Nat := [1,16,128,512,1024,8192]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 63 3 6 64 4161 262143 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 4385447053763558620
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (17361641481138401520,4,[1,3,0],true) := mkSlice (w := 4) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[1,3,0],true)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,2),(2,1,3)]),(1,[]),(0,[]),(0,[(0,0,2)]),(2,[]),(0,[(2,0,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,4,6,7,10,13],[0,5,8,9,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,16,64,128,1024,8192]
def s23_QM : List Nat := [1,32,256,512,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 6 6 31 6 5 32 34636833 1073741823 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[2,1,4,6,0,3,5,7,8,9]]
def s23_d_3 : List (List Nat) := [[w1,w2,w199,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [4]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w1,w6,w2,w0,w4],[w1,w2,w0,w4,w27],[w14,w1,w2,w0,w4],[w31,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 1) (nx := s23_x_3) (decHints s23_P 12 [1525251314945]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 4 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 4) (nx := s23_x_4) (decHints s23_P 18 [3594435650513801472,4073863]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 770313104955323312
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (18374966859414961920,6,[4,2,1,0],true) := mkSlice (w := 8) s24_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (12249977906276641280,4,[2,4,1],true) := mkSlice (w := 9) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (1080880403494997760,3,[1,4,0],true) := mkSlice (w := 8) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s24_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (6148914691236517205,4,[2,3,4,1],false) := mkSlice (w := 0) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (281470681808895,4,[2,0,3,1],false) := mkSlice (w := 0) s24_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_11 : SliceProp true s24_R s24_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_12 : SliceProp true s24_R s24_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_13 : SliceProp true s24_R s24_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s24_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_14 : SliceProp true s24_R s24_T (1085102592571150095,4,[3,0,4,1],false) := mkSlice (w := 0) s24_B s9_B s9_L (by decide +kernel)
def s24_Z : List SliceD := [(3689292520605548544,4,[0,2,3],false),(14699973487531969536,4,[0,2,4],false),(18374966859414961920,6,[4,2,1,0],true),(12249977906276641280,4,[2,4,1],true),(1080880403494997760,3,[1,4,0],true),(18446462603027742720,6,[0,1,2,3],false),(2459565876494606882,4,[2,3,4],false),(9838263505978427528,4,[2,3,4],false),(6148914691236517205,4,[2,3,4,1],false),(281470681808895,4,[2,0,3,1],false),(12297829382473034410,6,[1,2,3,4],false),(14757170082422194176,4,[0,2,3],false),(1229782938247303441,3,[2,3,4],false),(3689348814741910323,5,[0,2,3,4],false),(1085102592571150095,4,[3,0,4,1],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_14
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(1,1,3)]),(1,[(0,0,2),(0,0,1)]),(0,[(3,0,2)]),(2,[(0,0,3),(0,1,3),(1,0,2)]),(2,[(1,0,2),(0,1,3),(2,4,5)]),(2,[(3,1,3),(3,0,3),(1,0,2)]),(1,[]),(0,[]),(3,[]),(4,[]),(5,[(3,2,3),(2,2,3)]),(6,[]),(6,[(0,1,2)]),(7,[]),(7,[(0,1,2)]),(0,[(2,0,1)]),(8,[]),(0,[(0,0,2)]),(9,[]),(0,[(1,0,1)]),(10,[(3,1,3)]),(2,[(1,0,1),(0,3,4)]),(2,[(0,1,3),(1,0,2)]),(2,[(0,1,3),(3,0,2)]),(2,[(3,1,3),(1,0,2)]),(2,[(3,1,3),(3,0,2)]),(2,[(0,0,3),(2,2,4)]),(5,[(1,0,2),(0,3,4)]),(5,[(1,2,3)]),(5,[(2,2,3)]),(11,[]),(2,[(1,0,1)]),(2,[(3,0,2)]),(5,[(3,2,3)]),(2,[(2,0,1),(2,2,4)]),(5,[(1,1,3),(2,0,3)]),(12,[]),(5,[(1,2,3),(0,0,4)]),(7,[(2,1,2)]),(2,[(0,0,3),(1,0,2)]),(2,[(3,0,3),(1,0,2)]),(5,[(3,0,3)]),(5,[(1,2,3),(3,0,4)]),(5,[(0,0,2)]),(5,[(3,0,2)]),(5,[(1,0,2)]),(5,[(2,0,2)]),(10,[(0,1,3)]),(10,[(1,1,3)]),(5,[]),(5,[(0,2,3)]),(2,[(2,0,1)]),(5,[(2,0,3)]),(10,[]),(13,[]),(2,[]),(2,[(0,2,3)]),(14,[]),(2,[(0,1,3)]),(2,[(3,1,3)]),(5,[(0,0,3)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[4,7,8,9,12,13,15,20,21,23,25,27],[0,1,6,10,11,14,16,17,19,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,128,256,512,4096,8192,32768,1048576,2097152,8388608,33554432,134217728]
def s24_QM : List Nat := [1,2,64,1024,2048,16384,65536,131072,524288,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 61 61 65535 12 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[7,9,6,13,8,18,11,16,30,14,49,53,55,12,31,33],[51,32,46,21,43,50,62,66,2,20,47,54,63,74,64,65],[15,28,61,67,71,73,76,38,68,72,78,80,81,82,84,85],[87,90,92,93,94,96,97,130,26,34,36,75,79,89,91,95],[108,110,131,138,147,29,69,70,77,86,88,98,99,100,101,102],[103,104,113,118,139,157,37,40,45,83,105,106,107,109,111,115],[116,117,120,122,124,125,126,134,137,140,141,142,143,148,164,0],[19,48,52,58,59,112,114,119,121,123,127,128,129,133,135,144],[145,146,149,150,151,152,153,154,156,158,160,161,162,163,165,167],[168,169,170,177,27,35,39,56,60,132,136,155,159,166,171,172],[173,174,175,176,179,180,181,183,184,189,190,1,3,4,5,10],[17,22,23,24,25,41,42,44,57,178,182,185,186,187,188,191],[192,193,194,195,196,197,198,199,200]]
def s24_d_3 : List (List Nat) := [[w57,w0,w4,w164],[w22,w2,w107,w7],[w188,w57,w0,w4],[w98,w2,w92,w7],[w36,w0,w4,w164],[w36,w2,w107,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 3 [18237355071]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 6 = s24_d_3.length := rfl
def s24_d_4_0 : List (List Nat) := [[w1,w0,w7,w4,w164],[w77,w57,w0,w7,w4],[w90,w1,w0,w7,w23],[w16,w90,w1,w0,w7],[w90,w1,w2,w7,w25],[w22,w2,w107,w4,w3],[w78,w22,w2,w0,w7],[w22,w57,w0,w4,w23],[w188,w1,w0,w7,w4],[w272,w1,w0,w7,w4],[w16,w1,w0,w4,w162],[w56,w21,w0,w4,w23],[w9,w65,w1,w0,w7],[w177,w1,w2,w0,w7],[w1,w2,w0,w107,w7],[w31,w1,w0,w7,w209],[w276,w2,w0,w7,w4],[w16,w1,w0,w92,w7],[w1,w2,w82,w92,w7],[w75,w1,w2,w92,w7],[w98,w31,w2,w0,w7],[w31,w36,w2,w0,w7],[w253,w1,w2,w0,w7],[w9,w1,w147,w0,w7],[w9,w1,w79,w0,w7],[w26,w9,w1,w23,w3],[w16,w26,w9,w1,w3],[w9,w186,w1,w0,w7],[w9,w1,w2,w157,w7],[w9,w57,w1,w0,w23],[w56,w9,w1,w0,w23],[w9,w1,w2,w83,w7],[w9,w1,w7,w23,w25],[w26,w9,w1,w7,w23],[w16,w246,w1,w0,w7],[w16,w243,w1,w0,w7],[w16,w9,w1,w7,w25],[w16,w26,w9,w1,w7],[w9,w36,w2,w0,w7],[w9,w36,w2,w7,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4_0 : LevelN true s24_T 4 s24_d_4_0 := levelStep_fast (nl := 6) (nx := s24_x_3) (decHints s24_P 23 [14824648981259975804,196812523374909425,39326853512212]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_1 : List (List Nat) := [[w9,w141,w2,w7,w25],[w36,w0,w4,w23,w3],[w36,w0,w7,w4,w23],[w1,w198,w0,w7,w206],[w16,w239,w0,w7,w4],[w16,w244,w1,w0,w7],[w16,w1,w0,w7,w332],[w16,w36,w0,w7,w4],[w36,w302,w0,w7,w4],[w260,w36,w0,w7,w4],[w263,w36,w2,w0,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4_1 : LevelN true s24_T 4 s24_d_4_1 := levelStep_fast (nl := 6) (nx := s24_x_3) (decHints s24_P 9 [989874602163483318]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4 : List (List Nat) := (s24_d_4_0 ++ s24_d_4_1)
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := (LevelN_append s24_l_4_0 s24_l_4_1)
def s24_x_4 := toC16 s24_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_4 : 51 = s24_d_4.length := by decide +kernel
def s24_d_5_0 : List (List Nat) := [[w51,w2,w0,w128,w4,w3],[w21,w51,w2,w0,w7,w4],[w9,w51,w1,w2,w0,w7],[w51,w57,w2,w0,w7,w4],[w22,w2,w0,w155,w4,w3],[w21,w77,w0,w4,w3],[w119,w1,w148,w0,w4,w3],[w77,w119,w1,w0,w4,w3],[w77,w70,w0,w4,w3],[w77,w1,w0,w7,w4],[w90,w1,w2,w0,w7,w3],[w90,w1,w2,w0,w7],[w268,w1,w2,w0,w4,w3],[w22,w2,w0,w94,w4,w3],[w78,w22,w2,w0,w4,w3],[w22,w52,w2,w0,w7,w4],[w1,w2,w0,w4,w208,w3],[w22,w1,w2,w4,w25,w3],[w1,w2,w0,w7,w4,w208],[w22,w57,w2,w0,w7,w4],[w22,w1,w0,w7,w4,w23],[w16,w22,w1,w0,w7,w4],[w22,w1,w2,w7,w4,w25],[w9,w1,w2,w0,w128,w3],[w1,w2,w0,w311,w4,w3],[w235,w1,w2,w0,w4,w3],[w21,w9,w1,w2,w0,w7],[w1,w2,w0,w4,w162,w3],[w21,w1,w2,w4,w25,w3],[w26,w21,w1,w2,w4,w3],[w1,w2,w0,w7,w4,w162],[w226,w1,w2,w0,w7,w4],[w56,w21,w2,w0,w7,w4],[w21,w1,w0,w7,w4,w23],[w16,w21,w1,w0,w7,w4],[w21,w1,w2,w7,w4,w25],[w26,w21,w1,w2,w7,w4],[w1,w2,w0,w157,w4,w3],[w70,w1,w2,w71,w0,w3],[w1,w105,w0,w94,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_0 : LevelN true s24_T 5 s24_d_5_0 := levelStep_fast (nl := 51) (nx := s24_x_4) (decHints s24_P 120 [8147915291932300323,1229029095801687644,1216108239122855731,16438439769153911729,13060246594023178241,248886276844797118,15892283390792207154,13904441485391174692,4973414644254194720,9799486357510931726,60766633325980]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_1 : List (List Nat) := [[w118,w1,w105,w0,w4,w3],[w78,w1,w105,w0,w4,w3],[w65,w1,w0,w94,w4,w3],[w65,w118,w1,w0,w4,w3],[w65,w78,w1,w0,w4,w3],[w65,w1,w12,w0,w4,w3],[w9,w65,w1,w0,w4,w3],[w65,w1,w0,w7,w4],[w1,w2,w0,w313,w4,w3],[w177,w1,w2,w0,w4,w3],[w1,w2,w0,w94,w7,w4],[w1,w2,w0,w107,w4,w3],[w78,w1,w2,w0,w7],[w1,w2,w0,w314,w4,w3],[w9,w52,w1,w2,w0,w7],[w117,w1,w2,w0,w7],[w259,w1,w0,w4,w3],[w31,w1,w38,w0,w7],[w1,w2,w0,w7,w4,w209],[w9,w1,w2,w0,w106,w3],[w1,w2,w0,w106,w7],[w33,w9,w1,w2,w0,w7],[w1,w2,w0,w7,w4,w324],[w1,w2,w0,w92,w7],[w16,w31,w1,w0,w7],[w31,w1,w2,w82,w0,w7],[w31,w1,w2,w0,w7,w25],[w26,w31,w1,w2,w0,w7],[w75,w31,w1,w2,w0,w7],[w9,w1,w40,w2,w0,w7],[w9,w89,w1,w2,w0,w3],[w98,w2,w0,w4,w3],[w1,w79,w12,w0,w4,w3],[w136,w9,w1,w2,w0,w7],[w180,w9,w1,w2,w0,w7],[w9,w1,w147,w0,w4,w3],[w9,w1,w2,w71,w0,w3],[w75,w9,w1,w2,w0,w7],[w9,w1,w79,w0,w4,w3],[w9,w34,w1,w2,w0,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_1 : LevelN true s24_T 5 s24_d_5_1 := levelStep_fast (nl := 51) (nx := s24_x_4) (decHints s24_P 158 [14830600009745236048,14640079552589983754,2462344136184759043,12403688414661893083,4611985146258653666,156430049271857668,63613490797084704,2171035058501656610,2351150313488982780,1221053854953508932,2242866104655421908,4904843362053398574,347080309327674658,1199392]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_2 : List (List Nat) := [[w9,w1,w0,w7,w23,w3],[w16,w9,w1,w0,w7,w3],[w9,w1,w2,w7,w25,w3],[w26,w9,w1,w2,w7,w3],[w26,w9,w1,w2,w3],[w9,w57,w1,w2,w0,w7],[w56,w9,w1,w2,w0,w7],[w9,w1,w17,w2,w0,w7],[w9,w1,w0,w7,w23],[w16,w9,w1,w2,w0,w7],[w16,w9,w1,w0,w7],[w9,w1,w2,w0,w7,w25],[w9,w1,w2,w7,w25],[w26,w9,w1,w2,w7],[w1,w2,w0,w310,w4,w3],[w50,w1,w2,w0,w7,w4],[w61,w1,w2,w0,w7],[w120,w1,w124,w0,w4,w3],[w264,w1,w2,w0,w4,w3],[w120,w1,w2,w0,w7,w4],[w1,w124,w71,w0,w4,w3],[w1,w79,w71,w0,w4,w3],[w1,w79,w0,w7,w4],[w1,w2,w71,w0,w7],[w56,w1,w0,w4,w23,w3],[w1,w2,w0,w200,w4,w3],[w1,w0,w4,w23,w25,w3],[w26,w1,w0,w4,w23,w3],[w16,w1,w0,w4,w25,w3],[w16,w26,w1,w0,w4,w3],[w36,w2,w0,w7,w4,w3],[w36,w2,w0,w4,w25,w3],[w36,w2,w0,w4,w3],[w141,w2,w0,w4,w25,w3],[w186,w1,w0,w7,w4],[w1,w2,w0,w157,w7,w4],[w57,w1,w0,w4,w23],[w1,w2,w0,w200,w7,w4],[w56,w1,w0,w7,w4,w23],[w56,w1,w0,w4,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_2 : LevelN true s24_T 5 s24_d_5_2 := levelStep_fast (nl := 51) (nx := s24_x_4) (decHints s24_P 163 [1575713505985564416,1111564542706592846,17785251636589279251,16306147129239085616,142936519708852464,3598973403707600913,142374745774603661,64463280618594865,6133345592807841488,1089964792181290275,18434393659566128478,153193755585328049,10025286205577354510,6849585571447543084,577967492760467163,18167408480273558681,10231600]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_3 : List (List Nat) := [[w56,w16,w1,w0,w7,w4],[w1,w2,w0,w83,w7,w4],[w1,w0,w7,w4,w23,w25],[w26,w1,w0,w7,w4,w23],[w1,w2,w0,w201,w7,w4],[w16,w1,w0,w201,w7,w4],[w16,w1,w198,w0,w7,w4],[w16,w1,w0,w7,w206],[w16,w1,w0,w7,w4,w25],[w16,w26,w1,w0,w7,w4],[w98,w1,w2,w0,w7,w4],[w98,w2,w0,w7,w4],[w242,w1,w0,w7,w4],[w36,w1,w2,w0,w7,w4],[w36,w2,w0,w7,w4,w25],[w36,w2,w0,w7,w4],[w141,w2,w0,w7,w4,w25],[w275,w1,w2,w0,w7,w4],[w271,w1,w2,w0,w7,w4],[w1,w147,w0,w7,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_3 : LevelN true s24_T 5 s24_d_5_3 := levelStep_fast (nl := 51) (nx := s24_x_4) (decHints s24_P 93 [9368205589650876377,17489201031445371349,2170842706379731697,197361585334440239,1518088132800552706,17629325356770066466,17921528410083920673,2272960513320492850,13255274547619279345,1038942242]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5 : List (List Nat) := (s24_d_5_0 ++ (s24_d_5_1 ++ (s24_d_5_2 ++ s24_d_5_3)))
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := (LevelN_append s24_l_5_0 (LevelN_append s24_l_5_1 (LevelN_append s24_l_5_2 s24_l_5_3)))
def s24_x_5 := toC16 s24_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_5 : 140 = s24_d_5.length := by decide +kernel
def s24_d_6_0 : List (List Nat) := [[w21,w51,w2,w0,w4,w3],[w51,w70,w2,w0,w4,w3],[w51,w1,w2,w12,w0,w4,w3],[w9,w51,w1,w2,w0,w4,w3],[w51,w1,w2,w0,w7,w4],[w21,w22,w2,w0,w4,w3],[w22,w1,w148,w0,w4,w3],[w1,w148,w0,w4,w3],[w77,w22,w1,w0,w4,w3],[w77,w1,w0,w4,w3],[w267,w1,w2,w0,w4,w3],[w90,w1,w2,w0,w4,w3],[w269,w1,w2,w0,w4,w3],[w119,w22,w1,w2,w0,w4,w3],[w119,w1,w2,w0,w4,w3],[w22,w70,w2,w0,w4,w3],[w22,w52,w2,w0,w4,w3],[w34,w22,w1,w2,w0,w4,w3],[w22,w1,w2,w0,w7,w4,w3],[w22,w1,w2,w0,w7,w4],[w73,w22,w1,w2,w0,w4],[w136,w1,w2,w0,w4,w3],[w21,w1,w2,w0,w128,w4,w3],[w1,w2,w0,w128,w4,w3],[w237,w1,w2,w0,w4,w3],[w21,w1,w2,w0,w155,w4,w3],[w1,w2,w0,w155,w4,w3],[w21,w1,w2,w12,w0,w4,w3],[w21,w9,w1,w2,w0,w4,w3],[w21,w1,w2,w13,w0,w4,w3],[w21,w34,w1,w2,w0,w4,w3],[w21,w1,w2,w0,w7,w4,w3],[w21,w1,w2,w0,w7,w4],[w73,w21,w1,w2,w0,w4],[w57,w1,w2,w0,w4,w3],[w70,w1,w2,w13,w0,w4,w3],[w34,w70,w1,w2,w0,w4,w3],[w52,w1,w105,w0,w4,w3],[w1,w105,w0,w4,w3],[w65,w52,w1,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_0 : LevelN true s24_T 6 s24_d_6_0 := levelStep_fast (nl := 140) (nx := s24_x_5) (decHints s24_P 655 [6663013038286922211,16577246427416159038,5131698259892768306,3991094662750675508,22676398961336860,1020413565482434786,5508204585419546848,3522171371139064039,8205896674718913254,16725842005902364899,16241892725272817186,7053031870358732802,16153966627317810430,7210791597693218322,4971989468859928113,1154347838656951902,3523800758837502276,14082775393515233550,460271455401221576,11191752323540067632,1217210709526319588,8583370384222654788,13972136863673214720,13530012725132856946,15055817264323872761,7155027340288442961,17298574728178123260,13912433235728614592,3250922792527402062,5253925346157141913,2167889484583145537,5135338558978313420,3994994015694442503,2549989446406929476,16664532505583246915,5558142464212536881,8625738770475300695,6008757308535195079,8638170327495679611,15129231706614024117,6336836682218745911,8883018278569725957,5007212190671970321,18003589012632419102,16696481973911001408,1568875429264101702,8134378836814774500,5136089598530810214,3982436012407187742,17807786178559034935,64020040591222577,9359050664508412131,2265314899182936622,8304391275658223477,5439718]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_1 : List (List Nat) := [[w65,w1,w0,w4,w3],[w52,w1,w2,w0,w94,w4,w3],[w1,w2,w0,w94,w4,w3],[w118,w52,w1,w2,w0,w4,w3],[w118,w1,w2,w0,w4,w3],[w78,w52,w1,w2,w0,w4,w3],[w78,w1,w2,w0,w4,w3],[w52,w1,w2,w12,w0,w4,w3],[w9,w52,w1,w2,w0,w4,w3],[w52,w1,w2,w0,w7,w4],[w117,w1,w2,w0,w4,w3],[w1,w38,w0,w160,w4,w3],[w31,w1,w38,w0,w4,w3],[w1,w38,w2,w0,w7,w4],[w1,w2,w0,w106,w4,w3],[w33,w99,w1,w0,w4,w3],[w33,w1,w2,w12,w0,w4,w3],[w33,w9,w1,w2,w0,w4,w3],[w33,w1,w2,w0,w7,w4],[w266,w2,w0,w4,w3],[w1,w2,w0,w92,w4,w3],[w1,w282,w2,w0,w4,w3],[w31,w1,w2,w0,w7],[w1,w40,w2,w12,w0,w4,w3],[w9,w1,w40,w2,w0,w4,w3],[w1,w40,w2,w0,w7,w4],[w110,w1,w2,w12,w0,w4,w3],[w110,w1,w2,w0,w4,w3],[w138,w1,w2,w12,w0,w4,w3],[w9,w1,w2,w12,w0,w3],[w1,w2,w82,w0,w4,w3],[w89,w1,w2,w12,w0,w4,w3],[w89,w1,w2,w0,w4,w3],[w34,w1,w2,w12,w0,w4,w3],[w136,w9,w1,w2,w0,w4,w3],[w270,w1,w2,w0,w4,w3],[w180,w9,w1,w2,w0,w4,w3],[w75,w9,w1,w2,w0,w4,w3],[w75,w1,w2,w0,w4,w3],[w1,w2,w0,w66,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_1 : LevelN true s24_T 6 s24_d_6_1 := levelStep_fast (nl := 140) (nx := s24_x_5) (decHints s24_P 571 [18293006164387966944,2243340035140280338,3203536339743479669,7202134116223902711,6986281693023254070,3599236822090067972,16240877471491626527,4751351351168020484,1599622511778561823,15842342182957677119,5124908139546558479,6985489271181291300,16307780828827428657,6405267878568849488,3834059601112756724,4915087457142473813,5976292175558608483,63725919912715008,2613181799606608098,4540242137649807856,154581576938685708,7953358213768929312,15271743584088553954,7147215233771057376,589798322099872566,4613109057092201284,1009406513199915022,9303909819993850610,16361892118327976478,3423332228777148963,1044836643743086729,16186749131591680290,17719837106341291073,7011828639171017122,9358625216349167976,1045402333521117200,3895966702525817312,1474084942192521827,1087023800417455681,7139069513608401687,1256768445470348129,12683614313147429687,5704570964532375834,14047875391026209010,94083999091332673,2823514173052163152,1284356847014262006,6225397682437060623,7166095299714921787,375268808328035]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_2 : List (List Nat) := [[w9,w34,w1,w2,w0,w4,w3],[w9,w1,w2,w0,w7,w3],[w9,w1,w2,w0,w7],[w50,w1,w2,w13,w0,w4,w3],[w50,w1,w2,w0,w4,w3],[w61,w1,w2,w0,w4,w3],[w34,w1,w2,w13,w0,w4],[w1,w2,w13,w0,w7,w4],[w34,w120,w1,w2,w0,w4,w3],[w120,w1,w2,w0,w4,w3],[w34,w1,w124,w0,w4,w3],[w1,w124,w0,w4,w3],[w34,w1,w79,w0,w4,w3],[w1,w79,w0,w4,w3],[w34,w1,w2,w71,w0,w4,w3],[w1,w2,w71,w0,w4,w3],[w34,w1,w2,w0,w7,w4],[w56,w1,w2,w0,w7,w4,w3],[w56,w1,w2,w0,w4,w3],[w1,w0,w7,w4,w23,w3],[w1,w0,w4,w23,w3],[w16,w1,w0,w7,w4,w3],[w16,w1,w0,w4,w3],[w1,w2,w0,w7,w4,w25,w3],[w1,w2,w0,w4,w25,w3],[w26,w1,w2,w0,w7,w4,w3],[w26,w1,w2,w0,w4,w3],[w57,w1,w2,w0,w7,w4],[w56,w1,w2,w0,w7,w4],[w1,w17,w2,w0,w7,w4],[w1,w0,w7,w4,w23],[w16,w1,w2,w0,w7,w4],[w16,w1,w0,w7,w4],[w1,w2,w82,w0,w7,w4],[w1,w2,w0,w7,w4,w25],[w26,w1,w2,w0,w7,w4],[w75,w1,w2,w0,w7,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_2 : LevelN true s24_T 6 s24_d_6_2 := levelStep_fast (nl := 140) (nx := s24_x_5) (decHints s24_P 850 [3446083373537181701,5404742800631733806,288000873303568654,5711955295365018317,4954791156699056917,1733679221603120369,5031668829002183866,4550939243464050255,11885326313117404962,3899575772059212623,5996269075100282979,3708640966624550839,73480431945003873,14044137753230864,9319390327021192417,1228991100893794574,5717091033106684447,3537283143931654110,6466974828958575443,6126569109607829299,2337336658015835528,3355135977468389406,16163421146060873429,10520090774434414178,4710490271658668768,7327672390720164181,2209875526921765731,13453166149162053467,6846894360820139098,13061658351925874690,3412410553284768757,18245759208398270478,104267882519492415,16808575602635194419,6163266401238996032,6163280746151015519,215665780556964320,18259068485008000482,17777244805136711766,7070089435769996547,17502873677474762494,6130513269095789622,17807514143906250817,3906369578086002502,4269483164748299067,6863490246058762558,3576127846588970485,4683765627954083443,1247744851733212436,9723683844990849093,16432865137846993941,7274602393150788944,4719183006862955845,18045808228864200014,522263595338230198,144413701300150964,10506900400829900930,3001360459382086045,8427046743698765182,3117622212554162914,729651447107456798,7740366283945934882,2173846673987088160,16623350145927524751,3121755468963068144,17797785174968286063,4702039948011955893,10308775973030401167,2239785319986713878,10353179544958067994,17629609560284039415,5845708548465389510,6175828970550541137,7812635100852612204,4255356436320568338,8058905460995137808,18180783296497078047,1019234700135894944,3744097750843494149,9292532508238240597,1461]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6 : List (List Nat) := (s24_d_6_0 ++ (s24_d_6_1 ++ s24_d_6_2))
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := (LevelN_append s24_l_6_0 (LevelN_append s24_l_6_1 s24_l_6_2))
def s24_x_6 := toC16 s24_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_6 : 117 = s24_d_6.length := by decide +kernel
def s24_d_7 : List (List Nat) := [[w51,w1,w2,w0,w4,w3],[w111,w1,w2,w0,w4,w3],[w22,w1,w2,w0,w4,w3],[w21,w1,w2,w0,w4,w3],[w70,w1,w2,w0,w4,w3],[w52,w1,w2,w0,w4,w3],[w1,w38,w2,w0,w4,w3],[w1,w2,w0,w160,w4,w3],[w33,w1,w2,w0,w4,w3],[w99,w1,w2,w0,w4,w3],[w1,w6,w2,w0,w4,w3],[w31,w1,w2,w0,w4,w3],[w1,w40,w2,w0,w4,w3],[w185,w1,w2,w0,w4,w3],[w1,w2,w12,w0,w4,w3],[w9,w1,w2,w0,w4,w3],[w1,w2,w13,w0,w4,w3],[w34,w1,w2,w0,w4,w3],[w1,w2,w0,w7,w4,w3],[w1,w2,w0,w7,w4],[w73,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 117) (nx := s24_x_6) (decHints s24_P 892 [879061797473815563,3678891255914050316,3710014125813402636,14266382297459778491,3919226024969297980,16155368499457504867,3324474691052103216,3736924202692496139,11301766663780086006,13972904660945725503,16194012633096192242,3899567319405345728,4544473105459196771,941533563989332200,6970640628642061211,17431533297147977270,6764672617784229345,12541340835633838019,1096123165776765750,17849936661419299839,16807325488049388848,3246613502141281889,5454109841226265572,3905574580540193838,15419585896328160099,17510544136379557053,18070466963048903441,17866331811059408705,220185101956408384,3503250552160039139,17525251501921100643,2208469360235725904,3670686862721204198,513249872834330854,3904070292691149118,9359156080275294974,7182787180090483246,7268825622024971278,17448685888764577022,805636224775807105,4675689567166194534,18316957931085373667,16725850625886465794,3325453268194573858,16599743625729400934,7149516146654273072,8213971153019863267,16781529465324709859,16313876674146729571,733843278773872736,229695551842234158,49508113844273968,13925730118685032930,17362524729871955017,5702227051685147364,2967641420994781793,12353638879584182955,2076970533412298526,3257496581346143147,6998073558649737700,1810307350969561314,4702360329388340400,17443650004344259087,2076481252851114625,2013941040290667298,612540243155894043,13814034589795990209,12660176752181377823,9259542155486560286,7273631300692565632,12182006782295183610,8426778838223987263,615391750252398671,6598324369759341391,9802806945914056478,6623596494815412160,17503248782362536683,4515157346503842754,9025511630030416415,4485989732979052372,2449993520223248634,16295696217034587983,5956576253972062337,6079620848689608463,16871603523926735135,2443765877219959282,17606247205790032460,8499070893970089061,16262747117530855154,9653588358000010224,2313687619629690395,3323691908178648322,7707]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_x_7 := toC16 s24_d_7
theorem s24_n_7 : 21 = s24_d_7.length := rfl
def s24_d_8 : List (List Nat) := [[w1,w2,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelN true s24_T 8 s24_d_8 := levelStep_fast (nl := 21) (nx := s24_x_7) (decHints s24_P 42 [809534248103644028,13887425367642934092,13957141006285602248,13554457194388957902,2137535339802832143,27]) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 9 := lowSearch s24_B s24_l_8 (by decide +kernel)

def s25_T : Nat := 9272490169774014638
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s25_B s4_B s4_L (by decide +kernel)
def s25_Z : List SliceD := [(14757395258967641292,3,[3,2,0],true)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[1,2,5,15],[0,6,10,11,13,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,32,32768]
def s25_QM : List Nat := [1,64,1024,2048,8192,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 63 4 6 64 266305 16777215 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 11005276566626932922
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s26_B s2_B s2_L (by decide +kernel)
def s26_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[1,4,5,7,11,12],[0,6,8,9,13])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,16,32,128,2048,4096]
def s26_QM : List Nat := [1,64,256,512,8192]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 31 6 5 32 34636833 1073741823 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1504]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 1149249075908113394
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (1085102592571150095,4,[3,4,0,1],false) := mkSlice (w := 0) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s27_B s23_B s23_L (by decide +kernel)
def s27_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false),(1085102592571150095,4,[3,4,0,1],false),(6148914691236517205,6,[1,2,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[1,4,8,12,13,14,17,21,23,26],[0,10,16,18,19,28,29])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,16,256,4096,8192,16384,131072,2097152,8388608,67108864]
def s27_QM : List Nat := [1,1024,65536,262144,524288,268435456,536870912]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 3 3 127 10 7 128 9295997013522923649 (ofL [1152921504606846975,1023]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2]]
def s27_d_6 : List (List Nat) := [[w1,w2,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 5 [6977360864]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 3228004288354331852
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s28_B s0_B s0_L (by decide +kernel)
def s28_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[6,7,10,13],[4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [64,128,1024,8192]
def s28_QM : List Nat := [16,32,256,512,4096,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 63 4 6 64 266305 16777215 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [2272]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 264027556895392682
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s29_B s4_B s4_L (by decide +kernel)
def s29_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[1,3,8],[0,2,4,10,11,12,13])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,256]
def s29_QM : List Nat := [1,4,16,1024,2048,4096,8192]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 127 3 7 128 16513 2097151 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_3 : List (List Nat) := [[w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 9259611590074875822
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s30_B s25_B s25_L (by decide +kernel)
def s30_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[1,2,5,8,10,12,15,23],[0,4,14,18,19,21,22,24])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,32,256,1024,4096,32768,8388608]
def s30_QM : List Nat := [1,16,16384,262144,524288,2097152,4194304,16777216]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_5 : List (List Nat) := [[w1,w2,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [1504]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 9764005960954722224
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (281470681808895,6,[2,0,3,1],false) := mkSlice (w := 0) s31_B s21_B s21_L (by decide +kernel)
def s31_Z : List SliceD := [(281470681808895,6,[2,0,3,1],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[4,5,7,9,10,12,23,24],[1,2,3,6,11,16,20,21,22,28])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [16,32,128,512,1024,4096,8388608,16777216]
def s31_QM : List Nat := [2,4,8,64,2048,65536,1048576,2097152,4194304,268435456]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 1023 8 10 1024 (ofL [1127000493261825,1025]) (ofL [1152921504606846975,1048575]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_6 : List (List Nat) := [[w1,w2,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [126944]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 3228201324274049024
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s32_B s5_B s5_L (by decide +kernel)
def s32_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[13,14,22,23,26,29],[5,6,7,9,10,12,21,24,25,28])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8192,16384,4194304,8388608,67108864,536870912]
def s32_QM : List Nat := [32,64,128,512,1024,4096,2097152,16777216,33554432,268435456]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_6 : List (List Nat) := [[w1,w2,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [147424]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 9836137505756347122
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (71777214294589695,5,[2,0,1,4],false) := mkSlice (w := 0) s33_B s25_B s25_L (by decide +kernel)
def s33_Z : List SliceD := [(71777214294589695,5,[2,0,1,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[1,4,6,9,11,12,23,27],[0,3,8,17,19,21,22,25])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,16,64,512,2048,4096,8388608,134217728]
def s33_QM : List Nat := [1,8,256,131072,524288,2097152,4194304,33554432]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_5 : List (List Nat) := [[w1,w2,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [1504]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def stop_T : Nat := 3746943581694513236
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,2,10),(4,10,26),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (9838263503687778304,4,[2,4,3],false) := mkSlice (w := 35) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (11574427651397386240,4,[4,1,3],false) := mkSlice (w := 37) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (13889101254044418048,4,[3,5,0],true) := mkSlice (w := 22) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (868068828377776128,4,[3,5,0],true) := mkSlice (w := 18) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (9838263505978427528,6,[2,4,3,5],false) := mkSlice (w := 3) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (11574251045037015040,4,[5,1,3],false) := mkSlice (w := 21) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4899991162510656512,3,[2,4,5],false) := mkSlice (w := 10) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6148914691236517205,8,[2,4,5,1,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (225176545394688,3,[0,3,2],true) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (6124895494649937920,4,[2,1,5],false) := mkSlice (w := 24) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (202116108,3,[0,3,4],true) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (9259542123273814144,4,[3,4,5],false) := mkSlice (w := 7) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (3689348814741910323,4,[5,4,2,0],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (723390690314813440,4,[5,1,3],false) := mkSlice (w := 17) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (18374966859414961920,9,[2,0,4,1,5],false) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (12249977906276641280,6,[2,4,1,5],false) := mkSlice (w := 9) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4222189076152335,4,[5,4,1,0],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (13889313181676863488,4,[3,4,0],true) := mkSlice (w := 38) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1085102592571150095,9,[4,0,5,1,3],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (65535,5,[2,1,3,0],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (280375465082880,3,[0,1,2],true) := mkSlice (w := 40) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18374966855136706560,5,[1,4,0,2],true) := mkSlice (w := 40) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (868082074056920076,6,[3,5,0,4],true) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (578721382704613384,4,[4,3,5],false) := mkSlice (w := 3) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1085086035472220160,6,[0,5,1,3],false) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (13889313184910721216,5,[4,5,3,0],true) := mkSlice (w := 6) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (52428,3,[0,3,2],true) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (14757395255531667456,5,[3,4,0,2],true) := mkSlice (w := 34) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (17293822573129236480,4,[1,5,0],true) := mkSlice (w := 28) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (12249977903424471040,4,[2,4,1],false) := mkSlice (w := 41) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (9799982325021313024,3,[2,4,5],false) := mkSlice (w := 11) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (18446462603027742720,7,[2,0,5,1,3],false) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (12297829379609722880,5,[2,4,1,3],false) := mkSlice (w := 33) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (3435973836,4,[0,2,4,3],true) := mkSlice (w := 2) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (6148820867675914240,5,[2,1,5,3],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (281470681808895,6,[2,1,3,5,0],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (18374686483949813760,5,[2,0,1,5],false) := mkSlice (w := 24) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (14757395258967641292,7,[5,4,3,0,2],true) := mkSlice (w := 2) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (12297829382473034410,7,[2,4,1,3,5],false) := mkSlice (w := 1) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (4294967295,6,[1,3,2,4,0],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
def stop_Z : List SliceD := [(9838263503687778304,4,[2,4,3],false),(11574427651397386240,4,[4,1,3],false),(13889101254044418048,4,[3,5,0],true),(868068828377776128,4,[3,5,0],true),(9838263505978427528,6,[2,4,3,5],false),(11574251045037015040,4,[5,1,3],false),(4899991162510656512,3,[2,4,5],false),(6148914691236517205,8,[2,4,5,1,3],false),(225176545394688,3,[0,3,2],true),(6124895494649937920,4,[2,1,5],false),(202116108,3,[0,3,4],true),(9259542123273814144,4,[3,4,5],false),(3689348814741910323,4,[5,4,2,0],false),(723390690314813440,4,[5,1,3],false),(18374966859414961920,9,[2,0,4,1,5],false),(12249977906276641280,6,[2,4,1,5],false),(4222189076152335,4,[5,4,1,0],false),(13889313181676863488,4,[3,4,0],true),(1085102592571150095,9,[4,0,5,1,3],false),(65535,5,[2,1,3,0],false),(280375465082880,3,[0,1,2],true),(18374966855136706560,5,[1,4,0,2],true),(868082074056920076,6,[3,5,0,4],true),(578721382704613384,4,[4,3,5],false),(1085086035472220160,6,[0,5,1,3],false),(13889313184910721216,5,[4,5,3,0],true),(52428,3,[0,3,2],true),(14757395255531667456,5,[3,4,0,2],true),(17293822573129236480,4,[1,5,0],true),(12249977903424471040,4,[2,4,1],false),(9799982325021313024,3,[2,4,5],false),(18446462603027742720,7,[2,0,5,1,3],false),(12297829379609722880,5,[2,4,1,3],false),(3435973836,4,[0,2,4,3],true),(6148820867675914240,5,[2,1,5,3],false),(281470681808895,6,[2,1,3,5,0],false),(18374686483949813760,5,[2,0,1,5],false),(14757395258967641292,7,[5,4,3,0,2],true),(12297829382473034410,7,[2,4,1,3,5],false),(4294967295,6,[1,3,2,4,0],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2)]),(2,[(3,0,2)]),(3,[(3,0,2)]),(4,[(0,1,3),(0,1,2)]),(4,[(0,1,3),(3,1,2)]),(5,[(0,1,2)]),(4,[(0,1,3),(2,0,4)]),(6,[]),(7,[(0,1,2),(1,2,3),(0,3,4)]),(3,[]),(8,[]),(9,[]),(10,[]),(4,[]),(11,[]),(7,[(0,3,4),(0,2,4),(2,3,6)]),(7,[(0,3,4),(0,1,2),(2,3,6)]),(12,[]),(13,[(0,1,2)]),(14,[(3,3,4),(0,2,4)]),(4,[(0,1,2)]),(14,[(1,1,3),(0,2,4),(3,2,3)]),(7,[(0,3,4),(3,2,5)]),(4,[(3,1,2)]),(4,[(3,1,2),(2,3,4)]),(14,[(1,1,3),(0,2,4),(0,2,3)]),(4,[(0,1,3)]),(15,[(0,1,3)]),(16,[]),(17,[(3,0,2)]),(14,[(0,2,3),(2,1,3),(3,3,4)]),(18,[(0,3,4),(2,1,5)]),(14,[(2,1,3),(0,2,4),(0,2,3)]),(18,[(0,3,4),(3,2,3),(2,1,5)]),(7,[(0,3,4),(0,1,3),(1,0,6)]),(14,[(0,2,4),(2,1,3),(3,3,4)]),(7,[(0,3,4),(2,1,2),(1,2,3)]),(14,[(2,1,3),(2,2,4),(3,3,4)]),(7,[(3,2,3),(0,3,4)]),(7,[(0,3,4),(0,1,2),(1,0,6)]),(14,[(2,1,3),(0,2,4),(1,0,6)]),(14,[(0,2,4),(0,2,3),(3,3,4)]),(19,[(0,1,2)]),(20,[]),(2,[]),(7,[(0,3,4),(3,2,3),(3,1,5)]),(21,[]),(3,[(3,1,2)]),(2,[(3,1,2)]),(22,[(1,0,1),(0,3,4)]),(0,[(2,0,1)]),(14,[(3,3,4),(0,2,4),(2,3,6)]),(14,[(0,2,4),(3,3,4),(2,1,5)]),(14,[(0,2,4),(3,3,4),(1,3,5)]),(7,[(0,1,2),(0,3,4)]),(23,[]),(15,[]),(14,[(0,2,4),(2,1,5),(1,0,5)]),(14,[(0,2,4),(1,0,5)]),(7,[(0,3,4),(0,1,2),(2,0,6)]),(7,[(0,3,4),(3,0,3)]),(19,[]),(1,[]),(24,[(2,0,1)]),(5,[]),(7,[(0,3,4)]),(7,[(0,3,4),(0,1,5)]),(25,[]),(26,[]),(7,[(0,3,4),(0,2,5)]),(27,[]),(14,[(0,3,4),(2,1,3)]),(18,[(0,3,4),(1,1,3),(0,2,5)]),(14,[(2,1,4),(1,3,5)]),(18,[(0,3,4),(1,1,3),(2,2,5)]),(14,[(1,1,3),(0,2,4)]),(13,[]),(7,[(1,2,3),(0,3,4)]),(18,[(0,3,4),(3,1,3),(1,2,6)]),(14,[(3,3,4)]),(14,[(0,2,3)]),(14,[(0,3,4)]),(14,[(1,1,3),(3,2,3)]),(18,[(0,3,4),(1,1,5)]),(14,[(1,1,3),(0,2,3)]),(18,[(0,3,4),(1,1,5),(2,0,5)]),(14,[(1,1,3),(2,3,4)]),(18,[(0,3,4),(0,0,2),(1,1,5)]),(18,[(0,3,4),(0,0,5),(2,1,5)]),(18,[(0,3,4),(2,1,5),(1,0,5)]),(14,[(2,1,3),(0,2,3)]),(18,[(0,3,4),(2,1,5),(3,0,5)]),(18,[(0,3,4),(2,0,5),(2,1,5)]),(14,[(2,1,3),(2,3,4)]),(18,[(0,3,4),(0,2,5),(2,1,5)]),(14,[(2,1,3)]),(18,[(0,3,4),(2,2,5),(2,1,5)]),(7,[(0,1,3),(0,3,4)]),(7,[(0,2,3),(0,3,4)]),(14,[(2,1,3),(3,3,4)]),(18,[(0,3,4),(1,2,3),(2,1,5)]),(18,[(0,3,4),(0,0,2),(2,1,5)]),(7,[(0,3,4),(2,1,2)]),(18,[(0,3,4),(2,0,2),(2,1,5)]),(18,[(0,3,4),(0,0,5),(2,1,6)]),(28,[]),(18,[(0,3,4),(0,0,4),(2,3,6)]),(14,[(3,2,3),(2,2,3)]),(14,[(0,2,3),(1,0,5)]),(17,[]),(14,[(0,2,4),(2,3,5)]),(14,[(3,2,4),(2,3,5)]),(14,[(0,2,3),(2,4,5)]),(14,[(0,2,3),(3,3,4)]),(7,[(0,3,4),(3,2,3),(0,1,5)]),(18,[(0,3,4),(3,2,3)]),(14,[(0,2,4),(3,2,3)]),(14,[(0,2,3),(0,2,4)]),(18,[(0,3,4),(0,0,2),(0,0,5)]),(14,[(1,2,3),(2,3,4)]),(14,[(1,2,3),(0,3,4)]),(14,[(2,2,3),(0,2,3)]),(14,[(1,3,4),(0,2,3)]),(7,[(0,3,4),(3,1,5)]),(14,[(2,2,3),(2,4,5)]),(29,[]),(14,[(2,3,4),(3,3,4)]),(14,[(0,3,4),(2,2,5)]),(14,[(0,3,4),(3,3,4)]),(14,[(3,3,4),(1,0,5)]),(14,[(3,3,4),(2,2,5)]),(18,[(0,3,4),(3,2,3),(2,2,5)]),(7,[(0,3,4),(3,1,3)]),(14,[(2,2,4),(3,3,4)]),(14,[(0,2,4),(1,1,5)]),(30,[]),(18,[(0,3,4),(0,0,2),(2,1,6)]),(14,[(0,2,4),(0,3,5)]),(14,[(0,2,3),(0,4,5)]),(14,[(0,2,4),(3,3,5)]),(18,[(0,3,4),(0,0,2),(2,3,6)]),(18,[(0,0,2),(3,0,3),(1,2,6)]),(14,[(3,2,3),(2,4,5),(2,3,6)]),(18,[(3,0,3),(0,0,2),(2,1,6)]),(7,[(1,2,3),(0,4,5)]),(7,[(0,1,2),(1,2,3)]),(14,[(0,2,4),(1,3,4),(2,1,5)]),(14,[(0,2,4),(1,1,5),(2,3,5)]),(7,[(0,1,2),(2,3,5)]),(14,[(0,2,4),(2,1,5),(2,3,5)]),(7,[(0,1,2),(1,0,5)]),(14,[(0,2,4),(1,0,5),(2,3,5)]),(18,[(1,1,3),(0,3,4)]),(14,[(1,1,3)]),(18,[(1,1,3),(0,4,5)]),(18,[(0,0,2)]),(18,[(1,1,3),(0,0,5)]),(31,[]),(18,[(1,1,3),(3,0,5)]),(18,[(1,1,3),(3,2,5)]),(32,[]),(7,[(0,1,2)]),(33,[]),(18,[(0,3,4),(3,1,3)]),(32,[(0,2,3)]),(14,[(0,2,4)]),(14,[(0,2,4),(3,1,3)]),(7,[]),(14,[(1,1,4),(0,2,4)]),(7,[(3,1,2)]),(34,[]),(14,[(3,1,4),(2,2,4)]),(4,[(2,1,3)]),(14,[(3,2,3)]),(18,[(0,3,4),(0,0,5)]),(35,[(0,1,2)]),(14,[(2,2,3)]),(7,[(0,3,4),(1,1,5)]),(14,[(1,2,3)]),(18,[(0,3,4),(2,0,5)]),(14,[(2,3,4)]),(18,[(0,3,4),(0,2,5)]),(14,[(1,3,4)]),(18,[(0,3,4),(1,2,5)]),(18,[(0,3,4),(3,2,5)]),(18,[(0,3,4),(2,2,5)]),(18,[(0,2,3),(0,3,4)]),(18,[(0,3,4),(1,2,3)]),(18,[(0,0,2),(0,3,4)]),(14,[(1,2,4)]),(14,[(2,2,4)]),(18,[(2,0,2),(0,3,4)]),(7,[(3,1,2),(0,3,4)]),(14,[(3,2,4)]),(7,[(0,1,3),(1,0,5)]),(18,[(0,0,2),(0,3,5)]),(18,[(0,0,2),(2,3,5)]),(14,[(0,2,3),(3,4,5)]),(14,[(0,2,3),(2,3,4)]),(18,[(0,0,3),(0,0,2)]),(7,[(0,1,3)]),(36,[]),(14,[(1,2,3),(3,4,5)]),(14,[(3,2,3),(1,4,5)]),(14,[(3,2,3),(2,4,5)]),(18,[(3,0,3),(2,2,5)]),(14,[(3,2,3),(2,3,4)]),(7,[(3,1,3)]),(18,[(3,0,3),(0,0,2)]),(7,[(1,2,3)]),(14,[(0,2,4),(1,3,4)]),(18,[(1,2,3),(0,0,5)]),(14,[(2,3,4),(2,2,5)]),(7,[(3,2,3)]),(18,[(0,0,2),(1,1,5)]),(18,[(0,0,2),(2,1,5)]),(14,[(0,2,4),(2,1,5)]),(14,[(0,2,4),(1,3,5)]),(14,[(2,2,4),(2,3,5)]),(37,[]),(18,[]),(18,[(1,1,3)]),(18,[(3,1,3)]),(14,[(3,1,3)]),(38,[]),(18,[(1,0,1)]),(14,[(1,1,2)]),(18,[(2,0,1)]),(14,[(3,1,2)]),(35,[]),(18,[(1,1,2)]),(14,[(1,1,4)]),(18,[(3,1,2)]),(14,[(3,1,4)]),(39,[]),(18,[(0,3,4)]),(18,[(0,0,3)]),(18,[(1,0,3)]),(18,[(3,0,3)]),(18,[(2,0,3)]),(18,[(0,2,3)]),(7,[(0,2,3)]),(18,[(3,2,3)]),(18,[(1,2,3)]),(18,[(2,2,3)]),(18,[(2,0,2)]),(7,[(1,1,2)]),(18,[(1,0,2)]),(7,[(2,1,2)]),(18,[(3,0,2)]),(14,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,4,15,18,20,22,26,27,28,30,31,32,34,36,40,46,47,48,49,50,51,53,54,56,61],[0,3,7,8,10,11,13,16,19,21,23,25,29,33,35,37,39,41,42,43,45,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,16,32768,262144,1048576,4194304,67108864,134217728,268435456,1073741824,2147483648,4294967296,17179869184,68719476736,1099511627776,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,9007199254740992,18014398509481984,72057594037927936,2305843009213693952]
def stop_QM : List Nat := [1,8,128,256,1024,2048,8192,65536,524288,2097152,8388608,33554432,536870912,8589934592,34359738368,137438953472,549755813888,2199023255552,4398046511104,8796093022208,35184372088832,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 252 252 33554431 25 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,33554431]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[10,0,62,18,8,14,11,71,43,1,19,63,158,12,77,15],[47,57,66,13,68,168,27,3,21,45,154,39,161,32,156,162],[55,110,69,81,82,111,181,67,220,44,59,171,257,30,166,174],[2,116,205,254,9,17,118,197,253,255,259,265,266,268,293,295],[65,70,76,109,230,256,263,264,267,270,274,275,288,291,292,294],[298,300,5,28,29,80,194,252,258,269,277,290,304,324,348,151],[186,201,243,261,262,271,272,273,276,278,279,280,281,282,287,289],[296,297,301,303,305,314,318,323,334,337,349,356,4,40,78,84],[117,127,135,139,175,180,183,190,191,223,224,225,246,260,283,284],[286,299,302,307,312,313,319,320,322,326,331,338,345,352,353,6],[20,34,58,106,112,124,150,167,177,189,204,237,251,285,306,308],[309,310,311,315,316,317,321,325,327,328,329,330,335,336,339,350],[354,355,358,363,364,365,378,390,396,397,399,23,89,95,96,113],[128,143,147,148,149,152,153,163,178,179,182,184,185,192,208,213],[217,218,221,241,332,333,340,341,342,343,344,346,351,357,359,360],[361,362,366,369,370,371,373,375,377,379,380,381,382,383,385,388],[389,391,392,24,46,48,56,102,126,136,164]]
def stop_d_4 : List (List Nat) := [[w55,w16,w6,w0,w5],[w55,w6,w195,w0,w5],[w10,w116,w6,w0,w8],[w10,w255,w17,w0,w8],[w10,w18,w195,w0,w8],[w46,w80,w0,w3,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 5 [157113745]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 6 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w1,w6,w303,w0,w3,w5],[w184,w6,w2,w0,w8,w5],[w55,w17,w6,w2,w0,w5],[w6,w2,w197,w0,w8,w5],[w28,w55,w6,w2,w0,w5],[w55,w18,w6,w2,w0,w3],[w19,w55,w6,w0,w3,w5],[w19,w6,w15,w3,w29,w5],[w19,w88,w6,w15,w3,w5],[w55,w6,w2,w3,w29,w5],[w55,w88,w6,w2,w3,w5],[w55,w6,w292,w0,w3,w5],[w10,w116,w6,w0,w3,w5],[w10,w17,w6,w0,w8,w20],[w28,w10,w18,w2,w0,w8],[w10,w115,w6,w0,w3,w5],[w6,w2,w0,w3,w32,w54],[w6,w2,w0,w59,w335,w5],[w169,w10,w6,w0,w59,w5],[w171,w10,w6,w2,w59,w5],[w18,w6,w2,w0,w3,w32],[w6,w0,w3,w32,w5,w20],[w74,w10,w6,w0,w3,w5],[w6,w0,w8,w3,w32,w20],[w74,w10,w6,w0,w8,w3],[w11,w6,w0,w3,w32,w5],[w6,w0,w3,w32,w87,w5],[w19,w6,w0,w3,w32,w5],[w6,w2,w3,w32,w29,w5],[w88,w6,w2,w3,w32,w5],[w6,w0,w160,w3,w32,w5],[w33,w6,w0,w3,w32,w5],[w6,w0,w3,w32,w339,w5],[w221,w6,w0,w3,w32,w5],[w6,w2,w3,w32,w342,w5],[w222,w6,w2,w3,w32,w5],[w19,w10,w6,w3,w29,w5],[w19,w88,w10,w6,w3,w5],[w116,w1,w6,w0,w8],[w19,w1,w6,w0,w212,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 6) (nx := stop_x_4) (decHints stop_P 36 [15501131505365797785,1006858460579962653,1147729160258296176,5732260926301263002,11873]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w28,w114,w2,w0,w8,w5],[w30,w28,w19,w6,w0,w5],[w6,w80,w0,w8,w3,w20],[w30,w46,w6,w0,w3,w20],[w74,w1,w6,w0,w3,w68],[w46,w114,w2,w0,w3,w5],[w19,w114,w6,w0,w3,w5],[w46,w80,w2,w0,w3,w5],[w19,w6,w80,w0,w3,w5],[w6,w80,w2,w3,w29,w5],[w88,w6,w80,w2,w3,w5],[w2,w0,w129,w3,w32,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 6) (nx := stop_x_4) (decHints stop_P 10 [15052766208373626655,1]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 52 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w248,w1,w6,w0,w3,w5],[w135,w18,w1,w6,w0,w3],[w46,w1,w6,w53,w0,w3,w5],[w170,w1,w6,w0,w3,w5],[w1,w39,w6,w0,w3,w108],[w1,w6,w0,w8,w3,w108],[w101,w44,w1,w6,w0,w3,w5],[w44,w1,w17,w6,w0,w8,w5],[w44,w1,w6,w104,w0,w3,w5],[w100,w44,w1,w6,w0,w3,w5],[w44,w1,w103,w6,w0,w3,w5],[w18,w44,w1,w6,w0,w8,w3],[w1,w6,w0,w8,w3,w132,w5],[w1,w6,w0,w3,w132,w5],[w184,w6,w2,w0,w3,w5],[w101,w6,w2,w15,w0,w3,w5],[w17,w6,w2,w15,w0,w8,w5],[w47,w17,w6,w2,w15,w0,w5],[w11,w6,w15,w0,w3,w64,w5],[w6,w2,w15,w0,w3,w168,w5],[w6,w2,w197,w0,w3,w5],[w6,w2,w15,w0,w3,w67,w5],[w6,w2,w15,w0,w3,w67],[w28,w6,w2,w15,w0,w8,w5],[w6,w104,w2,w15,w0,w3,w5],[w11,w48,w6,w15,w0,w3,w5],[w247,w6,w2,w0,w3,w5],[w100,w6,w2,w15,w0,w3,w5],[w103,w6,w2,w15,w0,w3,w5],[w11,w18,w6,w15,w0,w3],[w18,w6,w2,w15,w0,w8,w3],[w19,w6,w15,w0,w8,w3,w5],[w19,w6,w15,w0,w3,w5],[w55,w6,w2,w0,w8,w3,w5],[w55,w6,w2,w0,w3,w5],[w6,w2,w15,w8,w3,w29,w5],[w6,w123,w15,w0,w3,w5],[w10,w6,w2,w83,w3,w5],[w10,w101,w6,w2,w0,w3,w5],[w10,w17,w6,w0,w3,w5,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 52) (nx := stop_x_5) (decHints stop_P 256 [1215710098331340427,4975985989305766928,207447351250783263,4689740946158447313,1862749998322946334,10837190237464039009,11341282778911204926,11898116470605431049,13678517551315692355,1511412692691137362,16359875691496024973,3868259933863485091,16081968219043729631,15713304997236717840,3534823366516481822,8018361642416943406,2738150223968850740,2167094756672901604,17385048153408650527,17931116559509545392,11029802700351066528,12119074435442493169,12902409488573535050,3522608658173104628,18379436099265727731,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w10,w17,w6,w2,w0,w8,w5],[w47,w10,w17,w6,w2,w0,w5],[w10,w39,w2,w0,w3,w64,w5],[w11,w10,w6,w0,w3,w64,w5],[w10,w6,w2,w0,w3,w168,w5],[w10,w6,w2,w0,w3,w215],[w10,w6,w2,w0,w3,w67,w5],[w10,w6,w2,w0,w3,w67],[w28,w10,w18,w2,w0,w3,w5],[w28,w10,w6,w2,w0,w8,w5],[w10,w6,w104,w2,w0,w3,w5],[w11,w10,w48,w6,w0,w3,w5],[w10,w100,w6,w2,w0,w3,w5],[w10,w39,w6,w0,w3,w5,w20],[w11,w10,w6,w0,w3,w54],[w10,w6,w2,w0,w8,w3,w54],[w10,w6,w2,w0,w59,w3,w5],[w10,w6,w2,w0,w59,w5],[w172,w10,w6,w2,w0,w5],[w10,w6,w2,w0,w211,w3,w5],[w10,w6,w2,w127,w3,w5],[w10,w103,w6,w2,w0,w3,w5],[w11,w10,w18,w6,w0,w3,w5],[w11,w10,w18,w6,w0,w3],[w10,w18,w6,w2,w0,w8,w3],[w43,w10,w18,w6,w2,w0,w3],[w10,w6,w2,w95,w3,w5],[w10,w6,w40,w2,w0,w8,w5],[w10,w6,w2,w0,w3,w96],[w10,w6,w2,w0,w3,w60,w5],[w10,w6,w2,w0,w3,w60],[w42,w10,w6,w2,w0,w8,w5],[w10,w6,w0,w8,w3,w5,w20],[w10,w6,w0,w8,w3,w20],[w43,w10,w6,w0,w3,w20],[w10,w6,w2,w0,w86,w3,w5],[w11,w10,w6,w0,w3,w166,w5],[w11,w10,w6,w0,w86,w3,w5],[w11,w10,w6,w0,w8,w3,w5],[w11,w47,w10,w6,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 52) (nx := stop_x_5) (decHints stop_P 219 [15184450136552158445,1288789316431266114,16873944627926668046,18209692728833223472,1300974941724864781,5552678017155796801,3151167405326262542,2237797403372237898,11741677105540841038,16793380831260191533,11317288396682509891,15833301065572554351,12902411409665619413,15677957849167826420,3112235536546087634,13023199826663235870,15256853797846360348,18210670336138288309,3358843081982009840,14654074654910361615,13478729339443810606,1005746237356085729,14685037422625493346,264941224382239]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w6,w2,w0,w8,w3,w32,w5],[w6,w2,w0,w3,w32,w5],[w10,w6,w0,w8,w3,w87,w5],[w19,w10,w6,w0,w8,w3,w5],[w19,w10,w6,w0,w3,w5],[w10,w6,w2,w8,w3,w29,w5],[w10,w6,w2,w3,w29,w5],[w10,w193,w2,w0,w3,w5],[w10,w191,w2,w0,w3,w5],[w10,w6,w123,w0,w3,w5],[w16,w6,w125,w0,w3,w5],[w112,w6,w2,w83,w3,w5],[w112,w1,w6,w2,w83,w3,w5],[w11,w101,w1,w6,w0,w3],[w258,w1,w6,w2,w0,w5],[w116,w1,w6,w0,w3,w5],[w1,w17,w6,w0,w8,w20],[w1,w6,w2,w0,w3,w67,w54],[w11,w1,w6,w0,w3,w67],[w220,w1,w6,w0,w3,w67],[w28,w1,w6,w104,w2,w0,w5],[w28,w1,w6,w2,w0,w8,w54],[w28,w1,w6,w2,w0,w59,w5],[w28,w18,w1,w6,w2,w0,w8],[w11,w28,w1,w6,w0,w8,w5],[w1,w6,w2,w0,w8,w212,w5],[w28,w6,w2,w0,w8,w63,w5],[w30,w28,w6,w2,w0,w8,w5],[w28,w19,w1,w6,w0,w8,w5],[w173,w183,w6,w0,w3,w5],[w33,w100,w1,w6,w0,w3,w5],[w257,w1,w6,w2,w0,w3],[w115,w1,w6,w0,w3,w5],[w19,w1,w6,w0,w3,w54],[w219,w6,w2,w0,w59,w5],[w169,w1,w6,w0,w59,w5],[w171,w1,w6,w2,w59,w5],[w11,w18,w1,w6,w127,w3],[w33,w1,w103,w6,w0,w3,w5],[w11,w115,w1,w6,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 52) (nx := stop_x_5) (decHints stop_P 333 [4701480865861140015,17455867433420401451,6913584182454411061,16984142144038974453,12514733642430149360,3723822756325988676,11292161573036290111,2368772517593763598,17497397790762151577,12944437355386314641,2175541401879482850,3342621878177391286,8514747723297635,13551290669909155411,1509240250537610685,689156340766273551,6963143325695043089,16155443240453431310,2175766607505661489,7242329439855242376,17365898923206123743,3598917122214993820,16117524413308225311,3526338434122445104,1022614194519019915,1461859951041373201,3679450259364056846,6981023505151049953,7197198898600218923,17502751954921709809,3521681189911864077,17072126816348513011,582622984882393574,784]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w18,w115,w1,w6,w0,w3],[w19,w18,w1,w6,w0,w3],[w1,w6,w2,w0,w3,w60,w343],[w19,w1,w6,w0,w3,w60],[w46,w1,w6,w0,w3,w5,w20],[w74,w1,w6,w0,w3,w5],[w30,w6,w0,w8,w3,w20],[w1,w6,w0,w8,w3,w68,w20],[w46,w1,w6,w0,w8,w3,w20],[w74,w1,w6,w0,w8,w3],[w11,w1,w6,w0,w3,w68,w5],[w46,w6,w2,w0,w3,w63,w5],[w114,w6,w2,w0,w8,w3,w5],[w19,w6,w0,w3,w63,w5],[w6,w80,w2,w0,w8,w3,w5],[w30,w46,w6,w2,w0,w3,w5],[w30,w6,w0,w3,w87,w5],[w30,w19,w6,w0,w3,w5],[w30,w6,w2,w3,w29,w5],[w19,w1,w6,w0,w3,w68,w5],[w1,w6,w2,w3,w68,w29,w5],[w88,w1,w6,w2,w3,w68,w5],[w33,w1,w6,w0,w3,w68,w5],[w46,w1,w6,w0,w3,w87,w5],[w46,w1,w6,w2,w3,w29,w5],[w19,w1,w6,w3,w29,w5],[w30,w2,w0,w4,w8,w96],[w30,w42,w2,w4,w29,w5],[w30,w2,w0,w129,w3,w5],[w228,w2,w0,w129,w8,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 52) (nx := stop_x_5) (decHints stop_P 267 [4071569087258747955,2175766604929904670,4923915494784779622,16177218968396947712,1110654189640621842,7606833015019982692,1006107913642675083,3098930722196766563,16153111227841602575,7373508301494661137,1243210162166040160,17608050374772901356,13615713960035819363,1521959448743601846,4558194911975202632,1119231121310184951,16921746829745950276,10053777042246820928,8572442659702390590,7697004595780980214,1007240364514316680,4959322961664196803,6983997777970050065,6998590960495033449,1009947549657873944,4892687040704996018,873141387150]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ (stop_d_6_2 ++ stop_d_6_3)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 (LevelN_append stop_l_6_2 stop_l_6_3)))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 150 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w1,w17,w6,w53,w0,w3,w5],[w48,w1,w6,w53,w0,w3,w5],[w1,w39,w6,w53,w0,w3,w5],[w18,w1,w6,w53,w0,w3,w5],[w135,w1,w6,w0,w3,w5],[w1,w6,w53,w0,w8,w3,w5],[w1,w2,w149,w0,w8,w3,w5],[w1,w2,w205,w4,w3,w5],[w1,w2,w150,w205,w4,w5],[w170,w1,w2,w0,w4,w3,w5],[w1,w6,w0,w3,w5,w108],[w1,w2,w0,w4,w8,w3,w108],[w44,w1,w17,w6,w0,w3,w5],[w48,w44,w1,w6,w0,w3,w5],[w44,w1,w39,w6,w0,w3,w5],[w18,w44,w1,w6,w0,w3,w5],[w44,w1,w6,w0,w8,w3,w5],[w1,w2,w0,w4,w8,w3,w132,w5],[w1,w2,w0,w4,w3,w132,w5],[w1,w2,w4,w3,w340,w5],[w17,w6,w2,w15,w0,w3,w5],[w6,w2,w15,w0,w3,w64,w5],[w28,w6,w2,w15,w0,w3,w5],[w48,w6,w2,w15,w0,w3,w5],[w39,w6,w2,w15,w0,w3,w5],[w18,w6,w2,w15,w0,w3,w5],[w11,w6,w15,w0,w3,w5],[w6,w2,w15,w0,w8,w3,w5],[w47,w6,w2,w15,w0,w3,w5],[w10,w17,w6,w2,w0,w3,w5],[w10,w6,w2,w0,w3,w64,w5],[w28,w10,w6,w2,w0,w3,w5],[w10,w48,w6,w2,w0,w3,w5],[w10,w39,w6,w2,w0,w3,w5],[w10,w6,w2,w0,w3,w5,w54],[w109,w10,w6,w2,w0,w3,w5],[w10,w18,w6,w2,w0,w3,w5],[w10,w6,w40,w2,w0,w3,w5],[w42,w10,w6,w2,w0,w3,w5],[w10,w6,w81,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 150) (nx := stop_x_6) (decHints stop_P 1122 [14757352028425774459,11212562305988485216,459613638005514464,11810265644397618718,1547967434315400676,13976859599897163279,1005505584245218172,1290162605968713604,4677467644132017294,16102442627904833024,8351217959758101312,16645561177361092087,435083008308682324,8769044134453503840,8465468643176988958,14395481643783729841,6919622697208397319,8138293827190775963,2264018555231757025,16174482352401023976,16289236237854105713,3323673983474966023,2163101463987758560,16726108296749115423,6775700282565730048,5333667362063609862,17828140088920326367,13107478941515835296,13186792671121186169,3331268712261333461,8878764202496048731,6320346787069300389,11749333166441836778,21708170044959385,10686654491570132,3555433706231865572,11597307374298076539,700786805908911337,5701072728493322243,20834206057790995,2180271145958328623,1089501466699346167,16555539120440082684,1944784569913576976,1010905189984111375,1361125834150383735,424465313087956014,12706067580769799739,4259877550256304099,12913242844867453470,4970343089563111677,5381151622287135556,18283967816408933546,5345281182278754080,1919364578606452558,12335265186673910692,11593374831703286110,11538127931317330958,3794725670787312398,16865499713738305812,1463422550088408896,11073840294365360945,4747091100054825530,4908385607453061345,286722142454985913,1242745115405247508,11428131904366460702,17434525917007514636,8140794803991289363,2243061119508137743,17536786159149137680,6193152411036737861,9587594382643143393,1383813041143550286,3104363458022283806,13920243685794914078,2176343413345693500,3182976985404748587,1869450361776968516,3611633951724188340,17600316644674040607,14127596637175891009,3113132294680130626,5421015495416656143,2247687576632962123,3653648737301587445,4376461859911235103,14174163815091058495,5827392142541144898,17358233119700487757,16083217516443394435,17488237305856212560,3755766736280044562,16229072181603025171,9159786241126932032,5409153378298433043,1346881399109392479,1022848113478342271,12876121511523008735,16359871687944140786,4176039028334866706,12982800499481725764,1589191106458153650,16435339232041787892,4997447027206890480,16365559937269746635,3842347576144950457,3155839946235759377,3842349712458073118,1035088733027458835,14119722844967723699,17537262368530388267,3544668467299038733,290664929]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w10,w6,w0,w3,w5,w20],[w11,w10,w6,w2,w0,w3,w5],[w11,w10,w6,w0,w3,w5],[w10,w6,w2,w0,w8,w3,w5],[w10,w6,w2,w0,w3,w5,w134],[w43,w10,w6,w2,w0,w3,w5],[w47,w10,w6,w2,w0,w3,w5],[w17,w6,w2,w125,w0,w3,w5],[w112,w17,w6,w2,w0,w3,w5],[w16,w1,w17,w6,w0,w3,w5],[w1,w17,w6,w2,w83,w3,w5],[w1,w6,w2,w83,w3,w5],[w48,w1,w17,w6,w2,w0,w5],[w1,w283,w6,w2,w0,w3,w5],[w101,w1,w6,w2,w0,w3,w5],[w1,w17,w6,w2,w0,w64,w5],[w1,w17,w6,w0,w3,w5,w20],[w11,w1,w17,w6,w0,w3,w5],[w1,w17,w6,w2,w0,w8,w5],[w47,w1,w17,w6,w2,w0,w5],[w1,w39,w6,w2,w0,w3,w64,w5],[w109,w1,w6,w2,w0,w3,w64,w5],[w11,w1,w6,w0,w3,w64,w5],[w1,w6,w2,w0,w3,w168,w5],[w1,w6,w2,w0,w3,w215],[w1,w6,w2,w0,w3,w67,w5],[w1,w6,w2,w0,w3,w67],[w28,w48,w1,w6,w2,w0,w5],[w28,w1,w6,w2,w0,w3,w5,w54],[w28,w18,w1,w6,w2,w0,w3,w5],[w11,w28,w1,w6,w0,w3,w5],[w28,w1,w6,w2,w0,w8,w5],[w254,w1,w6,w2,w0,w3,w5],[w1,w6,w104,w2,w0,w3,w5],[w48,w1,w6,w40,w2,w0,w5],[w42,w48,w1,w6,w2,w0,w5],[w48,w1,w6,w0,w3,w5,w20],[w11,w48,w1,w6,w0,w3,w5],[w39,w6,w2,w301,w0,w3,w5],[w183,w39,w6,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 150) (nx := stop_x_6) (decHints stop_P 1190 [10721664429696041185,17600429354959249908,16505289194826188301,6850476351197416944,1012207158581574846,12876121511523398721,3513022480025769970,1217394758523368750,17956813871275650572,3337721417208766054,17528277373325393420,8036667208882918275,16555548198358808038,3653182246303537907,17978235534449964084,17406190269279031244,9161161377966322984,503909800417626364,12758946994528767788,16795067837800583858,12745516021845859856,4688501615337804466,5409198342279349135,16672571209552047179,16569052105664541362,3116819771380592865,12624347203791701022,1568010314446058172,17504562333807946657,15797975612094598133,7186894209653748603,12746935900074861358,12818163963983148653,10812578310476657458,7142252587371414558,12746935387995300654,1021018806438178610,6980301825676143408,3459624760438027835,16423207250332717286,1011180381428999008,3595620932303138403,1081706459738453177,9683689189938528504,432601764093552899,16144915273143969888,6980354023048144449,8877812382277312060,11212717371697619765,6081607850107744259,10877993371662618693,215344911598487648,16768646655290364406,4011148182230770,13019038026509107,18281576494711246467,1011498337072765729,16087104937463637572,1919630972741878384,2177421026367467315,16096767819626394928,7164385943347921776,6981424059676561694,14287229833631108894,7812784745235908716,16594598946534396134,16587586349701133953,2237833681261829762,16935271166105759998,17628793196139057387,10884624861388398401,16208463855268154024,4928642249598747663,5333739302735086560,588612186918110597,1010314326257320257,3450148680067055848,1260451411213530544,6097964039024809696,3544670124926281812,9430637436062940991,11745667145877980303,7971899326780849935,4554793074165427112,16999766987858905151,1004307175092208864,3460141269662302375,3473277238838878017,1328807361956606831,3931420507631432456,3521871713858071566,229696826690047491,18000662624114630990,440790153687138460,2234032817087318992,8015268762173338608,472656908616121002,16207048023560470286,4995306154785836610,16591266093609518772,10049216522633309760,15496305844670129477,28768045005369567,10024555386715003750,16457248212154345022,16159162042259883012,16162929781271588417,1026906764275171392,5901540996071449312,2242338724854497477,14930296173475824639,3524253877072802109,4018123544106045742,1023135283248742190,2285356049]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w173,w1,w39,w6,w0,w3,w5],[w100,w1,w6,w2,w0,w3,w5],[w18,w1,w39,w6,w2,w0,w3],[w1,w39,w6,w2,w0,w3,w54],[w1,w39,w6,w0,w3,w5,w20],[w11,w1,w39,w6,w0,w3,w5],[w11,w1,w6,w0,w3,w54],[w1,w6,w2,w0,w8,w3,w54],[w1,w6,w2,w0,w59,w3,w5],[w1,w6,w2,w0,w59,w5],[w172,w1,w6,w2,w0,w5],[w1,w6,w2,w0,w211,w3,w5],[w109,w18,w1,w6,w2,w0,w3],[w18,w1,w6,w0,w3,w5,w20],[w18,w1,w6,w2,w127,w3,w5],[w1,w6,w2,w127,w3,w5],[w1,w103,w6,w2,w0,w3,w5],[w18,w1,w6,w81,w2,w0,w3],[w11,w18,w1,w6,w2,w0,w3],[w11,w18,w1,w6,w0,w3,w5],[w11,w18,w1,w6,w0,w3],[w18,w1,w6,w2,w0,w8,w3],[w43,w18,w1,w6,w2,w0,w3],[w1,w6,w2,w95,w3,w5],[w1,w6,w194,w2,w0,w3,w5],[w11,w1,w6,w40,w0,w3,w5],[w1,w6,w40,w2,w0,w8,w5],[w1,w6,w2,w0,w3,w96],[w1,w6,w2,w0,w3,w60,w5],[w1,w6,w2,w0,w3,w60],[w11,w42,w1,w6,w0,w3,w5],[w42,w1,w6,w2,w0,w8,w5],[w1,w6,w0,w8,w3,w5,w20],[w1,w6,w0,w8,w3,w20],[w43,w1,w6,w0,w3,w20],[w1,w6,w2,w0,w86,w3,w5],[w11,w1,w6,w0,w3,w166,w5],[w11,w1,w6,w0,w86,w3,w5],[w11,w1,w6,w0,w8,w3,w5],[w11,w47,w1,w6,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 150) (nx := stop_x_6) (decHints stop_P 1127 [14978113724170319073,17503273535168429885,220677779018027876,18388021374729424944,9670171736372606482,16433919713708764150,5203433500224790065,1397060584520999694,17901266533436246159,436444810287453492,1005444119748166752,3560996972071031064,1049869867692779790,16227346963510812675,3761689016252493983,16250660562580950852,9815303138337035872,6994123664327238033,5183928932758133142,4637400426075612385,3126309105402070592,14512293488035380752,1711312975146392038,5012302006767541054,7269361882042045921,16171982089757312713,6583099468535435375,1693157832190202336,10484717495529462590,17599522117362714081,1734309027069878664,292333770210010126,1433295544855691328,7946125514373632228,16735495248194506313,9839230551163694658,17307303377826958148,10285857068941864838,9503925092860867732,17772875659275939563,689103532448564882,4039152175650177860,2009764404536276548,1014491965083816260,10250491880279641620,1016000975482327827,3701965959067504916,16722290795119485937,4912886722824239282,1244138673288636723,16736643812823711636,4702114836657730624,9852051019598672193,10285859571232702945,10058774645664055310,4050265859220355855,5659824012976885640,14521960455911737361,6582874693333583558,3451089094993220497,16178727966888394992,1014773447316201629,5405175831398995891,3328689256025612363,16501245238944207072,3319160415955484208,6980406669007184128,16179203977371476242,16586197643546773184,14263428945119940865,423723218565607393,9086996577798590878,7268951718308817707,1143997181059129516,215816359886172464,447670416465472299,1504461671401045950,5899735166484355776,3535341190308048910,16212992056485621845,1549483887602954498,2188800593777308337,3319767624850497808,5220198935881397494,690755009356306438,80622512156709262,17792522007019720974,18158161174704602040,16937481223658483558,16234914595794116843,7929961421614435851,12961878636629491935,14284863946639029685,3110718591458172426,16278244420602618112,1216058260008734257,17366409032543836238,1397866791777198583,135389526369298824,14929737382652610801,7881837594815718961,2143433051741372054,1504255465994846593,20755446691313]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w6,w2,w0,w8,w3,w63,w5],[w30,w6,w2,w0,w8,w3,w5],[w1,w6,w2,w0,w8,w3,w68,w5],[w1,w6,w2,w0,w3,w68,w5],[w46,w1,w6,w2,w0,w8,w3,w5],[w46,w1,w6,w2,w0,w3,w5],[w1,w6,w0,w8,w3,w87,w5],[w19,w1,w6,w2,w0,w3,w5],[w19,w1,w6,w0,w8,w3,w5],[w19,w1,w6,w0,w3,w5],[w1,w6,w2,w8,w3,w29,w5],[w1,w6,w2,w3,w29,w5],[w1,w285,w6,w2,w0,w3,w5],[w256,w1,w6,w2,w0,w3,w5],[w1,w6,w193,w2,w0,w3,w5],[w1,w191,w6,w2,w0,w3,w5],[w1,w6,w287,w2,w0,w3,w5],[w1,w284,w6,w2,w0,w3,w5],[w1,w6,w123,w0,w3,w5],[w1,w2,w95,w4,w8,w5],[w47,w1,w2,w95,w4,w5],[w1,w2,w317,w4,w3,w5],[w1,w2,w306,w4,w3,w5],[w1,w2,w0,w321,w207,w3,w5],[w1,w2,w0,w4,w8,w96],[w11,w1,w2,w0,w4,w3,w60],[w1,w2,w4,w3,w214,w5],[w19,w1,w2,w0,w4,w3,w60],[w1,w2,w4,w3,w60,w214],[w42,w1,w2,w0,w4,w86,w5],[w42,w2,w0,w4,w8,w63,w5],[w30,w42,w2,w0,w4,w8,w5],[w42,w1,w2,w4,w8,w29,w5],[w251,w1,w0,w4,w3,w5],[w1,w2,w0,w318,w161,w3,w5],[w1,w2,w0,w161,w8,w3,w5],[w74,w1,w2,w0,w4,w3,w5],[w30,w2,w0,w4,w8,w3,w20],[w74,w1,w2,w0,w4,w8,w3],[w1,w2,w4,w3,w213,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 150) (nx := stop_x_6) (decHints stop_P 967 [17073937753969063759,16253914402018916598,6997380926974185314,2198206781453912937,2187667628062828465,4864414565001823761,10037663651298950134,3353977700933291915,1242597732975688847,17618335025435833318,10961189540478693484,16453817973379960851,3335621270015435872,4725472402115834944,9286242180735959297,7149497337142903114,2294865206947471238,9579688000939249897,3459627836875278736,2274872026719992019,17739148139006729721,7257583734942164556,16162117825262521840,16221404273815478551,3328441819114524211,677147627943236832,7029896874296238350,17908112909810257761,17922277604060455788,77666756357491688,12928483650780008718,4046275959415606,2952906010513896977,14321497461393637633,13544605081124471558,7944125386073382408,9686274550967003497,7977684252977724668,657084157818265736,136807360817426102,14970017820638649931,16179294369402454127,7502539996299519152,3522099774376567046,1013313428927677875,1170446488875753728,16445162380578586638,1441258069561515623,3522192810664061230,218864778278214575,1377562786232721760,12988384512418520595,16581694065930935814,12890150086699668305,460211807593913858,3315153944423895856,3882220724137582085,16347516539450034193,2314322923500200113,71505504813191166,2346345377325691362,16266484949133025694,1765493533963922306,2161131065780232198,9286226765819142632,1010179608137115118,18305763035084665521,3089664928613550850,7634129280518783086,11486990223631769630,5832705441244651526,14323894199156403166,1238036763682322614,1361841063561978144,1216729609234800929,7354627440092522014,13803404814420181471,2173903941904758968,2355583131532585762,16162964343961751310,16190456045240209504,5877443135756607016,2189949948351864900,10439168982109274336,7268821942059786577,2163382590936311220,6583097128613105243,17730128437311561984,11491492517857601805,11496435721191089703,1233425414555066599,1067002160983711968,16190968499026272798,30997461372304909]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w1,w2,w4,w165,w213,w5],[w11,w1,w192,w0,w3,w5],[w1,w2,w153,w4,w8,w3],[w43,w1,w2,w153,w4,w3],[w19,w2,w0,w4,w3,w63,w5],[w2,w4,w3,w63,w29,w5],[w30,w2,w0,w4,w3,w87,w5],[w30,w19,w2,w0,w4,w3,w5],[w30,w2,w4,w3,w29,w5],[w1,w2,w0,w129,w8,w3,w5],[w19,w1,w2,w4,w3,w29,w5],[w225,w1,w2,w0,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 150) (nx := stop_x_6) (decHints stop_P 216 [279796014097936864,1049354098050428448,279890285679357922,1010462309956585726,11385187687624355809,11390140703816694562,9941871261638398178,801113311230026018,1301053000055329534,10511135732122336062,16225109446931193408,7183840543382791744,2501293163050104331,18117802060910046818,13182632642662687414,18198895393732046609,2731629956279967350,1809868286849412894,39994050712920801,9297198879426348214,2209561963831504750,18059261119548096994,16230563088086769640,639704716935750149]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 172 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w1,w6,w53,w0,w3,w5],[w1,w2,w149,w0,w3,w5],[w1,w2,w150,w0,w4,w3,w5],[w1,w2,w150,w0,w4,w5],[w223,w1,w2,w0,w4,w5],[w1,w2,w304,w0,w4,w3,w5],[w135,w1,w2,w0,w4,w3,w5],[w1,w2,w53,w0,w4,w8,w3,w5],[w1,w280,w2,w0,w4,w3,w5],[w1,w2,w0,w4,w3,w5,w108],[w1,w281,w2,w0,w4,w3,w5],[w44,w1,w6,w0,w3,w5],[w44,w1,w2,w0,w4,w8,w3,w5],[w1,w2,w0,w4,w3,w336,w5],[w217,w1,w2,w0,w4,w3,w5],[w1,w2,w0,w4,w3,w5,w345],[w1,w279,w2,w0,w4,w3,w5],[w1,w2,w0,w4,w8,w3,w5,w133],[w1,w2,w0,w4,w8,w3,w133],[w43,w1,w2,w0,w4,w3,w133],[w1,w2,w0,w4,w333,w3,w5],[w278,w1,w2,w0,w4,w3,w5],[w144,w1,w2,w0,w4,w8,w3],[w43,w144,w1,w2,w0,w4,w3],[w6,w2,w15,w0,w3,w5],[w10,w6,w2,w0,w3,w5],[w1,w17,w6,w2,w0,w3,w5],[w1,w6,w2,w0,w3,w64,w5],[w28,w1,w6,w2,w0,w3,w5],[w48,w1,w6,w2,w0,w3,w5],[w1,w39,w6,w2,w0,w3,w5],[w1,w6,w2,w0,w3,w5,w54],[w109,w1,w6,w2,w0,w3,w5],[w18,w1,w6,w2,w0,w3,w5],[w1,w6,w40,w2,w0,w3,w5],[w42,w1,w6,w2,w0,w3,w5],[w1,w6,w81,w2,w0,w3,w5],[w1,w6,w0,w3,w5,w20],[w11,w1,w6,w2,w0,w3,w5],[w11,w1,w6,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 172) (nx := stop_x_7) (decHints stop_P 1640 [17317360631936430565,15526403600986083001,11598991952269221470,16503161402307325445,1060894511900549045,2285873642302627435,14996461741892568845,3315247469200944655,16550202927175566562,3283369320082571599,2483454710315360288,58517924844819063,18333020546522943083,2315544137756042512,1038932808281782030,17798470209289221090,1041148111343192589,11598652366008025115,8277631967963721323,2026186516029562654,13898602013763158240,508749466913670372,2450775202376126382,14554683480687447557,8133536227369099269,8139658861254598670,5909120995587902,16527689355257701298,7732155955951632431,13344001950242431550,3331289794297615078,8074926342143410663,9215802098781682447,7714138542604815905,16293578162474377774,3341586146192176829,8885137174292459471,17298232439422832574,18234892432248463120,46620253514325756,14336034937272028219,2442004398389572133,13236351138189220622,13899152621054439971,8054391133175526116,5637114799981980604,18325277785908833391,792159516296929798,13898704506937468592,16023493488106414305,16263099578677507840,1016442316071173718,1038960292765834866,5757040881129364258,7754672886784321201,13898691183983452718,10242002149974352321,2667817775844560869,16658295082124520117,12870789796660919085,11592110283524017654,13839530556094094890,18355434091079512804,13707638904285182723,15047572483158445554,16657327787130074912,16407149022545241018,2370333756643766335,16406806841903867182,16407143665052132086,16301688345520747046,12836353711792869487,10368779628846392243,13394333366580208561,16292661035366744291,13483279472405767097,6782952875531058142,1025675177333231163,18203794957909306912,6248381224229722637,18171939773450517371,5845425002764050416,16565072744475283294,16502298575856616700,2174128362118703024,17473761990796374335,6070639181719355221,2247563529905197103,17743993364557999188,14724061429624523857,18283714801932050380,15835202668483038386,922324009784971227,1012673083050147008,8500912634354037747,796560892501424463,17902785520574329135,9651230034300406839,10732087148370952416,16165656877772955678,8642663218164962547,16186570216194420127,11506027801303809698,603251515438264493,16161834981504413502,16179164618372149359,34756791004029040,16183676250261348492,18045907189423384561,17429114124459969077,17789303521399995046,18077514321924927669,6087602123681816789,12978818563707483224,17909710675557806095,4620487368363243554,5710581115946681439,18261894619216249066,16146241001534472406,2208153636154947056,7962091520272688624,3350935748290703231,6872763577003872635,2879506410414376895,1087072925495382241,3523934185155663894,17888009581495044527,2293450048451119251,4134164749605726666,11489760136699940728,16426643180993610223,6192978483806707591,2164818890661605345,11669925153861295942,8101850869287023335,14846950114337912126,16702434550368123127,8871657323494045442,11173001594979252091,16711434242254897383,13599748265019907600,17503068041197263603,17761758977281157114,8881627860727975450,17615644223634899175,17667353010881695393,9260016027359491357,17434641203340717952,1499967295263609332,18023302303877175316,16704968445988970066,1043841422718401264,2014392696465510207,3961001990523699823,13827532937127890824,10127564979722685440,10326197075014186720,16142290908752064006,8716682083115720816,10092021067333653728,17635815177913363973,15334844576212051291,136652215279382020,16509642696374534062,16649416879968166385,579198195286693552,52933235304200320,8074514668406288615,8495401940835950446,16515247275710275598,9151393541545197599,16166268247022708990,18208298546038945650,14115689139488329624,8474664540396023387,17802167369180551982,18326007931581494813,6918384145709972484,5962577782092919527,16149435366617038606,16425168530458369650,8700796639485552343,7877955788385619029,17430850173437021214,17862401471597395799,11238142236654565126,704375]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w1,w6,w2,w0,w8,w3,w5],[w1,w6,w2,w0,w3,w5,w134],[w43,w1,w6,w2,w0,w3,w5],[w47,w1,w6,w2,w0,w3,w5],[w1,w40,w2,w95,w4,w3,w5],[w1,w2,w95,w4,w3,w5],[w1,w194,w2,w0,w4,w3,w5],[w1,w2,w0,w4,w3,w5,w346],[w216,w1,w2,w0,w4,w3,w5],[w252,w1,w2,w0,w4,w3,w5],[w11,w1,w40,w2,w0,w4,w3,w5],[w1,w40,w2,w0,w4,w8,w5],[w47,w1,w40,w2,w0,w4,w5],[w1,w2,w0,w207,w3,w5],[w1,w2,w0,w4,w3,w337,w5],[w218,w1,w2,w0,w4,w3,w5],[w1,w2,w0,w4,w3,w5,w96],[w1,w2,w0,w4,w3,w96],[w1,w2,w0,w4,w3,w60,w5],[w1,w2,w0,w4,w3,w60],[w42,w1,w81,w2,w0,w4,w3,w5],[w11,w42,w1,w2,w0,w4,w3,w5],[w42,w1,w2,w0,w4,w8,w5],[w1,w286,w2,w0,w3,w5],[w1,w2,w0,w4,w3,w5,w344],[w1,w2,w295,w0,w4,w3,w5],[w11,w1,w81,w0,w4,w3,w5],[w250,w1,w2,w0,w4,w3,w5],[w1,w81,w0,w4,w3,w5,w20],[w1,w2,w0,w161,w3,w5],[w1,w2,w0,w4,w8,w3,w5,w20],[w1,w2,w0,w4,w8,w3,w20],[w43,w1,w2,w0,w4,w3,w20],[w1,w2,w0,w4,w165,w3,w5],[w1,w2,w0,w4,w165,w5],[w224,w1,w2,w0,w4,w5],[w11,w1,w2,w0,w4,w3,w166,w5],[w11,w1,w2,w0,w4,w86,w3,w5],[w1,w2,w0,w4,w86,w3,w5],[w11,w113,w1,w0,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 172) (nx := stop_x_7) (decHints stop_P 1459 [2093632932990349660,17372556422457462545,1259807185039607581,1026182000707244040,17758220632313489136,17880127094264029131,17902810691639640167,17293909988572332086,387538249171559864,17982600017028843407,16644863378855819176,1040349030664434127,16236587030271652576,17503061883769647279,9079792572714911773,16649249163124279271,1014015661393897298,8575108345803014623,359749480579391549,9225639414260366671,3094728439313145464,8277649614763356640,16163665835052936990,418568704185206704,16086204813002278190,1521966045265334720,18095183895533248526,610099075617054897,2440988415488606174,16285031783685223904,3315247469200940547,4327387367342998754,2449995477860354816,9292772665102175755,137376284264161326,12732274289677107742,5828358241803629088,17366409177134182994,16293606688615779341,16327833368649534679,2904555844016421889,3352068246994018366,65389059807256800,18303174111834989102,2729280201887638022,12114103236652049710,16072826661283573259,81030716606785216,18305638113111870987,16152125196766046977,3449790445408635381,3324747301232410145,16285049772854505952,2796736127512370768,16068859001296707616,8939073243150284736,1161387615531958357,16293668911100510431,3326947236112392946,13645379573245935643,15532841576536625634,13619133783773159915,16006330465729257486,963210540023154223,562719072659901755,2328325969779221038,3317376780323513630,17832989944786426743,11169683424419752973,1040580134316149168,62575748856051170,3152764992373514423,12541119511037877762,16406646910480424962,9112617887268368,16706374513820921634,16216905309324736258,1289069560276597505,2231238671216009246,8277628212689662432,10311869817763770551,12740933691389370813,16333189216234352851,5474074632666293170,57743112853790333,65249567975801058,4332513976859537982,9018096385640166114,1025415451940741774,16150141025745247869,17303357664890976209,16091628512724451576,210558670388265105,2162261213678391840,7622838112135159410,2163173563201255230,2585117253856948850,2442426735114903582,8070986852730347010,14186354566736977392,1035422333944097739,1008736907376443615,1025421521618854140,8453060903480328736,1275213418241683470,2571788143600840734,2157453824319503117,4268048208135171897,152652863910506720,1032714129309324896,16271750664409796848,40502770044063525,11408311793997618075,793319514483159776,5769078268189868542,8134066245424130302,16184540339521417767,18307167563683458594,6693085767892328963,12745750866269442274,16213494731213049382,4603292350513348927,2159730412774162000,7936439160999555161,16143998045522907733,3340264000099235698,2401071735818916319,17704460644684845279,803294557543029656,8727404218856169483,617519827405053531,16150383382174396942,16136040781222112182,18303442321832211408,15050848723710765827,16188503254189868771,1979136324231700918,16552909353036682720,16099808260065721858,2162340112683109265,1512734966308274658,16072381557142913200,5972467043761644752,12685793899503083614,1009898330675612416,6570206502358279607,7926966488369492447,136710942353378907,17703897877545688608,3317752041565805451,12613187345233667506,2163947370663780836,1018346435162010799,2418959726648806693,12826263836332793870,2789384034040291328,10511250901453956271,4493908391677329013,173898405568082]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w11,w1,w2,w0,w4,w8,w3,w5],[w11,w47,w1,w2,w0,w4,w3,w5],[w1,w2,w153,w4,w3,w5],[w1,w192,w2,w0,w3,w5],[w1,w291,w2,w0,w4,w3,w5],[w113,w1,w2,w0,w4,w8,w3],[w43,w113,w1,w2,w0,w4,w3],[w1,w2,w0,w4,w8,w3,w63,w5],[w2,w0,w4,w8,w3,w63,w5],[w2,w0,w4,w3,w63,w5],[w30,w2,w0,w4,w8,w3,w5],[w1,w2,w0,w4,w8,w3,w87,w5],[w19,w1,w2,w0,w4,w8,w3,w5],[w19,w1,w2,w0,w4,w3,w5],[w1,w2,w4,w8,w3,w29,w5],[w1,w2,w4,w3,w29,w5],[w43,w1,w2,w0,w4,w8,w5],[w1,w2,w0,w4,w8,w5,w134],[w1,w294,w2,w0,w4,w3,w5],[w1,w293,w2,w0,w4,w3,w5],[w43,w47,w1,w2,w0,w4,w5],[w1,w123,w2,w0,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 172) (nx := stop_x_7) (decHints stop_P 874 [16285049629266624023,16078222657065193073,6583026759974213328,803560610008000338,17325596316333879838,4493309161648916765,208769633658164704,16149914541830920962,12685234218077380642,2483491103491698176,18325983740736475615,2842369507949391880,16318562377452616165,153124753321885269,11398012535406125614,1957624279880687675,3305710459078848480,16167396959305719870,16071061658442710560,11385187685896163217,2454826923929612769,2171774157166758945,9095899815681403873,16333167038022612658,5697248396090519832,2670108906428505591,16222689195748008415,16288177396736994227,1004930682492756144,16667583287069376125,1018866720356183598,4260602819002781669,1305571356332659038,13712350714579014177,2201431125430362706,16072821390511437231,10511188378066559649,16550462727313624611,2639636223011786273,3235184382786982111,5625605192643061182,153239995073230511,11387829112176247358,12683721904757321538,2171263666457033989,5484857542865584560,2210142276001352721,2368930905069592800,2157956430250844462,14614110063103291962,14781445521402760746,16916152201090047474,12349399704660827682,6821861401567428834,10315337579395932194,16919140690361916207,13811447153175953441,2368928788823997134,3314907436643975182,4824167152166642295,2356560230435829259,17456781299626937102,16307802397124741661,3004149574162776000,16943828086081102303,2314832358096445982,9088511106938059822,13887325213905009724,18430384109135798767,802747639926815788,14105468313873949195,13177727018521533987,16329508982964429029,16311487007869242993,16325003422344547953,16306983396186725895,1043394815340973681,16164512501679055360,2306447606895992912,215610803058212354,8074389083799805986,2472121113149180686,16676268329502908896,49590654507999268,10264301693935214603,7929447472684473842,16213494124960030299,373247572531937407,16318549021038808414,1009490233859730945,209821766618406405,12991219558646350]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 102 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w1,w2,w53,w0,w4,w3,w5],[w44,w1,w2,w0,w4,w3,w5],[w1,w2,w0,w4,w3,w167,w5],[w143,w1,w2,w0,w4,w3,w5],[w1,w2,w0,w4,w3,w5,w133],[w144,w1,w2,w0,w4,w3,w5],[w1,w6,w2,w0,w3,w5],[w1,w40,w2,w0,w4,w3,w5],[w1,w2,w0,w4,w3,w338,w5],[w42,w1,w2,w0,w4,w3,w5],[w185,w1,w2,w0,w4,w3,w5],[w1,w81,w2,w0,w4,w3,w5],[w1,w2,w0,w4,w3,w5,w20],[w11,w1,w2,w0,w4,w3,w5],[w113,w1,w2,w0,w4,w3,w5],[w1,w2,w0,w4,w8,w3,w5],[w1,w2,w0,w4,w3,w5,w134],[w43,w1,w2,w0,w4,w3,w5],[w47,w1,w2,w0,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 102) (nx := stop_x_8) (decHints stop_P 1008 [4515945682071994027,2304504751337447163,1070866012376854460,13681862884377678047,12821131145023178223,2237968082211217649,6840138741806124493,16911278011678809851,1010484099592152304,17356977580445556507,14114386316890234754,5719377045893278397,17244105208520225023,2071926236768036081,13105579373525416732,18315592059156585146,16913518955546417921,12758431778506727856,1032138919095718625,16505318104808613371,12686610604969283824,18006764458533081834,5886699188520902157,1005341548786658270,16284427880153349758,3403379514435292687,12560797424301265851,17358556377708617951,6642543719417753101,1145509758198868661,16924773203288388528,140108288795479541,1035581055999245115,8887771932493437983,16073060474257364917,4540753430455643360,1005005605269611505,5845482372830543566,17068888131534779455,10444990211704173045,17329658119884658091,17416935955765300231,63531306388223330,573715305948188239,369173058782399550,2163767441506760287,5828138756196360076,9164264391002420517,17417741450688905440,4475195936262265744,16262533365270250469,18113392925407046130,16263482652807523999,13452728060299937264,3386159298059485617,12746679043336375835,7490015824934597089,2183466520277833599,12633633854827245339,1954084173871439955,5550024590005220654,1949775024514538254,5900201767032737054,18157139663984320446,1033793098374115813,1950901253237004671,1986361080667898341,8456269035584687899,5917338615405602219,3437362895029203167,5664440814097288999,5959935880238092786,2443696614332599029,6319667131653133813,16311646761535020700,16955845868715572817,1059736031686770258,16955892407888999136,15420243739559034711,6871506770023877695,8463096957661556318,8776178095062377899,2266695753452944975,5805131062235097078,7858202919704145742,2194081920465047029,6858626136675463100,6849508513737760599,12636744718289595343,17721910542310504313,18157139668363173843,16508804602521580005,17722069040640633072,2842369510174821872,5547674018177541106,2369971753847147535,5497992427439624107,2243385367785553327,4404024491169865982,17720245197904007967,17415903815363817466,4551362154738950819,861247214014555102,17166912607224549855,17506603227676619506,13842939900324852274,17356622820929680305,1993725155106468295,17027882576328394030,13075232910336975281,8223039719872680161,1985821297513579047,1953241471178469918,14605766322649415487,5933318728964657745,15344395144409848823,17356606999046058574,2444697163367827321,17302591874265127707,2444697317573336597,17325197283576388379,17449040770311044629,13046395024602935858,8002363622082392289,1016457470290223539,17564849690494508027,12820375047659104781,17428977428352147937,12767453287267176369,12748317257930645985,16942290210510467809,653517238]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 19 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w1,w2,w0,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 19) (nx := stop_x_9) (decHints stop_P 42 [1043421957015216043,13752507661539180459,1725414871562690810,9435709710030863647,17370103370386307375,1107348903301160471,966336127229]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3746943581694513236
def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [11]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [9, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [17, 10]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 3) (p2 := 15) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130073__k13

theorem PEqualNP.Outside.V_meta_130073__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746943581694513236 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746943581694513236 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130073__k13.upper, PEqualNP.Outside.V_meta_130073__k13.lower⟩
