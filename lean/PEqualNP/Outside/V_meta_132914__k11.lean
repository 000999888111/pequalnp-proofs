import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_132914__k11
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

def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  let children := kidRaw rest a b z ka kb
  children.all (av u c.1 c.2.2.2) && Nat.blt (k + c.2.2.1) (c.2.1 + sumc c.1 children)

theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (_ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  intro k' hk run
  simp only [cutEval, Bool.and_eq_true] at h
  obtain ⟨avAll, hlt⟩ := h
  rw [Nat.blt_eq] at hlt
  have eq : ((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f) =
      (kidRaw rest a b (nb o a b) ka kb).map (RF f) := by
    cases ka <;> cases kb <;> simp only [kidW, kidRaw, kept, Bool.cond_false, Bool.cond_true,
      Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
  have supp : supply u bank (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [eq]
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact av_ok dom hP (List.all_eq_true.mp avAll w hw)
  have bound := projected_bound f (list_run run _ nd rfl) nc hr supp lo
  rw [eq] at bound
  have massBound := sumc_ok dom (kidRaw rest a b (nb o a b) ka kb)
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

def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)

abbrev KwD := Nat

abbrev KwM := Nat

def mkKwM (q : KwD) : KwM := q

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

def hintOK (u : Bool) (k n0 n1 _nl : Nat) (cuts : List (List CutV))
    (_kwms : List (List KwM)) (_perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else
    match get16 nx (Nat.sub i n1) with
    | some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length && kd.all (fun w => mem1 w s)
    | none => false

abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ True ∧ True ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true

def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))

theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c)
    (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, trivial, trivial, h.1, h.2⟩

theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hn1 : get16 (toC16 next) (Nat.sub i (t.cuts.length + t.kws.length)) with
    | none => rw [hn1] at hi; exact Bool.noConfusion hi
    | some s =>
      rw [hn1] at hi
      simp only [Bool.and_eq_true] at hi
      obtain ⟨hlen, hall⟩ := hi
      rw [← kidRaw_fin]
      have hsub : ((kidRaw rest a b (nb o a b) ja jb).map W).toFinset ⊆
          (s.map W).toFinset := by
        intro v hv
        rw [List.mem_toFinset, List.mem_map] at hv
        obtain ⟨x, hx, rfl⟩ := hv
        obtain ⟨y, hy, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall x hx)
        rw [List.mem_toFinset]
        exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
      have hcard : (s.map W).toFinset.card ≤
          ((kidRaw rest a b (nb o a b) ja jb).map W).toFinset.card := by
        rw [List.toFinset_card_of_nodup (kidRaw_nd nk), List.length_map,
          Nat.eq_of_beq_eq_true hlen]
        simpa only [List.length_map] using List.toFinset_card_le (s.map W)
      rw [Finset.eq_of_subset_of_card_le hsub hcard]
      exact hn s (get16_mem hn1)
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

def mapRow (rows : List Nat) (r : Row) : Row :=
  Fin.ofNat 64 (rows.getD (r.val % rows.length) 0)

def eqOnRows (a b : Wire Row) : Bool :=
  (List.finRange 64).all fun r => a r == b r

theorem eqOnRows_sound {a b : Wire Row} (h : eqOnRows a b = true) : a = b := by
  funext r
  exact beq_iff_eq.mp (List.all_eq_true.mp h r (List.mem_finRange r))

def mappedChoices (R : List Nat) : List (Wire Row) :=
  (fun _ => false) :: (fun _ => true) ::
  ((rootsW R).map observe ++ (rootsW R).map (fun w => inv (observe w)))

theorem mappedChoice_sound {R v} (h : v ∈ mappedChoices R) :
    Available true ((rootsW R).map observe) v := by
  unfold mappedChoices at h
  rcases List.mem_cons.mp h with rfl | h
  · exact Or.inr (Or.inl ⟨false, rfl⟩)
  rcases List.mem_cons.mp h with rfl | h
  · exact Or.inr (Or.inl ⟨true, rfl⟩)
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    exact Or.inr (Or.inr ⟨rfl, by rw [inv_inv']; exact List.mem_map_of_mem hw⟩)

def mappedRootsOK (R R' rows : List Nat) : Bool :=
  (rootsW R).all fun w =>
    (mappedChoices R').any fun v => eqOnRows (RF (mapRow rows) w.toNat) v

theorem mkMappedSlice {R R' vs rows : List Nat} {T G d L : Nat} {E'}
    {flip : Bool} (hB' : baseOK G R' E' = true) (hL : LowN true R' G L)
    (hvs : vs.all (fun v => R.contains v) = true)
    (hdom : ∀ r : Row, bit (mapRow rows r) (W d) = true)
    (hr : mappedRootsOK R R' rows = true)
    (ht : eqOnRows (RF (mapRow rows) T)
      (if flip then inv (observe (W G)) else observe (W G)) = true) :
    SliceProp true R T (d, L, vs, flip) := by
  have properG := observe_proper (baseOK_ok hB').2.2.2.2.2
  refine ⟨⟨mapRow rows, rootsW R', hdom, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨v, hv, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hr a ha)
    have eq := eqOnRows_sound he
    have ea : W a.toNat = a := by simp [W]
    unfold RF at eq
    rw [ea] at eq
    rw [eq]
    exact mappedChoice_sound hv
  · have eq := eqOnRows_sound ht
    change ¬Constant (RF (mapRow rows) T)
    rw [eq]
    cases flip
    · exact properG
    · exact fun hc => properG (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · intro p bank hReach hAvailable
    change Available true bank (RF (mapRow rows) T) at hAvailable
    rw [eqOnRows_sound ht] at hAvailable
    cases flip
    · exact hL p bank hReach hAvailable
    · change Available true bank (inv (observe (W G))) at hAvailable
      have h := avail_inv rfl hAvailable
      rw [inv_inv'] at h
      exact hL p bank hReach h
  · intro v hv
    simpa only [List.contains_eq_mem, decide_eq_true_eq] using List.all_eq_true.mp hvs v hv

theorem lowCut {T E R k z rest c}
    (hB : baseOK T R E = true) (hRoots : R.map xN = z :: rest)
    (ordered : asc (z :: rest) = true) (sound : CutP true R T c)
    (checked : cutEval true k rest z z z false false c = true) :
    LowN true R T (k + 1) := by
  have hz : nb 0 z z = z := by simp [nb]
  have hkid : kidW rest z z (nb 0 z z) false false = (z :: rest).map W := by
    simp [kidW, kept, hz]
  have hn := (asc_nodup ordered).2
  have h := cut_sound sound (o := 0) (a := z) (b := z) (rest := rest)
    (ka := false) (kb := false) (by rfl) (by rw [hkid]; exact hn)
    (by simpa only [hz] using checked)
  rw [hkid, ← hRoots] at h
  exact lowOf hB (by simpa only [rootsW, List.map_map, Function.comp_def] using h)

def expandPacked (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, data =>
    Nat.land data (Nat.shiftLeft 1 width - 1) ::
      expandPacked width n (Nat.shiftRight data width)

theorem packedSlice {R R' vs : List Nat} {T G d L n words : Nat} {E'}
    {flip : Bool} (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : let rows := expandPacked 6 n words
         vs.all (fun v => R.contains v) = true ∧
         (∀ r : Row, bit (mapRow rows r) (W d) = true) ∧
         mappedRootsOK R R' rows = true ∧
         eqOnRows (RF (mapRow rows) T)
           (if flip then inv (observe (W G)) else observe (W G)) = true) :
    SliceProp true R T (d, L, vs, flip) :=
  mkMappedSlice hB hL h.1 h.2.1 h.2.2.1 h.2.2.2

def decodeStocks (dict : List (List Nat)) : Nat → List Nat → List Nat → List (List Nat)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | fuel + 1, head :: data, prev =>
    let common := head / 16
    let size := head % 16
    let indices := prev.take common ++ data.take size
    (indices.map (get16D dict)) :: decodeStocks dict fuel (data.drop size) indices

def stockBlock (dict : List (List Nat)) (width count data : Nat) : List (List Nat) :=
  decodeStocks dict count (expandPacked width count data) []

inductive HintCode where
  | leaf (token : Nat)
  | fork (zero one : HintCode)

abbrev HintStream := Nat × Nat × List Nat

def hintBits (width : Nat) (s : HintStream) : Nat × HintStream :=
  let mask := Nat.shiftLeft 1 width - 1
  let first := Nat.shiftRight s.1 s.2.1
  let stop := s.2.1 + width
  if stop < 512 then
    (Nat.land first mask, (s.1, stop, s.2.2))
  else
    let next := s.2.2.headD 0
    let combined := Nat.lor first (Nat.shiftLeft next (512 - s.2.1))
    (Nat.land combined mask, (next, stop - 512, s.2.2.drop 1))

def takeCode : HintCode → HintStream → Nat × HintStream
  | .leaf token, data => (token, data)
  | .fork a b, data =>
    let (bit, tail) := hintBits 1 data
    if bit = 0 then takeCode a tail else takeCode b tail

def readCodes (code : HintCode) (width : Nat) : Nat → HintStream → Nat → List Nat
  | 0, _, _ => []
  | count + 1, data, prev =>
    let (token, tail) := takeCode code data
    if token = 0 then
      let (n, rest) := hintBits width tail
      n :: readCodes code width count rest n
    else if token = 1 then
      let (run, rest) := hintBits 4 tail
      List.replicate (run + 2) prev ++ readCodes code width count rest prev
    else
      let n := token - 2
      n :: readCodes code width count tail n

def decCodes (code : HintCode) (width count blocks data : Nat) : List Nat :=
  let ws := expandPacked 512 blocks data
  readCodes code width count (ws.headD 0, 0, ws.drop 1) 0
/- Replay all members of a list while threading the certificate cursor. -/

def scan {A H : Type} (f : A → H → Option H) (xs : List A) : H → Option H :=
  xs.rec (fun h => some h) (fun x _ tail h => Option.rec none tail (f x h))

theorem scan_ok {A H : Type} (f : A → H → Option H) (xs : List A)
    {h tail : H} (ok : scan f xs h = some tail) {x} (hx : x ∈ xs) :
    ∃ a b, f x a = some b := by
  induction xs generalizing h with
  | nil => cases hx
  | cons y ys ih =>
    change Option.rec none (scan f ys) (f y h) = some tail at ok
    cases e : f y h with
    | none => rw [e] at ok; contradiction
    | some z =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨h, z, e⟩
      · rw [e] at ok; exact ih ok hx

/- Each pair carries the remaining stock. Its order does not affect a cut. -/

def pairsWith (a : Nat) : List Nat → List Nat → List (Nat × Nat × List Nat)
  | [], _ => []
  | b :: bs, pre => (a, b, pre ++ bs) :: pairsWith a bs (b :: pre)

def pairs : List Nat → List Nat → List (Nat × Nat × List Nat)
  | [], _ => []
  | a :: as, pre => pairsWith a as pre ++ pairs as (a :: pre)

theorem pairsWith_ok (a : Nat) (xs : List Nat) (p : List Nat) {b} (hb : b ∈ xs) :
    ∃ rest, (a,b,rest) ∈ pairsWith a xs p ∧ (b :: rest).Perm (p ++ xs) := by
  induction xs generalizing p with
  | nil => cases hb
  | cons x xs ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨p ++ xs, List.mem_cons_self .., List.perm_middle.symm⟩
    · obtain ⟨r, hr, hp⟩ := ih (x :: p) hb
      exact ⟨r, List.mem_cons_of_mem _ hr, hp.trans (List.perm_middle).symm⟩

theorem pairs_ok (xs p : List Nat) {a b} (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    (∃ r, (a,b,r) ∈ pairs xs p ∧ (a :: b :: r).Perm (p ++ xs)) ∨
    (∃ r, (b,a,r) ∈ pairs xs p ∧ (b :: a :: r).Perm (p ++ xs)) := by
  induction xs generalizing p with
  | nil => cases ha
  | cons x xs ih =>
    have ha' := List.mem_cons.mp ha
    clear ha
    rcases ha' with rfl | ha
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hne
      · obtain ⟨r, hr, h⟩ := pairsWith_ok a xs p hb
        exact Or.inl ⟨r, List.mem_append_left _ hr, (h.cons _).trans (List.perm_middle).symm⟩
    · have hb' := List.mem_cons.mp hb
      clear hb
      rcases hb' with rfl | hb
      · obtain ⟨r, hr, h⟩ := pairsWith_ok b xs p ha
        exact Or.inr ⟨r, List.mem_append_left _ hr, (h.cons _).trans (List.perm_middle).symm⟩
      · rcases ih (x :: p) ha hb with ⟨r, hr, h⟩ | ⟨r, hr, h⟩
        · exact Or.inl ⟨r, List.mem_append_right _ hr, h.trans (List.perm_middle).symm⟩
        · exact Or.inr ⟨r, List.mem_append_right _ hr, h.trans (List.perm_middle).symm⟩

abbrev PackedWire := Nat × Nat × Nat × Nat

def packWire (P Q : List Nat) (w : Nat) : PackedWire :=
  let N := Q.length
  let u := packU (2 ^ N - 1) (2 ^ N) w (P.map (Nat.pow 2))
  let v := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N P.length)
  (w,u,v,Nat.xor u v)

def restMask (f : Nat → PackedWire) (xs : List Nat) : Nat :=
  xs.rec 0 (fun x _ ih => Nat.lor (f x).2.2.2 ih)

theorem restMask_ok {P Q : List Nat} (f : Nat → PackedWire) (xs : List Nat)
    (hw : ∀ w ∈ xs, (f w).1 = w ∧ WInv true P Q (f w)) :
    KMaskCov true P Q (restMask f xs) xs := by
  induction xs with
  | nil => exact kmCov_zero true P Q
  | cons x xs ih =>
    obtain ⟨e, hx⟩ := hw x (List.mem_cons_self ..)
    have h := kmCov_single hx
    rw [e] at h
    exact kmCov_lor h (ih fun y hy => hw y (List.mem_cons_of_mem _ hy))

def phaseMask (o : Nat) (a b : PackedWire) : Nat :=
  Nat.xor (nb o a.2.1 b.2.1) (nb o a.2.2.1 b.2.2.1)

theorem nb_bound {o a b K : Nat} (ha : a < 2 ^ K) (hb : b < 2 ^ K) :
    nb o a b < 2 ^ K := by
  unfold nb
  cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
    simp only [Bool.cond_true, Bool.cond_false] <;> first
      | exact Nat.and_lt_two_pow _ hb
      | exact Nat.or_lt_two_pow ha hb
      | exact Nat.xor_lt_two_pow (by assumption) (Nat.and_lt_two_pow _ hb)

theorem nb_bit (o a b i : Nat) : (nb o a b).testBit i =
    (bif Nat.beq o 0 then a.testBit i && b.testBit i else
      bif Nat.beq o 1 then a.testBit i || b.testBit i else
        bif Nat.beq o 2 then a.testBit i ^^ (a.testBit i && b.testBit i) else
          b.testBit i ^^ (a.testBit i && b.testBit i)) := by
  unfold nb
  cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
    simp only [Bool.cond_true, Bool.cond_false, tb_land, tb_lor, tb_xor]

theorem phaseMask_ok {P Q : List Nat} {a b : PackedWire} (o : Nat)
    (ha : WInv true P Q a) (hb : WInv true P Q b) :
    KMaskCov true P Q (phaseMask o a b) [nb o a.1 b.1] := by
  apply kz_cov (uz := nb o a.2.1 b.2.1) (vz := nb o a.2.2.1 b.2.2.1)
    (nb_bound ha.1 hb.1) (nb_bound ha.2.1 hb.2.1)
  intro i j hi hj
  obtain ⟨ha1, ha2, _⟩ := ha.2.2.2.2 i j hi hj
  obtain ⟨hb1, hb2, _⟩ := hb.2.2.2.2 i j hi hj
  simp only [ite_true] at ha2 hb2
  exact ⟨by simp only [nb_bit, ha1, hb1], by simp only [nb_bit, ha2, hb2]⟩

def withMask (f : Nat → PackedWire) (a b : Nat) (o : Nat) (r : Nat) (ka kb : Bool) : Nat :=
  Nat.lor r (Nat.lor (phaseMask o (f a) (f b))
    (Nat.lor (bif ka then (f a).2.2.2 else 0) (bif kb then (f b).2.2.2 else 0)))

theorem withMask_ok {P Q : List Nat} (f : Nat → PackedWire) {a b : Nat} {rest : List Nat} {r}
    (ha : (f a).1 = a ∧ WInv true P Q (f a)) (hb : (f b).1 = b ∧ WInv true P Q (f b))
    (hr : KMaskCov true P Q r rest) (o : Nat) (ka kb : Bool) :
    KMaskCov true P Q (withMask f a b o r ka kb)
      (rest ++ nb o a b :: kept ka a (kept kb b [])) := by
  have hz := phaseMask_ok o ha.2 hb.2
  rw [ha.1, hb.1] at hz
  have h₁ := kmCov_single ha.2
  have h₂ := kmCov_single hb.2
  rw [ha.1] at h₁
  rw [hb.1] at h₂
  have A : KMaskCov true P Q (bif ka then (f a).2.2.2 else 0) (kept ka a []) := by
    cases ka
    · exact kmCov_zero true P Q
    · exact h₁
  have B : KMaskCov true P Q (bif kb then (f b).2.2.2 else 0) (kept kb b []) := by
    cases kb
    · exact kmCov_zero true P Q
    · exact h₂
  have h := kmCov_lor hr (kmCov_lor hz (kmCov_lor A B))
  cases ka <;> cases kb <;> exact h

abbrev HintCheck := Nat → List Nat → Nat → Nat → Nat → Bool → Bool → Nat → Bool

def tryHint (test : Nat → Bool) : List Nat → Option (List Nat) :=
  List.rec none (fun i hs _ => bif test i then some hs else none)

def branchNew (check : HintCheck) (allM k a b z : Nat) (rest : List Nat)
    (m : Bool × Bool → Nat) (keep : Bool × Bool) (hs : List Nat) : Option (List Nat) :=
  let (ka,kb) := keep
  bif Nat.blt k (rest.length + (bl ka + bl kb)) then some hs else
  bif Nat.beq (m keep) allM then tryHint (check k rest a b z ka kb) hs else some hs

def keepOptions : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]

def skipNew (z : Nat) (s : List Nat) := Nat.beq z 0 || Nat.beq z full || mem1 z s

def opNew (check : HintCheck) (f : Nat → PackedWire) (allM k : Nat) (s : List Nat)
    (a b : Nat) (rest : List Nat) (r : Nat) (o : Nat) (hs : List Nat) : Option (List Nat) :=
  let z := nb o a b
  bif skipNew z s then some hs else
  scan (branchNew check allM k a b z rest (fun keep => withMask f a b o r keep.1 keep.2)) keepOptions hs

def pairNew (check : HintCheck) (f : Nat → PackedWire) (allM k : Nat) (s : List Nat)
    (p : Nat × Nat × List Nat) : List Nat → Option (List Nat) :=
  scan (opNew check f allM k s p.1 p.2.1 p.2.2 (restMask f p.2.2)) [0,1,2,3]

def stNew (check : HintCheck) (f : Nat → PackedWire) (T allM k : Nat)
    (s hs : List Nat) : Option (List Nat) :=
  bif asc s && !(mem1 T s) then scan (pairNew check f allM k s) (pairs s []) hs else none

def loopNew (check : HintCheck) (f : Nat → PackedWire) (T allM k : Nat)
    (ss : List (List Nat)) (hs : List Nat) : Bool :=
  Option.rec false (fun _ => true) (scan (stNew check f T allM k) ss hs)

def hcheck (t : Tabs) (next : List (List Nat)) : HintCheck :=
  fun k => hintOK true k t.cuts.length (t.cuts.length + t.kws.length) next.length
    (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)

theorem branchNew_ok {R T t k next a b o r rest hs us ka kb}
    (ht : TabsP true R T t) (hn : LevelN true T k next)
    (f : Nat → PackedWire)
    (ha : (f a).1 = a ∧ WInv true t.mts t.xts (f a)) (hb : (f b).1 = b ∧ WInv true t.mts t.xts (f b))
    (hr : KMaskCov true t.mts t.xts r rest)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ka kb, x < 2 ^ 64)
    (hlen : rest.length + (bl ka + bl kb) ≤ k)
    (ok : branchNew (hcheck t next) (2 ^ (t.mts.length * t.xts.length) - 1) k a b (nb o a b) rest
      (fun p => withMask f a b o r p.1 p.2) (ka,kb) hs = some us) :
    Impossible true (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  unfold branchNew at ok
  dsimp only at ok
  have hfit : Nat.blt k (rest.length + (bl ka + bl kb)) = false := by
    cases h : Nat.blt k (rest.length + (bl ka + bl kb))
    · rfl
    · rw [Nat.blt_eq] at h; omega
  rw [hfit, Bool.cond_false] at ok
  cases e : Nat.beq (withMask f a b o r ka kb) (2 ^ (t.mts.length * t.xts.length) - 1)
  · have cov := withMask_ok f ha hb hr o ka kb
    rw [← kidW_append_fin]
    exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 cov.1 e cov.2
  · rw [e, Bool.cond_true] at ok
    cases hs with
    | nil => contradiction
    | cons h hs =>
      change (bif hcheck t next k rest a b (nb o a b) ka kb h then some hs else none) = some us at ok
      cases e : hcheck t next k rest a b (nb o a b) ka kb h
      · rw [e] at ok; contradiction
      · exact hint_sound ht hn rfl nd sub e

theorem pairNew_ok {R T t k next s a b rest o hs us ka kb}
    (ht : TabsP true R T t) (hn : LevelN true T k next)
    (lt : ∀ w ∈ s, w < 2 ^ 64) (nd : (s.map W).Nodup)
    (hp : (a :: b :: rest).Perm s)
    (fresh : W (nb o a b) ∉ s.map W) (properZ : proper (W (nb o a b)))
    (ho : allowed true o) (hlen : (kidW rest a b (nb o a b) ka kb).length ≤ k + 1)
    (ok : pairNew (hcheck t next) (packWire t.mts t.xts) (2 ^ (t.mts.length * t.xts.length) - 1)
      k s (a,b,rest) hs = some us) :
    Impossible true (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  let f := packWire t.mts t.xts
  have hw : ∀ w ∈ a :: b :: rest, (f w).1 = w ∧ WInv true t.mts t.xts (f w) :=
    fun w hm => ⟨rfl, wInv_mk true _ _ (lt w (hp.mem_iff.mp hm))⟩
  have ha := hw a (List.mem_cons_self ..)
  have hb := hw b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hr := restMask_ok f rest (fun w h => hw w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  change scan (opNew (hcheck t next) f _ k s a b rest (restMask f rest)) [0,1,2,3] hs = some us at ok
  have hoMem : o ∈ [0,1,2,3] := by
    rcases allowed_four ho with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  obtain ⟨u,v,h⟩ := scan_ok _ _ ok hoMem
  have hz := not_skip_of properZ.1 properZ.2 fresh
  change (bif skipNew (nb o a b) s then some u else _) = some v at h
  rw [show skipNew (nb o a b) s = false from hz, Bool.cond_false] at h
  have keepMem : (ka,kb) ∈ keepOptions := by cases ka <;> cases kb <;> decide
  obtain ⟨x,y,h⟩ := scan_ok _ _ h keepMem
  have hnd := (hp.map W).nodup_iff.mpr nd
  simp only [List.map_cons, List.nodup_cons] at hnd
  have hbnd := kept_nd kb (W b) (rest.map W) hnd.2.2 hnd.2.1
  have hane : W a ∉ kept kb (W b) (rest.map W) := fun h => hnd.1 (by
    cases kb <;> simp only [kept, ite_true, Bool.false_eq_true, ite_false] at h
    · exact List.mem_cons_of_mem _ h
    · exact h)
  have hknd := kept_nd ka (W a) _ hbnd hane
  have hzne : W (nb o a b) ∉ kept ka (W a) (kept kb (W b) (rest.map W)) := by
    intro h
    apply fresh
    apply (hp.map W).mem_iff.mp
    cases ka <;> cases kb <;> simp only [kept, ite_true, Bool.false_eq_true, ite_false,
      List.map_cons, List.mem_cons] at h ⊢ <;> tauto
  have hsub : ∀ w ∈ kidRaw rest a b (nb o a b) ka kb, w < 2 ^ 64 := by
    intro w hm
    rcases mem_kidRaw hm with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hm
    · exact nb_bound ha.2.2.2.2.1 hb.2.2.2.2.1
    · exact ha.2.2.2.2.1
    · exact hb.2.2.2.2.1
    · exact (hw w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))).2.2.2.2.1
  have hfit : rest.length + (bl ka + bl kb) ≤ k := by
    cases ka <;> cases kb <;> simp only [kidW, kept, ite_true, Bool.false_eq_true, ite_false,
      List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false] at hlen ⊢ <;> omega
  exact branchNew_ok ht hn f ha hb hr (List.nodup_cons.mpr ⟨hzne,hknd⟩) hsub hfit h

theorem childPerm {a b rest s o ka kb} (hp : (a :: b :: rest).Perm s) :
    (childTwo (s.map W) (W a) (W b) o ka kb).Perm (kidW rest a b (nb o a b) ka kb) := by
  have e := ((hp.map W).erase (W a)).erase (W b)
  simp only [List.map_cons, List.erase_cons_head] at e
  unfold childTwo kidW
  rw [W_nb]
  cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false]
  all_goals first | exact e.symm.cons _ | exact (e.symm.cons _).cons _ |
    exact ((e.symm.cons _).cons _).cons _

theorem childSwap {s a b o ka kb} (h : allowed true o) :
    (childTwo s a b o ka kb).Perm (childTwo s b a (flipOp o) kb ka) := by
  unfold childTwo
  rw [bin_flip h]
  have e := List.erase_comm a b (l := s)
  cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, e]
  all_goals first | exact List.Perm.refl _ | exact (List.Perm.swap ..).cons _

theorem stNew_ok {R T t k next s hs us} (hT : T < 2 ^ 64) (ht : TabsP true R T t)
    (hn : LevelN true T k next)
    (ok : stNew (hcheck t next) (packWire t.mts t.xts) T
      (2 ^ (t.mts.length * t.xts.length) - 1) k s hs = some us) :
    Impossible true (W T) (k+1) (s.map W).toFinset := by
  unfold stNew at ok
  cases e : asc s && !(mem1 T s)
  · rw [e] at ok; contradiction
  rw [e, Bool.cond_true] at ok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at e
  have lt := (asc_ok e.1).2
  have nd := (asc_nodup e.1).2
  have hTm : W T ∉ s.map W := by
    intro hm
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    have ex := W_inj (lt x hx) hT he
    subst x
    have h : mem1 T s = true := List.any_eq_true.mpr ⟨T, hx, Nat.beq_refl T⟩
    rw [e.2] at h; contradiction
  apply enum_step nd hTm
  intro a ha b hb o ho ka kb hne fresh prop len
  obtain ⟨p,hp,ea⟩ := List.mem_map.mp ha
  obtain ⟨q,hq,eb⟩ := List.mem_map.mp hb
  subst a b
  have runPair : ∀ (a b o : Nat) (ka kb : Bool) (rest : List Nat),
      (a,b,rest) ∈ pairs s [] → (a :: b :: rest).Perm s → allowed true o →
      bin o (W a) (W b) ∉ s.map W → proper (bin o (W a) (W b)) →
      (childTwo (s.map W) (W a) (W b) o ka kb).length ≤ k + 1 →
      Impossible true (W T) k (childTwo (s.map W) (W a) (W b) o ka kb).toFinset := by
    intro p q d ja jb rest hm hp hd hf hz hl
    obtain ⟨i,j,h⟩ := scan_ok _ _ ok hm
    have perm := childPerm (ka := ja) (kb := jb) (o := d) hp
    have eq : (childTwo (s.map W) (W p) (W q) d ja jb).toFinset =
        (kidW rest p q (nb d p q) ja jb).toFinset := by
      ext x; simp only [List.mem_toFinset, perm.mem_iff]
    rw [eq]
    exact pairNew_ok ht hn lt nd hp (W_nb d p q ▸ hf) (W_nb d p q ▸ hz) hd (perm.length_eq ▸ hl) h
  rw [Nat.add_sub_cancel]
  rcases pairs_ok s [] hp hq (fun h => hne (congrArg W h)) with ⟨r, hr, hp⟩ | ⟨r,hr,hp⟩
  · exact runPair p q o ka kb r hr hp ho fresh prop len
  · have e := childSwap (s := s.map W) (a := W p) (b := W q) (ka := ka) (kb := kb) ho
    have eq : (childTwo (s.map W) (W p) (W q) o ka kb).toFinset =
        (childTwo (s.map W) (W q) (W p) (flipOp o) kb ka).toFinset := by
      ext x; simp only [List.mem_toFinset, e.mem_iff]
    rw [eq]
    rw [bin_flip ho] at fresh prop
    exact runPair q p (flipOp o) kb ka r hr hp (flip_flip ho).1 fresh prop (e.length_eq ▸ len)

theorem stepNew {R T E t k next ss} (hs : List Nat) (hB : baseOK T R E = true)
    (ht : TabsP true R T t) (hn : LevelN true T k next)
    (ok : loopNew (hcheck t next) (packWire t.mts t.xts) T
      (2 ^ (t.mts.length * t.xts.length) - 1) k ss hs = true) : LevelN true T (k+1) ss := by
  intro s hm
  unfold loopNew at ok
  cases e : scan (stNew (hcheck t next) (packWire t.mts t.xts) T
      (2 ^ (t.mts.length * t.xts.length) - 1) k) ss hs with
  | none => rw [e] at ok; contradiction
  | some tail =>
    obtain ⟨a,b,h⟩ := scan_ok _ _ e hm
    exact stNew_ok (baseOK_ok hB).1 ht hn h
inductive PhraseCode where
  | lit
  | rep
  | seq (words : List Nat)
  | fork (zero one : PhraseCode)

def takePhrase : PhraseCode → HintStream → PhraseCode × HintStream
  | .fork a b, data =>
    let (bit, tail) := hintBits 1 data
    bif Nat.beq bit 0 then takePhrase a tail else takePhrase b tail
  | word, data => (word, data)

def readPhrases (book : PhraseCode) (width : Nat) : Nat → HintStream → Nat → List Nat
  | 0, _, _ => []
  | count + 1, data, prev =>
    let (token, tail) := takePhrase book data
    match token with
    | .lit =>
      let (n, rest) := hintBits width tail
      n :: readPhrases book width count rest n
    | .rep =>
      let (n, rest) := hintBits 4 tail
      List.replicate (n + 1) prev ++ readPhrases book width count rest prev
    | .seq words => words ++ readPhrases book width count tail (words.getLastD prev)
    | .fork _ _ => []

def decPhrases (book : PhraseCode) (width count blocks data : Nat) : List Nat :=
  let ws := expandPacked 512 blocks data
  readPhrases book width count (ws.headD 0, 0, ws.drop 1) 0
def words : List (List Nat) :=
  [[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,17216961135462248174,18085043209519168250,18229723555195321596,18422818335611355050,18432388630850633676,18442521884633399280,9838263505978427528,11574427654092267680,12249977906276641280,13889313184910721216,14699973487531969536,17294086455919964160],
   [66992066674950382,70369817935872250,70932776479359228,1012762419733073422,1083695196212432650,1084258154755919628,3617008641903833650,3684563667122271010,3688504376926679856,6076574518398440532,6144129543616877892,6147507294877799760,12153149036796881064,12288259087233755784,12295014589755599520,14468034567615334600],
   [14738254668489084040,14754017507706719424,16204198715729174752,17149969068787297792,17339123139398922400,17348130476094714048,18014673391583296000,18158790778715962368,1075813776603614958,3673304496252531450,4551519824092217130,6123863036051346684,6866968313454157644,8606510212828919664,723401728380766730,868082074056920076],
   [3472328296227680304,5787213827046133840,47851476196393130,57421771435671756,67555025218437360,1080880403494997760,2459565876494606882,3674993371882992384,4919131752989213764,6124988953138320640,17213020425657839328,18070969245931993800,18206079296368868520,12176793295623334140,12649678472152395660,13524516048731159472],
   [14482108531202509050,14954993707731570570,15983518966682279376,16208139425533583598,16915778314696714944,17050888365133589664,17153909778591706638,17555862178641408930,17709549861013353924,17908837185407744136,18028747355170470450,18182435037542415444,12321473641299487486,12659248767391674286,13527330841448594362,14771469222554815742],
   [14974134298210127822,15986896717943201244,17215835218375274218,17216398176918761196,17365582190942810366,17578380520380888050,17723060866057041396,18080539541171272426,18084480250975681272,18225219886847425772,18228597638108347640,18350759642045021866,18360329937284300492,18370463191067066096,18378907569219370766,18389040823002136370],
   [18398611118241414996,18422255377067868072,18431262713763659720,18438018216285503456,12316969972951591662,12320347724212513530,12587190073825341102,12658122850304700330,13455272147882261178,13522827173100698538,14766965554206919918,14770906264011328764,14902075604643794638,14973571339666640844,15914838024376868060,15982393049595305420],
   [16927600444109941482,17072280789786094828,17197820544983690922,17207390840222969548,17364456273855836410,17365019232399323388,17506321826814554866,17577817561837401072,17651002172490708212,17721934948970067440,17940362863843014904,18062524867779689130,18082228416801733360,18216212550151634124,18226345803934399728,18377781652132396810],
   [18378344610675883788,18384537154654240546,18388477864458649392,18394107449893519172,18397485201154441040,18413248040372076424,18420003542893920160,18429010879589711808,3940709804408846,14073963587174450,23644258826453076,216739039242486530,361419384918639876,778571665642490574,913681716079365294,1148435428713435120],
   [1229501458975559952,2518113565017252594,3396328892856938274,3511172435728281786,3732415143318664140,4254277713131092746,4340410370284600380,4968672104816067828,5711777382218878788,5826620925090222300,6172840429334713770,6510615555426900570,6704836252929907980,7378697629483820646,8309268101867795280,8444378152304670000],
   [9869789184413698296,10342674360942759816,11595820078744772844,12541590431802895884,12943542831852598176,13416428008381659696,13901135314323947754,14846905667382070794,15402545749803718080,15875430926332779600,17447774138291909154,17601461820663854148,18374403900871474942,18441958926089912302,18445336677350834170,18445899635894321148]]
def h0 : List (List Nat) := []
def h1 : List (List Nat) := [[0,1,2]]
def h2 : List (List Nat) := [[0,9,1,23,6,4,3,5,10,12,13,30,14,26,19,32],[34,33,31,22,11,44,15,28,16,29,48,27,41,45,57,20],[18,36,2,38,47,24,25,49,43,17,50,53,37,54,59,7],[56,55,39,58,40,21,35,42,51,52,8,64,68,66,70,63],[65,73,67,69,72,74,71,81,97,60,77,79,82,83,98,100],[224,75,76,84,85,91,93,105,106,233,236,78,80,86,87,88],[89,90,92,94,96,99,101,104,95,107,113,128,197,102,103,117],[118,123,124,125,126,131,135,142,150,160,163,192,195,196,61,108],[109,110,111,112,114,119,127,130,132,138,143,144,145,147,152,159],[161,165,166,171,176,177,178,182,183,189,194,198,200,290,317,329],[115,116,120,121,122,129,136,139,140,141,146,148,149,151,153,162],[164,167,168,170,172,173,174,175,179,181,184,190,191,193,202,206],[208,210,215,218,220,223,133,134,137,154,155,156,157,158,169,180],[185,186,187,188,201,203,204,205,207,211,212,214,216,217,219,221],[222,225,226,227,228,229,240,241,242,199,209,213,230,231,232,234],[235,237,238,239,245,256,285,46,243,244,247,248,251,252,253,254],[255,257,258,259,260,271,272,277,291,292,293]]
def p0 : HintCode := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 17) (.leaf 22)) (.leaf 28)) (.fork (.fork (.fork (.leaf 41) (.leaf 44)) (.leaf 13)) (.fork (.leaf 31) (.fork (.fork (.leaf 67) (.leaf 75)) (.leaf 9))))) (.leaf 5)) (.fork (.leaf 3) (.fork (.fork (.fork (.fork (.leaf 56) (.leaf 61)) (.fork (.leaf 54) (.fork (.leaf 68) (.leaf 72)))) (.leaf 32)) (.fork (.fork (.leaf 18) (.leaf 30)) (.fork (.fork (.leaf 23) (.leaf 45)) (.fork (.fork (.leaf 66) (.leaf 70)) (.leaf 37))))))) (.fork (.leaf 0) (.fork (.fork (.fork (.fork (.leaf 43) (.leaf 50)) (.fork (.fork (.leaf 39) (.leaf 42)) (.leaf 59))) (.fork (.leaf 15) (.fork (.leaf 29) (.fork (.leaf 55) (.leaf 52))))) (.leaf 25)))) (.fork (.fork (.leaf 1) (.fork (.leaf 2) (.fork (.fork (.leaf 14) (.fork (.fork (.leaf 58) (.leaf 4)) (.leaf 46))) (.fork (.fork (.fork (.fork (.leaf 53) (.fork (.leaf 10) (.leaf 79))) (.leaf 19)) (.fork (.leaf 40) (.leaf 49))) (.fork (.fork (.leaf 27) (.leaf 51)) (.leaf 24)))))) (.fork (.fork (.leaf 11) (.fork (.leaf 7) (.fork (.leaf 12) (.fork (.fork (.fork (.fork (.leaf 81) (.leaf 84)) (.fork (.leaf 85) (.leaf 100))) (.leaf 26)) (.leaf 33))))) (.fork (.fork (.fork (.fork (.leaf 35) (.leaf 36)) (.fork (.fork (.fork (.fork (.leaf 102) (.leaf 226)) (.fork (.leaf 73) (.leaf 83))) (.leaf 20)) (.fork (.leaf 47) (.fork (.leaf 57) (.leaf 60))))) (.leaf 6)) (.fork (.fork (.fork (.leaf 34) (.leaf 21)) (.fork (.fork (.fork (.fork (.leaf 99) (.leaf 69)) (.fork (.leaf 71) (.leaf 74))) (.fork (.fork (.leaf 76) (.leaf 65)) (.leaf 38))) (.leaf 16))) (.leaf 8))))))
def s0T : Nat := 7378697629483820646
def s0R : List Nat := [0,1]
def s0E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0B : baseOK s0T s0R s0E = true := by decide +kernel
def s0Z : List SliceD := []
set_option maxHeartbeats 0 in
theorem s0Zok : ∀ s ∈ s0Z, SliceProp true s0R s0T s := by
  intro s h; cases h
def s0C : List (Nat × List (Nat × Nat × Nat)) := []
theorem s0Cok : ∀ c ∈ s0C.map (mkCut true s0Z), CutP true s0R s0T c := cutsGood s0Zok (by decide +kernel)
def s0t : Tabs := (s0C.map (mkCut true s0Z),[],[[]],[1,2],[0,3])
theorem s0tp : TabsP true s0R s0T s0t := mkTabsP s0Cok (by decide +kernel)
def s0d2b0 : List (List Nat) := stockBlock words 8 3 0x10002
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0l2b0 : LevelN true s0T 2 s0d2b0 :=
  stepNew (decHints h0 0 []) s0B s0tp (LevelN_nil true s0T 1) (by decide +kernel)
def s0d2 := s0d2b0
theorem s0l2 : LevelN true s0T 2 s0d2 := s0l2b0
theorem s0L : LowN true s0R s0T 3 :=
  lowSearch s0B s0l2 (by decide +kernel)
def s1T : Nat := 10272304543006887566
def s1R : List Nat := [0,1,2]
def s1E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s1B : baseOK s1T s1R s1E = true := by decide +kernel
def s1Z : List SliceD := []
set_option maxHeartbeats 0 in
theorem s1Zok : ∀ s ∈ s1Z, SliceProp true s1R s1T s := by
  intro s h; cases h
def s1C : List (Nat × List (Nat × Nat × Nat)) := []
theorem s1Cok : ∀ c ∈ s1C.map (mkCut true s1Z), CutP true s1R s1T c := cutsGood s1Zok (by decide +kernel)
def s1t : Tabs := (s1C.map (mkCut true s1Z),[],[[]],[1,2,7],[0,5,6])
theorem s1tp : TabsP true s1R s1T s1t := mkTabsP s1Cok (by decide +kernel)
def s1d3b0 : List (List Nat) := stockBlock words 8 4 0x2010003
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1l3b0 : LevelN true s1T 3 s1d3b0 :=
  stepNew (decHints h0 0 []) s1B s1tp (LevelN_nil true s1T 2) (by decide +kernel)
def s1d3 := s1d3b0
theorem s1l3 : LevelN true s1T 3 s1d3 := s1l3b0
theorem s1L : LowN true s1R s1T 4 :=
  lowSearch s1B s1l3 (by decide +kernel)
def s2T : Nat := 2170205185142300190
def s2R : List Nat := [0,1,2]
def s2E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s2B : baseOK s2T s2R s2E = true := by decide +kernel
def s2Z : List SliceD := [(85,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s2Zok : ∀ s ∈ s2Z, SliceProp true s2R s2T s := by
  intro s h; simp only [s2Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact packedSlice (n := 4) (words := 0x184080) s0B s0L (by decide +kernel)
def s2C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
theorem s2Cok : ∀ c ∈ s2C.map (mkCut true s2Z), CutP true s2R s2T c := cutsGood s2Zok (by decide +kernel)
theorem s2L : LowN true s2R s2T 4 :=
  lowCut (k := 3) (z := 12297829382473034410) (rest := [14757395258967641292,17361641481138401520]) s2B rfl (by decide +kernel)
    (s2Cok (mkCut true s2Z (s2C.getD 0 (0,[]))) (List.mem_map_of_mem (by decide +kernel)))
    (by decide +kernel)
def s3T : Nat := 1736164148113840152
def s3R : List Nat := [0,1,2]
def s3E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s3B : baseOK s3T s3R s3E = true := by decide +kernel
def s3Z : List SliceD := [(153,3,[0,2],false),(90,3,[1,0],false),(60,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem s3Zok : ∀ s ∈ s3Z, SliceProp true s3R s3T s := by
  intro s h; simp only [s3Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact packedSlice (n := 4) (words := 0x1c40c0) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x1840c1) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x1440c2) s0B s0L (by decide +kernel)
def s3C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
theorem s3Cok : ∀ c ∈ s3C.map (mkCut true s3Z), CutP true s3R s3T c := cutsGood s3Zok (by decide +kernel)
def s3t : Tabs := (s3C.map (mkCut true s3Z),[],[[]],[3,4],[0,1,2,5,6,7])
theorem s3tp : TabsP true s3R s3T s3t := mkTabsP s3Cok (by decide +kernel)
def s3d3b0 : List (List Nat) := stockBlock words 8 30 0x2040100040201000a04020100310402010030040201002f040201002e04
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3l3b0 : LevelN true s3T 3 s3d3b0 :=
  stepNew (decHints h1 6 [4641]) s3B s3tp (LevelN_nil true s3T 2) (by decide +kernel)
def s3d3 := s3d3b0
theorem s3l3 : LevelN true s3T 3 s3d3 := s3l3b0
def s3d4b0 : List (List Nat) := stockBlock words 8 4 0x2010003
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3l4b0 : LevelN true s3T 4 s3d4b0 :=
  stepNew (decHints h2 12 [0x757c7c462200fd4d]) s3B s3tp s3l3 (by decide +kernel)
def s3d4 := s3d4b0
theorem s3l4 : LevelN true s3T 4 s3d4 := s3l4b0
theorem s3L : LowN true s3R s3T 5 :=
  lowSearch s3B s3l4 (by decide +kernel)
def s4T : Nat := 1692816340265342846
def s4R : List Nat := [0,1,2,3]
def s4E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s4B : baseOK s4T s4R s4E = true := by decide +kernel
def s4Z : List SliceD := [(21845,5,[1,2,3],true),(13107,5,[0,2,3],true),(3855,5,[0,1,3],true),(61680,4,[0,1,3],false),(255,5,[0,1,2],true),(65280,4,[0,1,2],false),(39321,4,[2,3,0],false),(43690,4,[1,2,3],false),(2313,3,[0,3],false),(153,3,[0,2],false),(8481,3,[0,3],false),(8721,3,[2,0],false),(20485,3,[1,2],false),(52428,4,[0,2,3],false),(165,3,[1,0],false),(17425,3,[2,1],false),(16705,3,[1,3],false),(2565,3,[1,0],false),(195,3,[0,1],false),(3075,3,[0,1],false),(12291,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem s4Zok : ∀ s ∈ s4Z, SliceProp true s4R s4T s := by
  intro s h; simp only [s4Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact packedSlice (n := 8) (words := 0x20a30e002106) s3B s3L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x20930d001105) s3B s3L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x20928b001083) s3B s3L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x30d38f105187) s1B s1L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x105187001083) s3B s3L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x30d38f20928b) s1B s1L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x3cb1c3308100) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x24b34f043147) s1B s1L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x2c80c0) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x1c40c0) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x348140) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x349100) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x38c080) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x28b38f083187) s1B s1L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x1c5080) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x38a100) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x388180) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x2c9080) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x1c6040) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x2ca040) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x34c040) s0B s0L (by decide +kernel)
def s4C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(3,[]),(4,[]),(5,[]),(2,[]),(4,[(0,0,1)]),(6,[]),(7,[]),(8,[]),(0,[(0,0,1)]),(9,[]),(10,[]),(11,[]),(0,[(0,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2),(0,1,2)]),(12,[]),(0,[(1,1,2)]),(1,[(0,1,2)]),(1,[(1,1,2),(0,1,2)]),(1,[(1,1,2)]),(13,[]),(1,[(2,1,2)]),(1,[(3,1,2)]),(2,[(1,0,1)]),(4,[(1,0,1)]),(0,[(2,0,1)]),(0,[(2,0,2)]),(14,[]),(1,[(1,0,1)]),(1,[(1,0,2)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(1,0,2),(0,0,2)]),(15,[]),(1,[(0,0,1)]),(2,[(0,1,2)]),(4,[(0,0,2)]),(2,[(1,1,2),(0,1,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(4,[(1,0,2)]),(0,[(3,0,1)]),(2,[(2,1,2),(2,0,3)]),(2,[(2,0,2)]),(2,[(1,0,2)]),(2,[(1,0,2),(0,0,2)]),(0,[(1,0,1),(0,0,1)]),(16,[]),(17,[]),(1,[(0,0,2)]),(4,[(0,1,2)]),(2,[(0,0,2)]),(4,[(1,1,2),(0,1,2)]),(4,[(1,1,2)]),(4,[(2,1,2)]),(4,[(3,1,2)]),(18,[]),(19,[]),(20,[])]
theorem s4Cok : ∀ c ∈ s4C.map (mkCut true s4Z), CutP true s4R s4T c := cutsGood s4Zok (by decide +kernel)
def s4t : Tabs := (s4C.map (mkCut true s4Z),[],[[]],[1,2,3,4,5,6,8,9,10,12],[0,7,11,13,14,15])
theorem s4tp : TabsP true s4R s4T s4t := mkTabsP s4Cok (by decide +kernel)
def s4d2b0 : List (List Nat) := stockBlock words 8 47 0x27192a03242b1703251a2903262c16031d291503202b1403211b121e182803232d13031c2a12031f2c1103222d1003
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l2b0 : LevelN true s4T 2 s4d2b0 :=
  stepNew (decHints h2 0 []) s4B s4tp (LevelN_nil true s4T 1) (by decide +kernel)
def s4d2 := s4d2b0
theorem s4l2 : LevelN true s4T 2 s4d2 := s4l2b0
def s4d3b0 : List (List Nat) := stockBlock words 8 142 0x7060d2b0407270d19040627001307060c1303061c130306192a040f041e180406240c1307022b17040825001308021d1308050b1308021a290408260b1303052c1604050e1d13080029150406200c1307012b14040921001309011e1309040a1309011b13090018280409230a1303042d1304070d1c1306002a1204081f0b1305012c110409220a1302042d1004
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l3b0 : LevelN true s4T 3 s4d3b0 :=
  stepNew (decHints h2 32 [0xf50f00f00f40f40f,0xf810f70f20f20f50,0xf30f80f80f10f70,0xf30fa90fb0fb0f3,0x50fa0f70f60f60f9,951888514843]) s4B s4tp s4l2 (by decide +kernel)
def s4d3b1 : List (List Nat) := stockBlock words 8 57 0x94904030805450307064403090f0413020423130304222d040526011308050e1303051f2c040f04211b0405250e1a04072401130702202b04
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l3b1 : LevelN true s4T 3 s4d3b1 :=
  stepNew (decHints h2 22 [0xc00f10f90f60f80f,0xddfc5c20f40fb0f6,0x5cec886cbdaa1b1b]) s4B s4tp s4l2 (by decide +kernel)
def s4d3 := (s4d3b0 ++ s4d3b1)
theorem s4l3 : LevelN true s4T 3 s4d3 := (LevelN_append s4l3b0 s4l3b1)
def s4d4b0 : List (List Nat) := stockBlock words 8 164 0x80e003115050306200014070601230201200c14030600171407010c301405093109040100140302040a28050923010014090304230302230a130507020c172f0508020e1a2e0507060d001407020123030d001c14060d00391407020119120508021f00140805012303011f0b1405010b371408020016110503040a1334050922010014090204230302220a1402040a351409010013100503050b16330503060d193205
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l4b0 : LevelN true s4T 4 s4d4b0 :=
  stepNew (decHints h2 91 [0xfa93310c2b2b13,0x7b100f8800f40f88,0xfaa20f88661ab7b,0x33c6b6b20faa20f5,0xcfc10f0010f85d66,0x930f1b81370f10ff,0xf9930f9930f80f9,0xf90fa0f5c5c60f96,0xc71fb4b4b5cb0f61,0xbf0f71f1b1bf0f9c,66122161]) s4B s4tp s4l3 (by decide +kernel)
def s4d4b1 : List (List Nat) := stockBlock words 8 157 0xf0121001b0503052501140805020e1402250e001a050731070602011403060d002b0507270201140703060d1403270d0019050741030600130702010c2a05090f040014030204230f01001e140302041b14090f003818050306240014070602230224010c1705083108050200140305010b29050826020014080305230326010b1605090f011b360508050e001403050123020e001d140305011a1505
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l4b1 : LevelN true s4T 4 s4d4b1 :=
  stepNew (decCodes p0 7 108 2 0x676f14e85f4d4c17c774d4c17bc5f931605595f5bf7de41dbc83a5b751696dd5651696dd4f57b5b4917dc5655a41d0edb5be7527b0a7676c255b0ac3c5c7d9f3e2babdbdaeab2bdbdaeacb272aaa3ba8b5faf4eec4eecb327b2cc9e82b2cc9e9d689c83bfcfc0ed543b36997c1a3c7) s4B s4tp s4l3 (by decide +kernel)
def s4d4b2 : List (List Nat) := stockBlock words 8 128 0x62415f0332035c052303053b23033103054a230805262303054f011408050e13033103050140140803051f0b0563415e0332035d3203540223090f04130302043a14030222030204461409020423140302220302044314090304220a05094103020413090f01002d0508410305011308020e002c05090f040114030204211b05
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l4b2 : LevelN true s4T 4 s4d4b2 :=
  stepNew (decCodes p0 7 103 2 0x58069d65590ebcf275b2a6dbd7ac9dac13fe095b525bf2cb04b66cc5b1a340ef6c0ad4eddc1bd0a75b6f5a6e75b9d4755b6f7ef4751d3e61b9d1a6acb23a8e99f1bccb425abf3a4bf324751dd0a9e742753865541634b2c13ebcf32fcecf0f33b45) s4B s4tp s4l3 (by decide +kernel)
def s4d4b3 : List (List Nat) := stockBlock words 8 131 0x9410f013f1308020e4d140841020e3e1303060d4c0005090f0423030252011403020421140302014e1e050357022303052501140805020e140302014d1d05075a32075932073c3207553207414702220706242307025023074102410113070602201407060d0c04033103060d003d05035b3207270201140703060d140302014c1c05
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l4b3 : LevelN true s4T 4 s4d4b3 :=
  stepNew (decCodes p0 7 69 1 0x41340d336dc15f614ead8bc1dd45f86a62ef5de06cdfbc4d875d5ee0469b7b7a04dbd3c76f6fab6af43bbf7fb5e5ed7b7ba55efb36d9696b65abd7cb4bd9b) s4B s4tp s4l3 (by decide +kernel)
def s4d4b4 : List (List Nat) := stockBlock words 8 116 0x63415e022323035d3203543209232223090f512309410f420113090f042303025323030251211403590223030624230302502014085832085732083b3208563208414802220805250e14035c320826022303024f1f146141600332035b062303063c23033103064b230706270d14090f014e0005
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l4b4 : LevelN true s4T 4 s4d4b4 :=
  stepNew (decCodes p0 7 44 1 0x37ac05e212dcecec4b59dcebc486bd49af4d781788cadd5505ff88dbc405ea0ea0750efeb8aeaf6b2c) s4B s4tp s4l3 (by decide +kernel)
def s4d4b5 : List (List Nat) := stockBlock words 8 73 0x3490204040305451307024401040802451303064413094922033c326141602732033b3262415f26022303583203562523035a3203552423090f5323090f5223030232090f3a010005
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l4b5 : LevelN true s4T 4 s4d4b5 :=
  stepNew (decCodes p0 7 46 1 0x34dd68d6d1d4744d9a958b6f037ba55eefd781a6d4a9bf03a04b74a2df6a70279ad1e4ebd54ef158f97e9ff4ff) s4B s4tp s4l3 (by decide +kernel)
def s4d4 := ((s4d4b0 ++ (s4d4b1 ++ s4d4b2)) ++ (s4d4b3 ++ (s4d4b4 ++ s4d4b5)))
theorem s4l4 : LevelN true s4T 4 s4d4 := (LevelN_append (LevelN_append s4l4b0 (LevelN_append s4l4b1 s4l4b2)) (LevelN_append s4l4b3 (LevelN_append s4l4b4 s4l4b5)))
def s4d5b0 : List (List Nat) := stockBlock words 8 163 0x3060d0014030201001c15065102010039140302010019120608050201240302011f00150305010b140551020100371403020100161106037a0100140302040a14034103040100133406090204330302220100150302040a1402410204010035150302010013100603027100140305010b14034103050200163306030270011403060d001403410306020119320603060201008a060305020100890603020401008806
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l5b0 : LevelN true s4T 5 s4d5b0 :=
  stepNew (decCodes p0 8 330 5 0x78b6eeefaef1d505c9cbb8b4b40dda7b3772bd939077996b3e94f32e3bdd788ee5e655ccb4c59961cee1c3981849d2d195feefed2d6d5dc131d276d4027665e579dc29e9ecb0cecb16a7974269d72f33bc42f699a26d5a4fb57efafefdf5ee062b51154d02df31ba7a76db9e05b8c5169b026469d6f1107719c41ccf89e3825fc77c8206c97b65c5ffdb5f86df665f0099a717efde69a66dad1e9b00277aadb7719ffed96cc336c706cb822f04117bf77fe69aab60158f8b2c058475a694ca580989580b05bf77b8833ef67c433bdc7d0fd076a09403bba5a07daaff6dddd1fed84b057b01ef6f603ba07dae661e23b8c3d5ea05bec5f44fb7d2beabf5a274554) s4B s4tp s4l4 (by decide +kernel)
def s4d5b1 : List (List Nat) := stockBlock words 8 166 0x80305012408020e0014030201001d15030201001a15085103010031150507030601240302012000150702010c14030201001715075103010030140585020100140302040a350503023203020401002806090304330302230100150302040a1305030201008e0503027300140702010c140751030200172f05030201008d05030272011408020e001408510302011a2e0508030201008c0607030201008b0607060201001206
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l5b1 : LevelN true s4T 5 s4d5b1 :=
  stepNew (decCodes p0 8 358 5 0x15e77cbe82ffc78e07a9b809ef3025e59dd35377013d4fc36f17e3020bc342d8a530cabe834473fc78e6bcbbbeb5f7406550d0056b49752e23f8f1ebaa342da4d149d19009de9ada594b88c0d97b7a67beca9426c55a51a07f7c78fe59467f5ae2319a2468ffd7e0b5a22a9ad9a6b30da7a712dcf3625442340991a756cd9613682e6770307d1551513eae9597d5117b8e0aab8d51366d02aa8213bbeeafc417e62a234eccacdb66ad228d33a025656db36e218f4b9703d0a066e2fff7bf736daac77bef44ef0372ad562de04f7d81f7dede81b8b1da19ffeb5f0f33e1e69ad81611d50fda0032c00fee03d8026008035eb64ff8656cb598bf00f7e7e7b12b01fcc9d7bbff5ace3f71c737a55d12e6f62baadc0c72824c41d87b87) s4B s4tp s4l4 (by decide +kernel)
def s4d5b2 : List (List Nat) := stockBlock words 8 167 0x751030201002a05030600960403020100950508020094040903020424090f010014030201001e15030201001b15095103020038180507030602240302240100150702010c170586020100140305010b370503410305020100290608030502240326020100150305010b1605030201009305037c0100140702010c3005030201009205030201009105037b020114090f01001409510302011b3605090302010090060901008f04
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l5b2 : LevelN true s4T 5 s4d5b2 :=
  stepNew (decCodes p0 8 389 5 0x744e4916f70319cd461e8a2634ffa19a2dc7a89e921d4321d580d80156eeecf6c05e8eab71ea2794ebd1cebdc5015c37270493e7c5e0183cbcbc86f4da9c51e1e01bcfc44ed97ea75bd382fbcb6a94feab72fbd3cd27cf36d5108b5c477d55fbc056b49b135a348d19b10fe6a5fe349c3fe6d4849b1db5a30268036f4dad57b1c49aa277ffeb5aae5f619d789b2554a2b009d8dc713af5dbb5a56df7b76cfba2aa233c08bff68d099d22ffeb1093b3283655b76fb665ef827bf3a4ef77309cf8ca84b6605bb1b9d4dd06c3896d56ddb19f7776340a0459c38967544bdd65a2155655edeefbddfbc0b3d3aa857a04c4de87bd02cead8134e2afd627aa1b645bdcd340b6b13ce1c55fa1c08bff814b9cad38060394edb1a9d6db3c033baeb614e81822dc10019d634b1088b5c40139f644f7ffc8c29a7fb9a7) s4B s4tp s4l4 (by decide +kernel)
def s4d5b3 : List (List Nat) := stockBlock words 8 167 0x3026b23090f01000a050951030201002d05030201009f05030201009e050302049d040851030201002c05030201009c050305019b040702019a04090302040115090f012303020121001b06080305020115030225012408020e001a058702012303060d003905034103060201002b06070306020115032702012403060d001905030201009905037e012308020e003105030201009805030201009705037d0223090f01003805
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l5b3 : LevelN true s4T 5 s4d5b3 :=
  stepNew (decCodes p0 8 422 6 0x303c6b5816c4d3d69e1e4723c9d845113a26b7b556813c033b08a192fef703f6157d9ebf9eab723f500cf503be317ff5508c66600a71940ad788c6f035053da45b526a51d02b02a0d2a5ee0434120d1d8308fff9efdfade3aa99aa66fde87cf98e25e3a298f5127256532b09353bd5cef8040570dc9fd2fdfb1643f233631a8053a26cf9e59b28f221f93fa9e69a894e7a015afa7d4f8b943067b4faa39ff9529c7ff3dae226e4ef88d37f3f298dcd424d4ee55760cffc08f0cc74b77ef0eef2df6125b48a8d1681e23bc78f2dcd99e9660f7bbfb7b97038167121e05784f2953ff0f10989dd473b2cd983baa7741cefd494c3df9d573757bb232d96b78a8b7d84b69dd62cb01900c7151153e1d14fd815bae932e81f6babca9b5e056a6fca6a6ba576a980f53537e095bdfba602d9ec0227bf682deeaa6d8d35b6c0ddfd81000ddaffeaa70015bc0ad80060814edb6a3c6db3c9d3c3cbd57c8f00c116cf2767603c) s4B s4tp s4l4 (by decide +kernel)
def s4d5b4 : List (List Nat) := stockBlock words 8 158 0x70224011407020120140702010d140302016814030201661482418002012303060d000c05034103060201003d06070306020115032702012403060d001c0503020100a2050803052303052601140305010e140305011f14030201691403020164140377320375012308020e000b0503020100a10503020100a0050903022303020f0414030204231403020422140302016714030201651403026d000a05
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l5b4 : LevelN true s4T 5 s4d5b4 :=
  stepNew (decCodes p0 8 487 7 0x17a44ef4cda91ded52bddf5eaf4cc9c55b466813dfbe991a6ded960af4099900b7b7b4aaf77b9233bd6713bc4d05f057b414d624d9fecfddbace6b12772212e1dc302b34c4cfffb96b302b3dfbe2104875d8b4b69516fb16fb3c2eef612eddc9d84fb36b5226d6cd996efe9c3889f01ffb0533559ba357880ee85475020e74296895fad5d7b12a72ee26f6a05ec07bd89898b7db197b77b012603ec4c4cc1847ffc0930032c156606d9cda2be6101b1696562ccaa4d412834a63ac063d96193b2c984139b6b4e258e1c312700d92cac5ac599d1989584805f14b005b81ad269b12762d3c966db02666829c013bdccfbacb0e009ad66c1181b03030626cee8830306b5acb209d79353534b2a6fc815dd4d4df8249bbd1309fcf0f038abf589e897ba2deeb5b5ab13ce1c55fa7fe8bffab6d8135b8e46b66b1c6abe4525450ea15432733c49b1c8d6cd02d9ab236c09c5f24d9c126c5234d0269d8136cd904d99a00018900adc3a8bcdb6c099adc926c09b7428189a0a7c04ef788126b6d8135accb66078ef78834dee) s4B s4tp s4l4 (by decide +kernel)
def s4d5b5 : List (List Nat) := stockBlock words 8 151 0x3026e2303026c2384417f02010e1403410305020140150803050224032602011f15030201a614070306230306272303026f2303026a230379320374010d14090302014e1509510302013f14030201a514030201a414080302014d1508510302013e14030201a314030602014c0006090302040115090f012303020121001e06080305020115030225012408020e001d05070602010c05
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l5b5 : LevelN true s4T 5 s4d5b5 :=
  stepNew (decCodes p0 8 390 6 0x1cb23df02b19f2c8f4430355780afaf16ffd6b33e22b5a216b5513b67c080ab7773ba85964aa6f5ff5fad8db728a212d6428f7c726b21264abf42ba74a4dddd1e8ce0685c53400fb737d86941602734e8948f0e8f025bed4a8b7d9d95021e3cb4b40f1696dd96c081c2601696e02755c5bed88bdba00f018c03bccfa00f2d7dd71b55e031c06337c419f018e5ad9f76e6eaadfa49f3fe9daa6cdbe469addea35bbbbbfa04f54fd35302e7b8173d022ce1c4b3a880800554fdfefd7a3add47ade2fa9863b14b1b768d356ba46ac7113ea7bf40de090c6a605dae05dae5c0f42819b8b72aeb06639f57080ae1c15b239f0e76f513a06275cee79db8513a05cf3a793bc480cedb25b749aa91627502b0becd592e38f6696d17f997d7a52b02ee76fc03df9f9649d9dbbf29bf3417e017612699d725c554b7dc6b54c80deefa557bbf7877a4f29c87) s4B s4tp s4l4 (by decide +kernel)
def s4d5b6 : List (List Nat) := stockBlock words 8 137 0x3540233090f04230903025324090302522409510302320302043a24030232030204462409020423240302452303024423030232030204432409030433030223222409030251240951030242230302a9230302a82307030250240751030241230302a7230305024f01150903020424090f0121140703060224030224012015080502230802250e0005
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l5b6 : LevelN true s4T 5 s4d5b6 :=
  stepNew (decCodes p0 8 394 6 0x1fbc0da36d47aa782c88df502c2815d0981c56b28209d9d80570a08009e4ec723c9de247f7ec4f21e7f3ffb5570a39f3e27ddbc7cedd6fa3fdeffbffe03f7bd054544548854458d504178800060faa2a22a2b6dc62df4e05b8b466aab6940be38a570203e4443bd081330602577c52e8900b762e7ee4e776b9704867820c13415b36f99fff114151511514d36252d4e04d8846697ed28238e1d6d2fee2bef2bfe27feca5fbf67f6a26cdd8469adeba35b5fcf55bcf53434333ef00aeaa27fe82574fdfb55445fde7fee82430c78fffcce3768aa949869b50a02a98dcc380262653a343b78d196e04021fb460c10805bdc836f63a975ac80ae39fd5b29f0ba78060f17576f0f00ae9e443f283cd64793bc2a740ad75692e1f4c8f49269aff22fa762437bb396779480ebfdb4a684a7dbe2b24069bf259537e7bf74c07a98f6980f19808f6ba9b29537e67afc) s4B s4tp s4l4 (by decide +kernel)
def s4d5b7 : List (List Nat) := stockBlock words 8 105 0x7062733085162515f0342035c053308035833080357330851034103053b33034103054a330805263303493208035633085103483203ab3207035533075103473203aa022308030525240703062424037832037632834181020f23095163515e0342035d0204010006
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l5b7 : LevelN true s4T 5 s4d5b7 :=
  stepNew (decCodes p0 8 339 5 0x3b971d809dd50a0e6b5f4a5de3fef90e3c7bad7d297d0a3e6b3cae93fdaf9d4eab9d074ab9fec946b388fff7a55dde3996828c435afa52ef9eb90ed11a5f395d2e88717eb02f72f43ebfee5ffd66d5fb8e291f6ce9027fdfb55969a45cb5eb2c5ca6519ae199642f67308cf876af0ad5f9180804e2c081e4a01c5ffd8f1cab352d6599898308ea7f38162d96ac5aec639e8181777646029c102c0809f9e3e38d56adf6595891553bfc70c8fdfbead581db8f1eb702717e70e1c1021938057194b9f559a8e0570d8b490faa470b0307a05b44338589802df72ac015c1eb6b5a219c115b6b5f72ac06b5c4ebbc7f90e7cfbad713af79721ac92bfce05eea915f8889e371721ac82) s4B s4tp s4l4 (by decide +kernel)
def s4d5b8 : List (List Nat) := stockBlock words 8 36 0x7516151600342035b063307035a33070359330751034103063c33034103064b02010006
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l5b8 : LevelN true s4T 5 s4d5b8 :=
  stepNew (decCodes p0 8 119 2 0x72d7d89778ff0f1e1cd6eb5f625f5a3dbcbc4c6575fa1d7d4b1529c7628ff26223a25cb5f625de39158235e33ec4c2fda6abd1af2deb95d6eab013e9ffb0f80badd4d3ff4c35733817038767670e1d5337e124cde043ac0bbf7a660a) s4B s4tp s4l4 (by decide +kernel)
def s4d5 := (((s4d5b0 ++ s4d5b1) ++ (s4d5b2 ++ s4d5b3)) ++ ((s4d5b4 ++ s4d5b5) ++ (s4d5b6 ++ (s4d5b7 ++ s4d5b8))))
theorem s4l5 : LevelN true s4T 5 s4d5 := (LevelN_append (LevelN_append (LevelN_append s4l5b0 s4l5b1) (LevelN_append s4l5b2 s4l5b3)) (LevelN_append (LevelN_append s4l5b4 s4l5b5) (LevelN_append s4l5b6 (LevelN_append s4l5b7 s4l5b8))))
def s4d6b0 : List (List Nat) := stockBlock words 8 182 0x751030201001405030204010015030201000a150302010038150302010036350603023203020401001306070302010015030201000c1503020100392f0608030201240302010e001503020100372e06034103060201001206034103050201001106030204010015030201000a150302010038150302010036340603023203020401001006030502010015030201000b15030201003115030201002e330603060201240302010d0015030201003015030201002f3206
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l6b0 : LevelN true s4T 6 s4d6b0 :=
  stepNew (decCodes p0 9 1379 18 0x2d664e32d67546677474478466b59d92c09898cab7331e6050943d6f7585818b2c5aec39a13118d6761c419c63a73a7f818503004d00c70188d18cee061b4005b1313625a12dbf11f3269c51ed3b66d224da24a2280b6b99816d74ee45335f0adf0ad3d3d38a3da713e0725e14f7fc47c49b5b5b3fc113c397ebbc1157c0d828fc00af85e9e9d8ea9fc154d35b326dd6b3dffcf40c1e9ef81ad8f5b6fe9a04f5154d0266a813db9a6a891a6a0135b326dd6bbffe681837ed8df035b6e79a88681e3514cd54d36e69a86469aab11938188396e5ba23ba03b8770e20ce03e35ae061606009c107728188203340305046e465799b5193804f093ee362eb8daaf9026c66060455454403723f1f33a342223d23011e07cf70d2bcf7254a56808f433023d2eb58fa4a023d4cd5ce05dbcfe734af3dcdf73f117112e71a9709b97bbb2db096ecec1c0bb09b8da571d84dc4b88e7571d80dc4c03bfcf73ce06e7ffe7031e7fa770f1e27cf9b301deabbc09ef503e74dfbd6ab7efbdd659847e3e06c5827b16cecc688c750c063cb94bd018ebdc063add6b8f3d51d3b80c7b2c09ec5ac5bf100565d32014ca9600b7b805bed2c000f60110073f570002801565a0c962202cb163362cb7ff6018b3f1ec5335bad7b76d889601eb1042cbd962d9626d5965ef119a422243b35df75dc85df5d96d095e6908890bbeebb03d21202624242eeec4f5ddda815981599ecd117777dc0642ecbca438b88be8b4bb8babb80e6fa27d3ff40e707320f0456554257b7762374d6b33da7074e74e74e04f6ed88502b402be02bdbb4cfe05664f68982b22ca2a2332c2326575ba04c0edfaaffd9f20abdaffead80c175aef064f01410980cb71dddd3c8901822ea2c80c1f330307d3b914cd7c00d6ddddc77774f75aee26b53bada722dcf035a895bcbe5d5a8ab5a6c0475a056b7f4f4ec654f5aabf350b77bdd815ddddfe22b6b5b82efe816c0dda2ab604db50377f6db50a6db03766a16ef76c0adbbfe22081bad6e7816d11b03cda299aab6dfdb6d0a9b6d5564c4256db96bee6ddbfb79ad666d8d81b03e3de04fe0570056d9b772815b66c6680564b41d9936dc57f13909e127dd8ef01382af8f2800b645545445bad7760c3681f693f308fb40320c32f90613d5ee68a6680fb43303ed3f1007da99a8801269090cbe4185d6b60b304461d70e12c23937fe4d0c95024984b065a604c258230468a604c05858056906120c2f79002b909060c13bbdfb900cb019002b2aac04d6503208b2ca54b2dffa580569002c2f760056c187b609dc058475bff580c09590b0459633259602c2eb5df7dc03bbbef9bbbf3010f17b30c87a4a0f4053f4043af7010ebf880e9dc043eeeedf3777dd6b03bb737430cd054bf76828fa02775e0b7685044a1cf25d400a01a0af65ba6686eefdddd8c02cf7bee81589dd0fba059d633381dd67446703c259fff02cea895bace27777efddf381b97bef02bdf70fbf77740dc51f73ffb8062e5c4ee037112e2efde6b5bc0dc5) s4B s4tp s4l5 (by decide +kernel)
def s4d6b1 : List (List Nat) := stockBlock words 8 164 0x302010e000b06030204130903023303020f01000a060951030201001b050851030201001a0503060201240302010d00390603410306020100190608030201240302010e0031060903023303020f0100380609510302010018050751030201001705030502010015030201000b1503020100313706034103050201001606070302010015030201000c15030201003930060903023303020f010036060851030201001505
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l6b1 : LevelN true s4T 6 s4d6b1 :=
  stepNew (decCodes p0 9 1347 18 0x4041908409840980ae81265d5d6725d12016eb5aeae804ee0280402c511319007151db153111e3a6c3466c46c24a5570956b6b40f856af5785681fa8067afdfac55f67aed2f1019eb10067adef3c0ae7cfffe781803f40cff0f05eaf0adf0035a06020138b020311403975ace01ad03f0271662ab409c56c09c5ae216b58a5c259442c111839eb5c42092c9099fffde7defffa8050e5f40c2e2cb16bb1322130d644e089a050139ea04fe04d409dc09a013e0264567b5dcae5dcb5ab52ccf1c75acc695ebb84c744b860be608319e356b3797c6f6fede6b2279d913e0271d409a013f8138026a04ee64f316d662e2139b7ef0299bd569337e60f9839a9ae6ccd64d540735fb80e6bfe23e9dd9a92b326262ad266f1218ac41805300ef0ca01940d4c0d0ffc321e2a033e8819cf35c1805032fbf7c296f0c44b8f0c86e1be5b96e8e6ce2f227044f80987b81358135026804d409fc098982d2853a88ee885328e662a111e30f11dd98e14759848744f99e5963ca3d2221be06c5946ac58d4d43470c19d09d28086ff7010dfbad61a3c74ee0d3d41acb146ac5ac584aea912e89597402e803535bdd756fc4b5d5d000111779fcb9740a2efd65a16965d44ffb5d6db026b69f46b694495447ea1a9afd9ff7ebb53b901fa91007ea5d6bfbf8803f644be9a6a7d1ad9a05b03011409b8086a6b00e40397bc05c912e040ffe0449944003f808db72d4d8180870e4102f2f00c65e26146198efab5c42594425d25526509fbffdccc4f40277a9f197911918b03df6f200f7d8c5ae32f222f12884f01fb7979fe8c8cfbf63232e67940f181e5acea8cd248c98f5acd09268cd6b48a5813123d56f18c0a58a319adeea6ad66f2c8f19d01e1e6b334f5e7af3ee331e807940f7c0f401e0263c799dc0f6d2aada564276d966df7b7df27209b11eaf35fb76be93e501db73303b6ff88db3d5b54cd44098409af2f11eaf35e04416904bd781b13b92cb0989bff108652810fc7105510366231002a217d7ebdd6b5e20ab658b19b2eb5880858897807af136de2cb01bc0c1ac55b009d8a06f2f658b9565806f21b86f92723d007bd9b39b39c1b67dc67eee079607900f281e027efd99fc0f4151422d44731188c9fb8833884528027b4f93b5b44fb55f99affe059ce68e888c6ff272461f187818c6743a8c6783a842031be660637eeb5818d495194cd5ceece7768c8c43a8c674c67ffd9e110a19d9d3b80b3deee75b652dcee776760ee712cedb4cee712cff67fbb133b9d5531337a66f8c678c02cff88fa24601e8c48c2632fbf7e64c554c02698a0633e9898ba498997b816c09ada0d1adf272205209119ebf40cf86286a033d6200cf5bad73ff113e4480cf34d41a35b340b7c9c804e2a1136716001397b9c5c8d2ce1cffce449541c03f38adb7294d8138b001387a7a67832d607ce7a7d5e703c7b5dc7c47a47e4243225fb92f748e17ba947f3ac0c79fce7bc7bc18f7b8f7ceb5f9cf284c063dee3d0c18f4f523cfe703c7a7a278f4f540c1818) s4B s4tp s4l5 (by decide +kernel)
def s4d6b2 : List (List Nat) := stockBlock words 8 162 0x302722303020423240302712303027023030204222403026f2303026e2303026d2303026c2303026b2303026a0114090302012115070302012015080222030502010e15030502011f15030622070302010d150302016914030201681403020167140302016614030201651403020164000509030201001e0608030201001d060702011303060201240302010d000c0603060201001c060305011308030201000b06
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l6b2 : LevelN true s4T 6 s4d6b2 :=
  stepNew (decCodes p0 9 1036 13 0x20dc09c013f9e942373332a026014a006d15425b09336a387a6cda06d1f502cdb770000a8a824d1517b986b8009ff72c0f5f90ffbae0278cfd4f9513f335813b9a9fe14334bc09d023fa0a5284110464e470f4260026da090a03041c1dd4282a2a0934545ee612ea0e6ea07a00f7f88dc8f3cd719bc738e71cce3c7338f1cce399c713fee581ebf19fa91e7f2e33f1261cc381f87330e1ccc387330e661e4dc306803c7a7a46e7a1a00f1ea1b86880c647948f2fd744110772c0f5fa08200f211e7eae8200f40a7ca81f81ccb03d7776a7f99607aed8ff32d7984fcc8f291e5f2e6cb5816cb03c807a00f7f9b2d4f3c9729f2abb760431760683177ea95c4747dbffff4cc2c14438d7d822fb3e36a78000774670143d4ac7c09718fbaa8f8c3e8a808f03e001babc0098f5ba9f5773fd26919456aee89d46827802642028276dc000dbb600b6fbf69c9b7da3923501f686607da7ffec0c09f6057403392e80f6bed4fd9a99611bdd50a1edf0bda98dbee78bdf1fbfaa81f606b6833556813f6bf5e2f2e7a21289c488ab57c7aa6ba532ee69212942846fc7c7a72468cf55187a75279011e866047a5ee3c0ac0c6023c086506e20ca03d47a98f354371fc3f8799ba0138027f31e3f8098f1e46e44d988c7f0131e06e27fdefbd81ffb335813b9a9ffbf7c04d489b6d3391fb3fbe026ce07ea6f1a22329bc68d004d409f013433378d0a4d828c4c4110294335813b9c104013b9710a1136d2b904013b8c500ff6ed5af689feddab027b76a1f813e02687b5604f691f913602303f6cb5b6528d9b2c09a8138027f3528d96a4d969831473b9c08839dc884212ea21c6a7a95c44f72a389f7ffe7fef79ff67c71019eecc0f8bb9c280f83b44fe0ed1d4ae3b89771f47ba2470d1e72a3a5ee0639d919b7924519b7521d1a537d3712cd315139aeed700b9dd9ae9ceed9b337d660e1d4d730755254a021d7b80875ffc38180e1d10381e121dcee76ba73bb010c766702ec1818dc41826828650fc4504ee0280682c4d3b19a1c5d5cd344d700d6933495693076a20ea63bb307a420e7c1fe881d3ff021ccae8d9e91eb2f6826724523366a12ab44654998010df02204cc84204d1d4d43066820d1d6c96e80c75ee031d6f78e05604347448e0784c7) s4B s4tp s4l5 (by decide +kernel)
def s4d6b3 : List (List Nat) := stockBlock words 8 99 0x8541844183418241814180417f033203ac320751030632037e32037d32030627330851030532037c32037b3203052633037a320379320378320377320376320375320374022308030225240703022424090f22095103023203020f0424030273010005
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l6b3 : LevelN true s4T 6 s4d6b3 :=
  stepNew (decCodes p0 9 981 12 0x15822bface488afca11f2bc7fc4568456fc4b13f339f3cce7cf339e673c0fe79cf39e05208afe457244bf28671e399c78e671cce39c738e2538ffbbefdeefbf7a33ef77d03ffa6456a456d94b13ffbddf40ac115fc8ae4697dc3c7f70f1fdc3fb87f0fe1e47ca9180c1a203068f386880de50c8ad48adb0961a2030942311a344468d111a2237115a115bed2e3444623e54cd604ee8620f4164c087e302e333819f50950d5055d6b2fa5def3e507851f8fc9d7c78fe49ae4e4812403187bd5461e073076facc1cd508d4d5a897366581ecd984fd0a09fa14cc1e9283991e0e1c0fc38140f46eba27ca09b991858522130ba2514de4fc8de029fc0137323cbc27ea0427a009cc07b3665f668881013e9fee5d5dfa7d17603d12ec0cd3e4a75dcd35983d1907f7ecc2f3ee3e771cd94dd4d55d6b2ca5def32507e51f8fca17e3c703b7dc016df7c8c5c9c8f8486af46a6ae24a043476820d1f6ed5813dbb44fc0aedf73d5ef889fbf607fec4a89fc1513e6fc461211088c11f2aa6f27e26fc44d0c4fc8dce29f99a1101338276813dbb567b620e1c5faeddb3248b466f75b7dce97b127f5fac433d41c885818bc4276062b44f9423e544f9bf1184230f15006f3cce7cf339f3cce799cf39e73e216062e4624ca04f9430e61cc0c19ac191812807cdfef77dfbddf7ef5e7deefa26e646148c32947deefb10b0317231255027bdf7be031dc91c4608f95cd9960600e658189013e5332d798c8c291864a8129b76ac0c01dab031ba0576ad7b788c2118782dd23e560400ca571c1ae88043010c80ff4188795cbb9c2834a1068f3851ce1c8ca57071aeab18cd248ce02a349d461f4443c0881c6f210027196ea7f5ffa614440d09fac54439101fc09f48351d4bd504005b411d4da03402388abe20e32a34a30aeb5876bbde2abf106e51ffc417265727241124f9e6b246a6ae54a07ecf62afb3db4122405b2c09b66d041004e0814a415128855b368ea6d03682012dae86038280de8e031302409d0721c3902c0a701a81807188a01c83703d007bfc46fdc6a42794f95) s4B s4tp s4l5 (by decide +kernel)
def s4d6b4 : List (List Nat) := stockBlock words 8 20 0xaf41ae410941ad41084187410741860302010005
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l6b4 : LevelN true s4T 6 s4d6b4 :=
  stepNew (decCodes p0 9 167 2 0xb5a180ce7be991e512bcc060301efab5a18dbc44d04af6898b273fe66e87fc463efd037fa07ff4c8c4f9e06f3c0fe7fd9f2253d6b38227f12b6d07b09814823c18329bc14323d1e381bc70d1e7aa38148fc7fe50c8ad56ac42561827e2500ac1138d180de371131e3c0dc7c61f4943c4df0af1ff115a2d2088ac4fc8f95) s4B s4tp s4l5 (by decide +kernel)
def s4d6 := ((s4d6b0 ++ s4d6b1) ++ (s4d6b2 ++ (s4d6b3 ++ s4d6b4)))
theorem s4l6 : LevelN true s4T 6 s4d6 := (LevelN_append (LevelN_append s4l6b0 s4l6b1) (LevelN_append s4l6b2 (LevelN_append s4l6b3 s4l6b4)))
def s4d7b0 : List (List Nat) := stockBlock words 8 124 0x94108410703320306320305022303020f2303020401140302010e140302010d0005030201000c05030201000b05030201000a05030201003905030201003105030201003805030201003705030201003005030201003605030201003505030201002f05030201002e05030201003405030201003305030201003205
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l7b0 : LevelN true s4T 7 s4d7b0 :=
  stepNew (decCodes p0 8 867 11 0x1f91bfff46afffb6a6e4918ca124d5d6bbfe23ef29e92c62a8586575aeff88fb82cee893e2028be9817fb1977e955d6b33744915744e4e4774f097b0d72c2abad777249dd8a7f49dc8055752f2f9e2a3fd22bad776b4d890f0d1a492bad77654acad946a2375584575535353535bf2820ef1975ec947e3e05393908fd12397d11d9332d941a744e697add72c0afc47d3b92e69cb1dc5477ad51f8f8156a5ccb152099d33243b74691ebf11f353523f55805f553535137a357fdee07e66e67e97b3486e67eb7ae406ede82fa04f6971262a2540ae797a4f868ef3abe6b095d5ba3fcd2e4e4e4e402a6a6a6a6a45155f522aa9bc8ab994ba27c0a5a212866ee2a3b904fc8ca2a4f202827e2504fe397d12e07f8284fc0a7feea8e11aa0909f994549b40514dc2755506a0909bc22bb95baafc0ad7a02a80567d19513f69497bfa7e427e2544fe017ccadc0fefd09faaa0159c46556d25a7c4f694a295128fa9156e056f9015f814ac42508aa9bb1a544ec9d55d40dd54d4d4d4c4afc0dead01ba01bcca037c057b89fb42be39271427e6a6bf503f553535b81fdea03f02a807f3080fec17feb48af704de94a1a9a9a9aa281455b814bc4053e052a9194a148846e806e89c9c826ed0b276a4d293b84a7c0dea501be12bdd40de3101b89ff2727d08fd8d1f19504e27e9dc9703fbb467f6abff503f8b5f5e59570cec2fe4e4e4e452a8656e056e9015f815a8405685115bfd8dff11f137fc47d692ca5c4b680df115ee806f2e80dd40de295d623f1f129f129ffaa2abd592aafc47c4a5c0a5ca0296a88a28148948b11f8fe4f17a771dfe23e257ee56e056e1015b04aa805659195b89f81bad7713fbad7713f2bee09892d62223f403f95407ea07f1080feeb5deee52eb5def917f312f12984913e0529d19450290e80a5d6bbdd6bb9f2af661c2f657012afc0ad3202a805651195) s4B s4tp s4l6 (by decide +kernel)
def s4d7 := s4d7b0
theorem s4l7 : LevelN true s4T 7 s4d7 := s4l7b0
def s4d8b0 : List (List Nat) := stockBlock words 8 5 0x302010004
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l8b0 : LevelN true s4T 8 s4d8b0 :=
  stepNew (decCodes p0 7 24 1 0x2f870acb2749cf955077cc8bd3b9c8afabea2c76e0cc8ee62cbd2fa0a5a) s4B s4tp s4l7 (by decide +kernel)
def s4d8 := s4d8b0
theorem s4l8 : LevelN true s4T 8 s4d8 := s4l8b0
theorem s4L : LowN true s4R s4T 9 :=
  lowSearch s4B s4l8 (by decide +kernel)
def s5T : Nat := 85339617211920366
def s5R : List Nat := [0,1,2,3,4]
def s5E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8),(4,0,16)]
theorem s5B : baseOK s5T s5R s5E = true := by decide +kernel
def s5Z : List SliceD := [(2779096485,9,[1,0,3,4],false)]
set_option maxHeartbeats 0 in
theorem s5Zok : ∀ s ∈ s5Z, SliceProp true s5R s5T s := by
  intro s h; simp only [s5Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact packedSlice (n := 16) (words := 0x7dd6985d54903cd2881c5080) s4B s4L (by decide +kernel)
def s5C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
theorem s5Cok : ∀ c ∈ s5C.map (mkCut true s5Z), CutP true s5R s5T c := cutsGood s5Zok (by decide +kernel)
theorem s5L : LowN true s5R s5T 9 :=
  lowCut (k := 8) (z := 12297829382473034410) (rest := [14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720]) s5B rfl (by decide +kernel)
    (s5Cok (mkCut true s5Z (s5C.getD 0 (0,[]))) (List.mem_map_of_mem (by decide +kernel)))
    (by decide +kernel)
def s6T : Nat := 9114738127375625864
def s6R : List Nat := [0,1,2,3,4,5]
def s6E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,35,39),(3,1,9),(4,1,17),(5,7,39)]
theorem s6B : baseOK s6T s6R s6E = true := by decide +kernel
def s6Z : List SliceD := [(17298308644996116495,9,[5,2,4,0,1],false)]
set_option maxHeartbeats 0 in
theorem s6Zok : ∀ s ∈ s6Z, SliceProp true s6R s6T s := by
  intro s h; simp only [s6Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact packedSlice (n := 32) (words := 0x2032c43073c06136d47177d0a23ae4b27be0e33ef4f37ff) s5B s5L (by decide +kernel)
def s6C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
theorem s6Cok : ∀ c ∈ s6C.map (mkCut true s6Z), CutP true s6R s6T c := cutsGood s6Zok (by decide +kernel)
theorem s6L : LowN true s6R s6T 9 :=
  lowCut (k := 8) (z := 12297829382473034410) (rest := [14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320]) s6B rfl (by decide +kernel)
    (s6Cok (mkCut true s6Z (s6C.getD 0 (0,[]))) (List.mem_map_of_mem (by decide +kernel)))
    (by decide +kernel)
def raw : Nat := 9114738127375625864
def wit : Circuit := ⟨[⟨.and,[5,2]⟩,⟨.or,[6,1]⟩,⟨.or,[7,0]⟩,⟨.and,[1,0]⟩,⟨.not,[9]⟩,⟨.and,[4,10]⟩,⟨.or,[3,9]⟩,⟨.not,[6]⟩,⟨.and,[12,13]⟩,⟨.or,[14,11]⟩,⟨.and,[8,15]⟩],16⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 11 :=
  ⟨wit, legal, by decide +kernel, witOK_sound legal (by decide +kernel)⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 11 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := s6T) (V := 11) (p0 := 13) (p1 := 45) (p2 := 61) (p3 := 63)
    (by decide +kernel) (by decide +kernel) s6B s6L h hlt
end PEqualNP.Outside.V_meta_132914__k11

theorem PEqualNP.Outside.V_meta_132914__k11 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9114738127375625864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9114738127375625864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132914__k11.upper, PEqualNP.Outside.V_meta_132914__k11.lower⟩
