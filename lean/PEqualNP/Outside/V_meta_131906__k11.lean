import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_131906__k11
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
  [[18374966859414961920,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18229723555195321596,47851476196393130,9838263505978427528,2459565876494606882,18446742978492890880,12153149036796881064,280375465148160,18432388630850633676,57421771435671756,12249977906276641280,18413248040372076424],
   [18422818335611355050,225176545447116,17216961135462248174,17940362863843014904,18384537154654240546,11574427654092267680,18446687779573189836,280959580700552,187647121205930,723401728380766730,18085043209519168250,18442521884633399280,18446612720724707464,281251638476748,1080880403494997760,12259548201515919906],
   [13455272147882261178,15914838024376868060,3472328296227680304,3617008641903833650,3684563667122271010,5787213827046133840,6076574518398440532,6144129543616877892,4919131752989213764,6269106340270987008,18394107449893519172,18446649520004508160,3674993371882992384,12288259087233755784,12297828652328593920,14699973487531969536],
   [18422255377067868072,18446463479201071308,144680345676153346,868082074056920076,5497853135693827148,8574984534393648896,9838394347862163336,18412967080791375872,18446743562608443272,730144440490,281097019654056,9570295239278626,38281180957114504,66429108131463404,70932776479359228,71776995251257548],
   [3688504376926679856,4957412933946328268,6124988953138320640,6147507294877799760,12658122850304700330,14973571339666640844,15924971278159633664,17072280789786094828,17207390840222969548,17348130476094714048,18446462749056630818,876173328588,52355144544288954,61925439783567580,1084258154755919628,1229501458975559952],
   [2497847057451721386,2522054274821661440,4972049856076989696,6866968313454157644,8608480056630015744,10342674360942759816,12249978052305529378,12297642465496268970,12297791853048793224,14757170958595522764,18374779942438196480,18374967589559402410,18389040823002136370,18398611118241414996,18422818189582466952,18446463333172183210],
   [18446593444911478528,18446649666033396258,186916976765440,191968863329059498,721149894206818818,732409065076558378,1081443362038484738,1082006320581971716,2531624570060940066,3038287259199220266,3396328892856938274,3689067335470166834,4991190446555546948,5711777382218878788,6148633211964773716,8606510212828919664],
   [9847833801217706154,9982943851654580874,12114867855839766560,12250540864820128258,13402917003337972224,13474975696904305408,13513256877861419912,13522827173100698538,13524516048731159472,13527330841448594362,13889313184910721216,14719114078010526788,14757394382794312704,14766965554206919918,14902075604643794638,15852912584593300480],
   [15963252459116748168,15982393049595305420,15983518966682279376,15986896717943201244,17197820544983690922,17364456273855836410,17365019232399323388,17506321826814554866,17651002172490708212,18082228416801733360,18158790778715962368,18167798115411754016,18226345803934399728,18239856808978087200,18350759642045021866,18360329937284300492],
   [18374403900871474942,18374910784321932288,18420003542893920160,18427322003959250874,18436892299198529500,18441958926089912302,18443084843176886258,18443647801720373236,18446648042535757992,18446686903399861248]]
def h0 : List (List Nat) := [[4,17,1,5,0,2,14,11,3,25,24,12,8,6,7,29],[50,15,16,9,34,33,21,10,32,22,13,30,18,31,67,43],[19,23,37,44,38,60,63,71,27,64,73,75,76,72,77,20],[28,78,36,74,79,88,26,62,81,82,84,85,100,80,83,93],[109,110,122,123,42,58,86,87,90,101,111,115,116,117,118,66],[94,106,113,119,120,125,35,59,61,65,89,91,92,99,102,103],[104,105,107,112,124,41,48,56,57,69,95,97,98,108,114,121],[126,143,153,40,45,46,49,68,96,128,129,133,139,141,150,152],[166,167,168,169,170,39,47,51,52,53,54,55,127,131,132,134],[136,140,142,144,145,146,147,148,149,151,156,157,158,159,160,161],[70,130,135,137,138,154,155,162,163,164,165,171,172,174,175,176],[177,178,179,180,181,182,183,173]]
def p0 : HintCode := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 78) (.fork (.leaf 64) (.leaf 68))) (.fork (.fork (.leaf 73) (.leaf 96)) (.fork (.leaf 108) (.leaf 115)))) (.leaf 18)) (.fork (.fork (.fork (.fork (.leaf 121) (.leaf 122)) (.fork (.leaf 127) (.leaf 44))) (.leaf 35)) (.fork (.fork (.leaf 25) (.fork (.leaf 60) (.leaf 88))) (.fork (.fork (.leaf 89) (.leaf 92)) (.fork (.leaf 103) (.leaf 113)))))) (.leaf 7)) (.leaf 6)) (.fork (.fork (.leaf 2) (.fork (.fork (.leaf 27) (.fork (.fork (.fork (.leaf 117) (.leaf 118)) (.fork (.leaf 119) (.leaf 120))) (.leaf 12))) (.fork (.leaf 8) (.leaf 26)))) (.fork (.fork (.fork (.fork (.leaf 34) (.fork (.leaf 24) (.fork (.leaf 62) (.leaf 65)))) (.fork (.fork (.fork (.leaf 82) (.leaf 85)) (.fork (.leaf 95) (.leaf 111))) (.leaf 11))) (.fork (.leaf 10) (.leaf 14))) (.fork (.fork (.fork (.fork (.fork (.leaf 112) (.leaf 124)) (.fork (.leaf 125) (.leaf 28))) (.fork (.fork (.leaf 69) (.leaf 83)) (.fork (.leaf 84) (.leaf 86)))) (.leaf 9)) (.fork (.fork (.fork (.fork (.leaf 87) (.leaf 102)) (.fork (.fork (.leaf 43) (.leaf 50)) (.fork (.leaf 58) (.leaf 59)))) (.fork (.fork (.fork (.leaf 71) (.leaf 97)) (.fork (.leaf 99) (.leaf 100))) (.fork (.fork (.leaf 110) (.leaf 116)) (.leaf 38)))) (.fork (.leaf 23) (.leaf 36))))))) (.fork (.fork (.fork (.fork (.leaf 16) (.fork (.fork (.fork (.leaf 40) (.fork (.leaf 46) (.leaf 76))) (.fork (.fork (.leaf 81) (.leaf 90)) (.fork (.fork (.leaf 123) (.leaf 37)) (.leaf 22)))) (.fork (.fork (.fork (.leaf 30) (.leaf 39)) (.fork (.leaf 80) (.fork (.leaf 61) (.leaf 63)))) (.fork (.fork (.fork (.leaf 67) (.leaf 91)) (.fork (.leaf 93) (.leaf 94))) (.fork (.fork (.leaf 101) (.leaf 104)) (.fork (.leaf 105) (.leaf 106))))))) (.fork (.leaf 5) (.leaf 13))) (.fork (.leaf 19) (.fork (.fork (.fork (.leaf 31) (.fork (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 114) (.leaf 126))) (.fork (.leaf 29) (.leaf 74)))) (.fork (.leaf 17) (.leaf 52))) (.leaf 4)))) (.fork (.fork (.fork (.leaf 0) (.fork (.fork (.fork (.leaf 20) (.leaf 33)) (.fork (.leaf 45) (.fork (.leaf 79) (.leaf 66)))) (.fork (.fork (.leaf 15) (.leaf 21)) (.fork (.leaf 32) (.fork (.leaf 75) (.leaf 77)))))) (.leaf 3)) (.leaf 1))))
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
def s0d2b0 : List (List Nat) := stockBlock words 8 3 0x20102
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
def s1d3b0 : List (List Nat) := stockBlock words 8 4 0x3020103
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1l3b0 : LevelN true s1T 3 s1d3b0 :=
  stepNew (decHints h0 0 []) s1B s1tp (LevelN_nil true s1T 2) (by decide +kernel)
def s1d3 := s1d3b0
theorem s1l3 : LevelN true s1T 3 s1d3 := s1l3b0
theorem s1L : LowN true s1R s1T 4 :=
  lowSearch s1B s1l3 (by decide +kernel)
def s2T : Nat := 3327647950551526958
def s2R : List Nat := [0,1,2]
def s2E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s2B : baseOK s2T s2R s2E = true := by decide +kernel
def s2Z : List SliceD := [(165,3,[1,0],false)]
set_option maxHeartbeats 0 in
theorem s2Zok : ∀ s ∈ s2Z, SliceProp true s2R s2T s := by
  intro s h; simp only [s2Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact packedSlice (n := 4) (words := 0x1c5080) s0B s0L (by decide +kernel)
def s2C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
theorem s2Cok : ∀ c ∈ s2C.map (mkCut true s2Z), CutP true s2R s2T c := cutsGood s2Zok (by decide +kernel)
theorem s2L : LowN true s2R s2T 3 :=
  lowCut (k := 2) (z := 12297829382473034410) (rest := [14757395258967641292,17361641481138401520]) s2B rfl (by decide +kernel)
    (s2Cok (mkCut true s2Z (s2C.getD 0 (0,[]))) (List.mem_map_of_mem (by decide +kernel)))
    (by decide +kernel)
def s3T : Nat := 1880844493789993498
def s3R : List Nat := [0,1,2]
def s3E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s3B : baseOK s3T s3R s3E = true := by decide +kernel
def s3Z : List SliceD := [(51,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem s3Zok : ∀ s ∈ s3Z, SliceProp true s3R s3T s := by
  intro s h; simp only [s3Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact packedSlice (n := 4) (words := 0x144040) s0B s0L (by decide +kernel)
def s3C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
theorem s3Cok : ∀ c ∈ s3C.map (mkCut true s3Z), CutP true s3R s3T c := cutsGood s3Zok (by decide +kernel)
theorem s3L : LowN true s3R s3T 4 :=
  lowCut (k := 3) (z := 12297829382473034410) (rest := [14757395258967641292,17361641481138401520]) s3B rfl (by decide +kernel)
    (s3Cok (mkCut true s3Z (s3C.getD 0 (0,[]))) (List.mem_map_of_mem (by decide +kernel)))
    (by decide +kernel)
def s4T : Nat := 1736164148113840152
def s4R : List Nat := [0,1,2]
def s4E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s4B : baseOK s4T s4R s4E = true := by decide +kernel
def s4Z : List SliceD := [(153,3,[0,2],false),(90,3,[1,0],false),(60,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem s4Zok : ∀ s ∈ s4Z, SliceProp true s4R s4T s := by
  intro s h; simp only [s4Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact packedSlice (n := 4) (words := 0x1c40c0) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x1840c1) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x1440c2) s0B s0L (by decide +kernel)
def s4C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
theorem s4Cok : ∀ c ∈ s4C.map (mkCut true s4Z), CutP true s4R s4T c := cutsGood s4Zok (by decide +kernel)
def s4t : Tabs := (s4C.map (mkCut true s4Z),[],[[]],[3,4],[0,1,2,5,6,7])
theorem s4tp : TabsP true s4R s4T s4t := mkTabsP s4Cok (by decide +kernel)
def s4d3b0 : List (List Nat) := stockBlock words 8 30 0x31202010403020107040302012504030201220403020133040302011904
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l3b0 : LevelN true s4T 3 s4d3b0 :=
  stepNew (decHints h0 6 [4466002]) s4B s4tp (LevelN_nil true s4T 2) (by decide +kernel)
def s4d3 := s4d3b0
theorem s4l3 : LevelN true s4T 3 s4d3 := s4l3b0
def s4d4b0 : List (List Nat) := stockBlock words 8 4 0x3020103
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l4b0 : LevelN true s4T 4 s4d4b0 :=
  stepNew (decHints h0 12 [0x30552b822441b3b]) s4B s4tp s4l3 (by decide +kernel)
def s4d4 := s4d4b0
theorem s4l4 : LevelN true s4T 4 s4d4 := s4l4b0
theorem s4L : LowN true s4R s4T 5 :=
  lowSearch s4B s4l4 (by decide +kernel)
def s5T : Nat := 434041037028460038
def s5R : List Nat := [0,1,2]
def s5E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s5B : baseOK s5T s5R s5E = true := by decide +kernel
def s5Z : List SliceD := [(15,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem s5Zok : ∀ s ∈ s5Z, SliceProp true s5R s5T s := by
  intro s h; simp only [s5Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact packedSlice (n := 4) (words := 0xc2040) s0B s0L (by decide +kernel)
def s5C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
theorem s5Cok : ∀ c ∈ s5C.map (mkCut true s5Z), CutP true s5R s5T c := cutsGood s5Zok (by decide +kernel)
theorem s5L : LowN true s5R s5T 4 :=
  lowCut (k := 3) (z := 12297829382473034410) (rest := [14757395258967641292,17361641481138401520]) s5B rfl (by decide +kernel)
    (s5Cok (mkCut true s5Z (s5C.getD 0 (0,[]))) (List.mem_map_of_mem (by decide +kernel)))
    (by decide +kernel)
def s6T : Nat := 572528838726256626
def s6R : List Nat := [0,1,2,3]
def s6E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem s6B : baseOK s6T s6R s6E = true := by decide +kernel
def s6Z : List SliceD := [(26214,4,[2,0,3],true),(39321,4,[2,0,3],false),(3855,3,[1,0,3],true),(43690,3,[1,2,3],false),(23130,3,[1,0,3],false),(8481,3,[0,3],false),(21930,4,[2,1,0],true),(43605,4,[2,1,0],false),(15420,4,[1,0,3],false),(50115,4,[1,0,3],true),(13107,4,[2,0,3],true)]
set_option maxHeartbeats 0 in
theorem s6Zok : ∀ s ∈ s6Z, SliceProp true s6R s6T s := by
  intro s h; simp only [s6Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact packedSlice (n := 8) (words := 0x14118234938a) s3B s3L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x3cb3081c3100) s3B s3L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x2882c90800c1) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x34f24b147043) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x30e24b106043) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x348140) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x1411c330838a) s3B s3L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x3cb349182100) s3B s3L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x34b30a143102) s3B s3L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x1c11803c9388) s3B s3L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x141100349308) s3B s3L (by decide +kernel)
def s6C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[])]
theorem s6Cok : ∀ c ∈ s6C.map (mkCut true s6Z), CutP true s6R s6T c := cutsGood s6Zok (by decide +kernel)
def s6t : Tabs := (s6C.map (mkCut true s6Z),[],[[]],[1,4,7,8,9,10],[0,3,11,12,13,14,15])
theorem s6tp : TabsP true s6R s6T s6t := mkTabsP s6Cok (by decide +kernel)
def s6d4b0 : List (List Nat) := stockBlock words 8 17 0x1a0302041b0003020105000302011e05
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6l4b0 : LevelN true s6T 4 s6d4b0 :=
  stepNew (decHints h0 6 [327765]) s6B s6tp (LevelN_nil true s6T 3) (by decide +kernel)
def s6d4 := s6d4b0
theorem s6l4 : LevelN true s6T 4 s6d4 := s6l4b0
def s6d5b0 : List (List Nat) := stockBlock words 8 5 0x3020104
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6l5b0 : LevelN true s6T 5 s6d5b0 :=
  stepNew (decHints h0 25 [0xb2b0e3fb850e20e4,0xb30e8b1b1b33b3b2,1963675884]) s6B s6tp s6l4 (by decide +kernel)
def s6d5 := s6d5b0
theorem s6l5 : LevelN true s6T 5 s6d5 := s6l5b0
theorem s6L : LowN true s6R s6T 6 :=
  lowSearch s6B s6l5 (by decide +kernel)
def s7T : Nat := 175080107024450158
def s7R : List Nat := [0,1,2,3]
def s7E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
theorem s7B : baseOK s7T s7R s7E = true := by decide +kernel
def s7Z : List SliceD := [(42405,4,[1,0,3],false),(43690,4,[1,2,3],false),(3855,3,[0,1,3],false),(61680,4,[0,1,3],false),(255,4,[0,2,1],true),(43605,4,[1,2,0],false),(240,3,[0,1],false),(2565,3,[1,0],false)]
set_option maxHeartbeats 0 in
theorem s7Zok : ∀ s ∈ s7Z, SliceProp true s7R s7T s := by
  intro s h; simp only [s7Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact packedSlice (n := 8) (words := 0x3cd2881c5080) s5B s5L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x24b34f043147) s1B s1L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x2ca2480c2040) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x3ce34c1c6144) s5B s5L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x83187001105) s3B s3L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x3cd2c9184080) s3B s3L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x1c6144) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x2c9080) s0B s0L (by decide +kernel)
def s7C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(4,[(0,0,1)]),(0,[(1,1,2)]),(7,[])]
theorem s7Cok : ∀ c ∈ s7C.map (mkCut true s7Z), CutP true s7R s7T c := cutsGood s7Zok (by decide +kernel)
def s7t : Tabs := (s7C.map (mkCut true s7Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14])
theorem s7tp : TabsP true s7R s7T s7t := mkTabsP s7Cok (by decide +kernel)
def s7d2b0 : List (List Nat) := stockBlock words 8 8 0x53080315083d03
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7l2b0 : LevelN true s7T 2 s7d2b0 :=
  stepNew (decHints h0 0 []) s7B s7tp (LevelN_nil true s7T 1) (by decide +kernel)
def s7d2 := s7d2b0
theorem s7l2 : LevelN true s7T 2 s7d2 := s7l2b0
def s7d3b0 : List (List Nat) := stockBlock words 8 48 0x20153040c00220047151300032200153408040002016504030201130201153d04490201130015080d0403080d0604
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7l3b0 : LevelN true s7T 3 s7d3b0 :=
  stepNew (decHints h0 4 [7850955]) s7B s7tp s7l2 (by decide +kernel)
def s7d3 := s7d3b0
theorem s7l3 : LevelN true s7T 3 s7d3 := s7l3b0
def s7d4b0 : List (List Nat) := stockBlock words 8 128 0xf41140003230c410049220003472300037d02140003027b0105000302012d05000302011f050c419200320047020115050003020171050c000301070500030201140002011534050003020169050c00030114003100030215140003020708050c0302011400020115140003010714000301080d0500030208140302010d0605
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7l4b0 : LevelN true s7T 4 s7d4b0 :=
  stepNew (decHints h0 71 [0x222bcb7cb2b2bcb2,0x22441448b0b8b78b,0xb42545c0075c7b1c,0xbfb3b421c5541447,0x58048b8b5c4d53b1,0x2b0b2b556b560552,34059]) s7B s7tp s7l3 (by decide +kernel)
def s7d4 := s7d4b0
theorem s7l4 : LevelN true s7T 4 s7d4 := s7l4b0
def s7d5b0 : List (List Nat) := stockBlock words 8 54 0xc000302140003027a010500310003020115050003020107050003020122050003020108050002011904000302010d05000302010605
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7l5b0 : LevelN true s7T 5 s7d5b0 :=
  stepNew (decHints h0 182 [0x722358830c32c323,0x223cb00e30e2b0e2,0x60bfb06b5885005d,0x3e2b6b0e2bcb2b2b,0xe27b3e2b5e25e42,0x11e27b03b1f05885,0x88a2250b5c70e21c,0xb50e855850e2b0e5,0xb22037d058850e27,0xeb5db544fb6c0e27,0x50e40e2120e2b0e5,0xd5bb5951e8585588,0xdc3b2e21c1e23b5b,0xb0e50e8524d253b6,0x4b2bdc5c6c8553e2,0xb9b1e2b6b1e2b232,112452282]) s7B s7tp s7l4 (by decide +kernel)
def s7d5 := s7d5b0
theorem s7l5 : LevelN true s7T 5 s7d5 := s7l5b0
def s7d6b0 : List (List Nat) := stockBlock words 8 5 0x3020104
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7l6b0 : LevelN true s7T 6 s7d6b0 :=
  stepNew (decHints h0 26 [0x2020b8217b2fb26b,0xb80075c06881c2cb,690]) s7B s7tp s7l5 (by decide +kernel)
def s7d6 := s7d6b0
theorem s7l6 : LevelN true s7T 6 s7d6 := s7l6b0
theorem s7L : LowN true s7R s7T 7 :=
  lowSearch s7B s7l6 (by decide +kernel)
def s8T : Nat := 166072770328658510
def s8R : List Nat := [0,1,2,3]
def s8E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s8B : baseOK s8T s8R s8E = true := by decide +kernel
def s8Z : List SliceD := [(4080,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s8Zok : ∀ s ∈ s8Z, SliceProp true s8R s8T s := by
  intro s h; simp only [s8Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact packedSlice (n := 8) (words := 0x28b209187105) s4B s4L (by decide +kernel)
def s8C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
theorem s8Cok : ∀ c ∈ s8C.map (mkCut true s8Z), CutP true s8R s8T c := cutsGood s8Zok (by decide +kernel)
theorem s8L : LowN true s8R s8T 5 :=
  lowCut (k := 4) (z := 12297829382473034410) (rest := [14757395258967641292,17361641481138401520,18374966859414961920]) s8B rfl (by decide +kernel)
    (s8Cok (mkCut true s8Z (s8C.getD 0 (0,[]))) (List.mem_map_of_mem (by decide +kernel)))
    (by decide +kernel)
def s9T : Nat := 157065433632866862
def s9R : List Nat := [0,1,2,3]
def s9E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem s9B : baseOK s9T s9R s9E = true := by decide +kernel
def s9Z : List SliceD := [(26214,4,[0,2,3],false),(43690,4,[1,2,3],false),(3855,3,[0,1,3],false),(255,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s9Zok : ∀ s ∈ s9Z, SliceProp true s9R s9T s := by
  intro s h; simp only [s9Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact packedSlice (n := 8) (words := 0x24a34e042146) s1B s1L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x24b34f043147) s1B s1L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x2ca2480c2040) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x1c61440c2040) s2B s2L (by decide +kernel)
def s9C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
theorem s9Cok : ∀ c ∈ s9C.map (mkCut true s9Z), CutP true s9R s9T c := cutsGood s9Zok (by decide +kernel)
def s9t : Tabs := (s9C.map (mkCut true s9Z),[],[[]],[1,2,5,9],[0,4,6,7,8,10,11,13])
theorem s9tp : TabsP true s9R s9T s9t := mkTabsP s9Cok (by decide +kernel)
def s9d2b0 : List (List Nat) := stockBlock words 8 8 0x84e0303083e03
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9l2b0 : LevelN true s9T 2 s9d2b0 :=
  stepNew (decHints h0 0 []) s9B s9tp (LevelN_nil true s9T 1) (by decide +kernel)
def s9d2 := s9d2b0
theorem s9l2 : LevelN true s9T 2 s9d2 := s9l2b0
def s9d3b0 : List (List Nat) := stockBlock words 8 28 0xc002200050308040002014e0400030833040302013e040003080d04
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9l3b0 : LevelN true s9T 3 s9d3b0 :=
  stepNew (decHints h0 4 [12336]) s9B s9tp s9l2 (by decide +kernel)
def s9d3 := s9d3b0
theorem s9l3 : LevelN true s9T 3 s9d3 := s9l3b0
def s9d4b0 : List (List Nat) := stockBlock words 8 28 0x1b410c00320005030201050003020804000302013305000302010d05
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9l4b0 : LevelN true s9T 4 s9d4b0 :=
  stepNew (decHints h0 19 [0x8b2b1b442b42042,359528085531]) s9B s9tp s9l3 (by decide +kernel)
def s9d4 := s9d4b0
theorem s9l4 : LevelN true s9T 4 s9d4 := s9l4b0
def s9d5b0 : List (List Nat) := stockBlock words 8 5 0x3020104
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9l5b0 : LevelN true s9T 5 s9d5b0 :=
  stepNew (decHints h0 18 [0xb8533b56e22b20e4,2240514049]) s9B s9tp s9l4 (by decide +kernel)
def s9d5 := s9d5b0
theorem s9l5 : LevelN true s9T 5 s9d5 := s9l5b0
theorem s9L : LowN true s9R s9T 6 :=
  lowSearch s9B s9l5 (by decide +kernel)
def s10T : Nat := 114843542871343512
def s10R : List Nat := [0,1,2,3]
def s10E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s10B : baseOK s10T s10R s10E = true := by decide +kernel
def s10Z : List SliceD := [(21845,4,[2,3,1],false),(13107,4,[2,3,0],false),(61680,4,[0,1,3],false),(3855,5,[0,1,3],false),(4369,3,[2,3],false),(240,3,[0,1],true),(1290,3,[1,0],false),(780,3,[0,1],false),(2313,3,[0,3],false)]
set_option maxHeartbeats 0 in
theorem s10Zok : ∀ s ∈ s10Z, SliceProp true s10R s10T s := by
  intro s h; simp only [s10Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact packedSlice (n := 8) (words := 0x38a182308100) s5B s5L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x349141308100) s5B s5L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x38f30d187105) s5B s5L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x2ca2480c2040) s4B s4L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x308100) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x1c6144) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x2880c1) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x2480c2) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x2c80c0) s0B s0L (by decide +kernel)
def s10C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(3,[(0,0,1),(1,0,1)]),(3,[(0,0,1)]),(6,[]),(3,[(1,0,1)]),(3,[(2,0,1),(1,2,3)]),(7,[]),(3,[(2,0,1)]),(3,[(3,0,1)]),(8,[]),(3,[(3,1,2)]),(3,[(3,0,2)])]
theorem s10Cok : ∀ c ∈ s10C.map (mkCut true s10Z), CutP true s10R s10T c := cutsGood s10Zok (by decide +kernel)
def s10t : Tabs := (s10C.map (mkCut true s10Z),[],[[]],[3,4,7,8],[0,1,2,5,6,9,10,11,12,13,14,15])
theorem s10tp : TabsP true s10R s10T s10t := mkTabsP s10Cok (by decide +kernel)
def s10d3b0 : List (List Nat) := stockBlock words 8 66 0x8e210204008f20010400031255040021026e04002127030c5d01130c002726040020016b0400202403105c021310002423040003074f040201514d040201524c04
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l3b0 : LevelN true s10T 3 s10d3b0 :=
  stepNew (decHints h0 18 [0x3000e1b00330071b,946179]) s10B s10tp (LevelN_nil true s10T 2) (by decide +kernel)
def s10d3 := s10d3b0
theorem s10l3 : LevelN true s10T 3 s10d3 := s10l3b0
def s10d4b0 : List (List Nat) := stockBlock words 8 176 0x1b0003120705000302016f050003020743050c000312140c00050127050c00225d00020126050002272504000302016d05000302016c050002200152050003450114000302432805000301074005100003121410001a022405100002135c00020123050001242204000302016a050003020168050021020151050003024414000301400805000302014f052a03020167051403020166052a411403020114000312071e05002102014d05000220014c05
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l4b0 : LevelN true s10T 4 s10d4b0 :=
  stepNew (decHints h0 85 [0x5c845d1c78011b80,0xb00eb05e71c73575,0x3bb2e3bb331e01b1,0xc3e04d1e04d0301e,0xd05e1b11b351b555,0x93392e3001e1b00b,0x5c3e0a1e0a0301e3,376965]) s10B s10tp s10l3 (by decide +kernel)
def s10d4b1 : List (List Nat) := stockBlock words 8 94 0xc10320f0003120410000380020510000220040003120244050c002113000312451497411b2a3296411b14032300038323000382239400212300217f0214000302791400030278140c000376149300022014000220740105000302015505
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l4b1 : LevelN true s10T 4 s10d4b1 :=
  stepNew (decHints h0 68 [0x1b7b1b04b1b085d8,0x770800c2850e06c0,0x1e704854776bdc0,0x877bd74e05441e1b,0x2e0881b1b0051e08,0xe00e38e0eb1b]) s10B s10tp s10l3 (by decide +kernel)
def s10d4 := (s10d4b0 ++ s10d4b1)
theorem s10l4 : LevelN true s10T 4 s10d4 := (LevelN_append s10l4b0 s10l4b1)
def s10d5b0 : List (List Nat) := stockBlock words 8 155 0x3020143050c5100030201270500310005320003020126050c41100002011400020142250500030141040c0003231b0003020128060003020140051051000302012405000201252c050031001a320003020123050c41100002011400020142140002012c2205000302500410000302141b00030201080600031202011500030201071500030201281500030201081e060005010d04001a020604
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l5b0 : LevelN true s10T 5 s10d5b0 :=
  stepNew (decCodes p0 6 460 5 0x760803c403fbdeb86494907e8f82fa585f7b1231699b4725c278b2c4f2d1e127bd487866b2c1e29c888f2039083f1bc1999c41fd1f07c49694daf833ef4ce21987e998f83e0ccccbf4399dc1ccfbd92168fc93d97f0fe64e9ccc42f81e0bc3eb481e240e50de144104843e02f13fff9a0ee207d87892fbc5a8fbdb8ec525e168feade9568da5361fa3d6f7b3ad8722cb45a87e90a03ccc735b3cb4f7a1d63f203c5ab43c5a1e407841d6c42f8197c80c9c77a9e17883fb2446c1e0f893bd24a48bc4d8bf76883f07c6db17e87dbbdb9290f61e23c3f90f03e39acbe0782f0fad1126022c3e42f9104120903c090f703e0fb81f16adb5b2075a5e27fff09c5103c83c48455f3dde943629ea7b673ab76f8c438d9a7a5188e21f27b731b8a0711d14f4b1c5034bc2787e2e20fd8f84f0fc1441f2) s10B s10tp s10l4 (by decide +kernel)
def s10d5b1 : List (List Nat) := stockBlock words 8 103 0x1041000522008c220c411041001a220089220013220088220087220086220085222a31143195410c410c5110410f412a41140003231b0003122400038123034622002122000345021400030277140302751300022013000302440105000312131b000302010706
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l5b1 : LevelN true s10T 5 s10d5b1 :=
  stepNew (decCodes p0 7 357 4 0x113c2781e20781f03c078be2ed29e17e8fb5f07ffc7f03e0785f03c07849e13c1f01c83c0f843fa5e3782249f21fd2f1bc4f21fd7f77c97c5785fa3ec7f4bc6f13c87f73c2fd1f63fa5e17edf2305900b07ff0fda36a636a8ffe1758bc58bcb5f03ec3c7799b858a05e22ea7a94f07c0f20f01e11753d4afb5e5771076577d4f567cb762b07ff2ec8ba9eeae8ea6c753f93cbaef627b4f078de07c2f01e43783e1fc26f07e3344d9e6e30f3a7227fc8ea6ed36df25fab73d4e325a4c78d243f89ef521e5d03e0780f225d780ffe08ab31ed6f300be074c756ea489249d618ad61d61fdc70e3d82cdaa79aaf220dbcbbb46d70ca9e5e3ef493d) s10B s10tp s10l4 (by decide +kernel)
def s10d5b2 : List (List Nat) := stockBlock words 8 36 0x10001a13100003121400038402040c0005130c00031214000348130090220c0005020105
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l5b2 : LevelN true s10T 5 s10d5b2 :=
  stepNew (decCodes p0 6 112 2 0xa3c075a82cb4883e030f884501e5c0f81e27e4f05e0f0887c178de2bdc780f948e73220f8531f12ee03c281f03c4b469e0bc1e5d8f82f1bc4f25f127617893a7e5bf80f61e27cb) s10B s10tp s10l4 (by decide +kernel)
def s10d5 := (s10d5b0 ++ (s10d5b1 ++ s10d5b2))
theorem s10l5 : LevelN true s10T 5 s10d5 := (LevelN_append s10l5b0 (LevelN_append s10l5b1 s10l5b2))
def s10d6b0 : List (List Nat) := stockBlock words 8 107 0x522001a221b410c41100032000532001a032300031202140003022f0105000302010e050003020107050003020142050002012504000302012805000302012c050002012204000302010805000302011e05000302013305000302011905000302010d05000302010605
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l6b0 : LevelN true s10T 6 s10d6b0 :=
  stepNew (decCodes p0 7 631 7 0x2f02761ea75874c41345a348f59dd1f2cbc469c0d27d67764295440083a43c24a4bf47a7bdef17ed978497ed3c5fa45e121fa94cc4c1b16230f7109cc4272de2ec3e46e6203d14e8b5c35e32ce0332449d393219869c411939d2c3944256884ac3e3f5a36b60169224e9c8315a04d10bc1107589e5a22a300112750e1093ff8b4e9b0e91f114cbf4ba91fd497965ffc4732fdbea47f5293f049d249497848d99b1cd01e6003c4a47c67753ce75f8704f08bd916db226f01ecfc5da523ed63d5ffe141e6c244f09e3f89e5044948f2c8f47c4e32f24d1393eb988ee7f6fc87dedb2280e4800e4948f279f4bd9722f107c334fc11785031f03e1378820b0f0b00f1c688a1321140e13c3e1274b3c94fcd29e899cc4cc3c11ef0ac83d91351c0fb883ec47da523ef9bd5f2ecbc5978c71f883e280f81f2e3c0e31041e1b0e24c741b19b0623e58f4944ba5a0d3b59ec61b37961cba5e567cb9e81e44e630f24a479103a5e1728f096f090fd4a7a3668cf923fa9b0fd6e30fd20f0cc71e2ed2fe243f5291f65e03d9452fe07b1e91f12de0892fc8bc072f9a53c0e494f0bee204e27f97638dda523ee30fb3e07b1f13e42f288584f08b8c44948f217bade1f2) s10B s10tp s10l5 (by decide +kernel)
def s10d6 := s10d6b0
theorem s10l6 : LevelN true s10T 6 s10d6 := s10l6b0
def s10d7b0 : List (List Nat) := stockBlock words 8 5 0x3020104
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l7b0 : LevelN true s10T 7 s10d7b0 :=
  stepNew (decCodes p0 1 28 1 0xf93de4f42768b99827a223412cd5fc371c9b398864948d2631) s10B s10tp s10l6 (by decide +kernel)
def s10d7 := s10d7b0
theorem s10l7 : LevelN true s10T 7 s10d7 := s10l7b0
theorem s10L : LowN true s10R s10T 8 :=
  lowSearch s10B s10l7 (by decide +kernel)
def s11T : Nat := 659200170678154
def s11R : List Nat := [0,1,2,3,4]
def s11E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,3,19)]
theorem s11B : baseOK s11T s11R s11E = true := by decide +kernel
def s11Z : List SliceD := [(2863311530,6,[2,1,3,4],false),(3233857728,4,[0,3,4],false),(252645135,7,[0,3,1,4],false),(168430090,4,[1,3,4],false),(858993459,5,[0,3,2,4],false),(3284386755,7,[0,3,1,4],false),(1717986918,5,[0,3,2,4],false),(33685761,3,[3,0],false),(151587081,4,[0,3,4],false),(655520,3,[1,2],false),(12291,3,[0,2],false),(3084,3,[0,3],false),(65535,6,[1,2,0,3],true),(49344,3,[0,3],false),(2720,3,[1,2],false),(252702960,8,[0,3,1,2],false),(817901760,4,[0,1,4],false),(3075,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem s11Zok : ∀ s ∈ s11Z, SliceProp true s11R s11T s := by
  intro s h; simp only [s11Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact packedSlice (n := 16) (words := 0x6df65d4d74552cf24d0c7045) s9B s9L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x7de5d63ce1c6) s5B s5L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x6da4d26584502ca0c2248040) s7B s7L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x45365b04324b) s1B s1L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x75c55465845034c144248040) s8B s8L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x7de5d66584503ce1c6248040) s7B s7L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x75e55665a45234e14624a042) s8B s8L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x651200) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x6d84d02c80c0) s5B s5L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x4d11c5) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x34c040) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x2ca0c2) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x20a30e24b34f002106043147) s6B s6L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x3ce1c6) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x2c91c5) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x69b49361941138f18730d105) s10B s10L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x75c5d634c1c6) s5B s5L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x2ca040) s0B s0L (by decide +kernel)
def s11C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,2)]),(3,[]),(4,[]),(5,[]),(2,[]),(6,[]),(2,[(0,0,2),(1,1,4)]),(0,[(1,1,2)]),(0,[(1,0,1),(1,1,2)]),(7,[]),(8,[]),(0,[(1,1,2),(3,3,4),(1,0,1)]),(9,[]),(10,[]),(4,[(2,1,3)]),(11,[]),(0,[(1,1,2),(3,3,4)]),(6,[(2,1,3)]),(2,[(0,0,2),(1,1,4),(3,3,5)]),(12,[(0,0,2)]),(0,[(1,1,3)]),(0,[(1,0,1),(1,1,3)]),(0,[(1,0,1)]),(13,[]),(2,[(0,0,2),(1,1,3),(3,4,5)]),(2,[(0,0,2),(1,1,3)]),(2,[(2,1,3),(0,0,2)]),(0,[(1,2,3)]),(5,[(2,0,2)]),(4,[(2,0,2)]),(0,[(2,1,2),(1,0,1)]),(0,[(2,1,2)]),(14,[]),(5,[(2,0,1),(0,0,1)]),(5,[(0,0,1)]),(2,[(0,0,1)]),(12,[(0,2,3)]),(5,[(0,0,1),(1,3,4)]),(5,[(0,0,1),(1,1,3)]),(5,[(2,1,3),(0,0,1)]),(5,[(2,0,1)]),(12,[(2,2,3)]),(2,[(2,0,1)]),(5,[(2,0,1),(1,3,4)]),(5,[(2,0,3),(2,0,1)]),(5,[(2,0,3),(2,1,3),(2,0,1)]),(5,[(2,0,1),(1,1,3)]),(5,[(2,1,3),(2,0,1)]),(12,[]),(5,[(2,0,3),(1,1,4)]),(5,[(2,0,3),(2,1,4)]),(5,[(2,0,3)]),(5,[(2,0,3),(2,1,3)]),(15,[(1,2,3),(1,0,1),(0,3,5)]),(0,[(1,1,3),(3,2,4),(1,0,1)]),(0,[(2,1,3),(1,0,1)]),(5,[(0,1,2)]),(5,[(1,1,3),(0,2,4)]),(2,[(0,1,2)]),(16,[]),(2,[(3,1,2),(2,0,4)]),(2,[(3,1,2)]),(17,[]),(0,[(1,1,3),(3,2,4)]),(0,[(2,1,3)]),(2,[(1,1,3)]),(5,[(1,1,3),(0,0,4)]),(5,[(2,1,3),(1,1,3)]),(5,[(2,1,3),(2,0,4)]),(2,[(2,1,3)])]
theorem s11Cok : ∀ c ∈ s11C.map (mkCut true s11Z), CutP true s11R s11T c := cutsGood s11Zok (by decide +kernel)
def s11t : Tabs := (s11C.map (mkCut true s11Z),[],[[]],[1,3,7,8,9,10,12,14,17],[0,2,4,5,6,11,13,15,16,19,21,23,24,25,26,27,28,30])
theorem s11tp : TabsP true s11R s11T s11t := mkTabsP s11Cok (by decide +kernel)
def s11d3b0 : List (List Nat) := stockBlock words 8 34 0x430140a0404140a29044a000a0604000a061d04000a0813020a063a040a060b1104
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11l3b0 : LevelN true s11T 3 s11d3b0 :=
  stepNew (decHints h0 1 [1]) s11B s11tp (LevelN_nil true s11T 2) (by decide +kernel)
def s11d3 := s11d3b0
theorem s11l3 : LevelN true s11T 3 s11d3 := s11l3b0
def s11d4b0 : List (List Nat) := stockBlock words 8 144 0x400010a3f054a000501140400052d140400051f14160432040c00230904320430020a140405022304020a291404000a0d060504000a063c0504000a063b050005010e1400010a13000501061d050002010a3a0504410f4100052204410f41001322001303011705040f0523040f13011404020a060b0504000a061405010e2300010a230501060b11050502060b1805
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11l4b0 : LevelN true s11T 4 s11d4b0 :=
  stepNew (decCodes p0 1 30 1 0x33c01f3557987d4001be6661d4cccfe6f3c8af33e6af3579aabcd5) s11B s11tp s11l3 (by decide +kernel)
def s11d4b1 : List (List Nat) := stockBlock words 8 104 0x414008d1409040f23162b32091c320931323841610432045e320f370005140414008b1409040f23091c323804320f37001314091c0f03010504000501560504140013310400011404001f0a040400011f7205040005230400130136050430000a1404000a290805
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11l4b1 : LevelN true s11T 4 s11d4b1 :=
  stepNew (decCodes p0 1 26 1 0xd8cf2666767661d76d4d358ea0d9cc999d9e45562d3dba) s11B s11tp s11l3 (by decide +kernel)
def s11d4 := (s11d4b0 ++ s11d4b1)
theorem s11l4 : LevelN true s11T 4 s11d4 := (LevelN_append s11l4b0 s11l4b1)
def s11d5b0 : List (List Nat) := stockBlock words 8 160 0x50113000302010e15000301071400030201061d0604510f51000302011404510f5100030107170509000533040f030224040005590115040502010e15040002010a150400053304001333040f03010715040005010d1504050201060b06040005010e150400010a14040005010615000501230302010e24030201060b1106040005020615000502012400030823000219230302060b180509040005014b06
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11l5b0 : LevelN true s11T 5 s11d5b0 :=
  stepNew (decCodes p0 6 170 3 0x1f6675133b80f59c6badc04c4e00f7009c15113d8098797a3d1e774602e276726673e1e2767674e135989c1007580a302afcd5722ad35cde7a80a324db358dcc05816302abcf9ad35f9c5c8a8073d9cdd986721d53e5e600b958aaf3f9ae4556080ba87803afcd5e6bcd0ebcd5583a7ebfbf2a910f287aa53fbf115e3e69452afefcaa4502a395b1) s11B s11tp s11l4 (by decide +kernel)
def s11d5b1 : List (List Nat) := stockBlock words 8 185 0x400030201150400030107540609040302011509040301073506040005020115040002010a2906040005010e410604000a0804040002011f640604000502016306041400013205040005013f05090400050115040005010e150400010a14040001320d052b0400030215160442040c000524090405334a0003020115090442040003022e15040003022d15040003021f1504000533090403020e15040032040005020a15040005010d060604000501063c0604000501063b06
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11l5b1 : LevelN true s11T 5 s11d5b1 :=
  stepNew (decCodes p0 7 148 2 0x638b1d997baeaef340fc7abbe97ae7f1c89b94fb7c0fed26e6183e5cdce2752e1bf8c3edf00c1d59e67adf192ed60b54d5aaa8e5d4a60d9c86ce41d77a60c5f21832860c1d7549860d72613c765b51786ad7b545783ade210a5e098f252d357800f1536bd40c03487eaed71bdc6ed32f07b5347b54dc7547b52e37886784) s11B s11tp s11l4 (by decide +kernel)
def s11d5b2 : List (List Nat) := stockBlock words 8 152 0x9314238516151600442045e420f37000302010604000502012e0604000501580504000502015706040005012d050400052316040003011f060400050201730604000302015606160442040c000524040005482409040502010e06160432040c0023095198044204300002010a06040003020136060904000524090400132409040f33091c4238516004420f370003011504000301360706
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11l5b2 : LevelN true s11T 5 s11d5b2 :=
  stepNew (decCodes p0 7 146 2 0x4d1c2650eb684cd10e2710135a108aa1cc03ad8817ced155e1ab6d83ea558b6dddb6c868f070da6c86c9a3a8386c9bc1d6de72183254dd96aaa42e1a83060eaf8d98181e261deaace27d6c35d87d5af6aef6ef2aaaf2de72aa705bce76eb00c4d9344e48769bf8770aa54aabb80aabb812a5b31559dbd66c0) s11B s11tp s11l4 (by decide +kernel)
def s11d5b3 : List (List Nat) := stockBlock words 8 60 0x1c41310432040f3204140005141c0432040f00131416511c040f0003152b515f0442043042045b003304005a052409040f33162b42091c0003020106
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11l5b3 : LevelN true s11T 5 s11d5b3 :=
  stepNew (decCodes p0 7 95 2 0xeb61cba68f53e6107aa38be56e5541dced807a1c1028fe19fc9fd4bd7543d4b86bbf85860eb45454a87e4f9853a4cce155bcb1551fc9fd4b57812d2179cb71af579cf561f3798ab77e1dc90b974d5) s11B s11tp s11l4 (by decide +kernel)
def s11d5 := ((s11d5b0 ++ s11d5b1) ++ (s11d5b2 ++ s11d5b3))
theorem s11l5 : LevelN true s11T 5 s11d5 := (LevelN_append (LevelN_append s11l5b0 s11l5b1) (LevelN_append s11l5b2 s11l5b3))
def s11d6b0 : List (List Nat) := stockBlock words 8 193 0x961160452040c0003020116040003020e1504000302010d06070400030201063c070400030201063b07000302011d0504000533090003022404000302590116040302010e15040003330400030201071604000301081504000201191504000302010d1604030201060b06040005011404000302010e1604000302010616000302010b110604000502011504000308140400021914040003020615000302010b1806040003020162060904000302014b0709610400030201150400030201063907
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11l6b0 : LevelN true s11T 6 s11d6b0 :=
  stepNew (decCodes p0 8 532 7 0x8de00dd30d1a4a10ea96ddadb91e5355665343e6bae0e1d35a20e0840f92458091c87c0a5e6cc5709a10e64e43e19bf10eca62aa0a6dd3edf10f7009c784ef1bb5eaf05feaa62ea262ea1e2ea00bceb82ce2b515531f58ab88f593e3ebac8f2a081545e532f097db02ae300f52965944449eb81f0a8421ca550846970a8727cf8217c31189708c6cdf076031382ab342f9f76ec2122cdc1881c103e5518d4560803b8a952ee5c1901dca10875f9a970949d5f2a85576bb2e12ea10972b2252709450f51a15593bb2e1b4a6e00f401d4ab8ab153311f39e6a6dc2a6a6514a1c234b87f7e5136f5e7a9dcf4987ab396c7c5ea5e1464d2e63de58b72c69cb9b891c82c5b956080b942628a58944a55836ed803ac102750f0075000eb954a43f4ad3e9543f4aa3facd58f3583caf5b99c875f9bffea922fdfb3fb31cac8c7fe5117efd9fd97e53cd4c2a6a65c369a842a44514aa1c3fbf0542a6a61ca55361803cc787225070fcd6787f4106dda10904b392e1c8dcfecb576d4bb087302ce6ad38d49c5046e421fc153ce478d53cfecb576d4bbb86e42a79fdc05) s11B s11tp s11l5 (by decide +kernel)
def s11d6b1 : List (List Nat) := stockBlock words 8 175 0x4001323095116511c0442040c42040f00032409040003020107070400030201150400030107350604000302010e410704000301072c060400030201500604000523090442041400032404000346240400032f011504000307080509040002240400022f011906040002011404000108320504000302013f0604000502013e060400052316040003240904000302011604000302010e1604000301081504000201190d060400053309040302010606
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11l6b1 : LevelN true s11T 6 s11d6b1 :=
  stepNew (decCodes p0 8 694 9 0x28e11c32e55e6f37fa0f7598cbdd643bae4dd75dd7047be0be7c7d9a9c6b361877458ee7d183841c68d9b1c3550eb6ed687be9f46b8b2588e07b88c3d6862c6b5f460efb7d5e8c1df0fbac077156632ae1eaf05bb7c3d640f7d2f983a870c81ee668fa80c0397a2c6f9f448f611a3bae0eb753e65aeb0187087b965ac86b5d9aeb971559b1e35871dd4c3b96a070a3aa1a941851c810f0b86e50d20d6eb9abb687ccc9c30831e1bae087b8373e0c50df5d776ec2122d960c08c3727bc1d478642eafa0fb0848b6cc1c32653843dd9c876d916cd39b986da6831cdcc25eebeabfa2f7003be8ba97bb41dec5fa0ee727411ea15ea3c6a8f1add59a9d47db755f403a87087d9203f6a0dd4bec3ed55384aedb6087d834023d65cdb681dce2ab70ddca13ba9fbb60f7bf60e41283a84a2ae4ee4d5478d28b8d3e50f593932e549d879328b8487c9b9c9b9a64d2e75d6207d6bf4bef60e9eaf55fd0f52fb2436dba7fb400fa4ea3ef4dbb1c471b5b5a3d4bdb536eda1343225ab761f2b79c9fbcde47ad87c8fb899ccd8faeb2a1e47175bcd87c8650cc00d0e0d10b0c68e43cb61c9722c249d19f81fa61ed6dadcdbb6e40f727072e238bad38d54a875c98f7b32d0a01d437101f707accd36da0773907d0b927761e4ca0f42217727274079527983c98fa0e6e7261d326e7ce9553b54c05564320d31fd03bae8de9343f4b9ae1af5d66ef32eff1b904def03821a7a54348ade534e34883a8421ca551ba6) s11B s11tp s11l5 (by decide +kernel)
def s11d6b2 : List (List Nat) := stockBlock words 8 147 0x400058a2499512b511c5131515f0442040f42041442045b00330400913304005a0324040003462404007e021409040003027c1609040003022f0107096104000302012e06040003020158060400030201570604000302012d0604000302011f0604000533090442096116612b0452040c0003340400034802010e0704003204000502010a0604000302017006040005010705
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11l6b2 : LevelN true s11T 6 s11d6b2 :=
  stepNew (decCodes p0 8 666 9 0x19c9f5b0f95bce43dac1611327ef3d3f0facde62ad8d0856dab697c50f33925a1094ab3222a346842236d5b4221b97046a464e3af19f1a102e343ad0d30d6bea81db56d3e845df0f81d6dc6b13a30f50f0fad38efadb0d66724b72514ab3234f86dab6ae5e72a65a3ae1bf0aabc78ebd4c355a21ee3543bae0eb352c46183f31043c596b51ad1be658fa8fb6eb63e80423ec2ab6830eb1e8291ffc1fdfb236dab6ae587c998eb06fff4754f7d3e9ddf4fa69ec78496dadadfdf9489739b6bf357fac3e6e7e97fae1a0eac610ff895bfeaea1ec7847d8421eca3857ff54ff4c9c1155b155da4e287a941c8db789468445107423111bc02e34444469128d26aeda9761f21d687ba01ddbe0e8db6c8c8c1df231056d18d687b689f3e1e8db6c8c39f1a9a708753dbb48b6b576d4bb0f90eb77d8ddcf0eed4dcd761f36db07cc1d7695cb107b1fb0fcdb6d27061880404e8d013343e05e85d750ce6947b7366a04d39a01fc63d003e817bae12c3934c8e1d303ef77ba071fe9735e35ebacdde6481187b971ce81c111281cb0cf8dfdf8794aa374c1d37e991adbb5ab5239634685722210bc4466079a85c971d0085671931aab396546ab668e6507792fd1bc5fa801d8febbd5cc90f3043cc88f3d27ea75bcde56f361fb26f5d27bebae875cc18f35a3c87e93f47af4c7a870dd875db60e10ebb6115cbefbd0875a8c78cbade6f33faef43cb719796a39132753a) s11B s11tp s11l5 (by decide +kernel)
def s11d6b3 : List (List Nat) := stockBlock words 8 15 0x160432040c00051409040005020106
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11l6b3 : LevelN true s11T 6 s11d6b3 :=
  stepNew (decCodes p0 8 62 1 0x75d367ff5a0197530d5184c8c7aca8d55f1aeb20ffea3ee7877a955aa6063d6506aa61eaa65eb739abd51c5d7acf5423954b0d64c6b1e3) s11B s11tp s11l5 (by decide +kernel)
def s11d6 := ((s11d6b0 ++ s11d6b1) ++ (s11d6b2 ++ s11d6b3))
theorem s11l6 : LevelN true s11T 6 s11d6 := (LevelN_append (LevelN_append s11l6b0 s11l6b1) (LevelN_append s11l6b2 s11l6b3))
def s11d7b0 : List (List Nat) := stockBlock words 8 99 0x40005230951160442040c00030215040003022f010604000302010e06040003230400030201070604000302012c06040003230400030201080604000201190504000302010d060400030201060604000302010b060400030201110604000302011806
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11l7b0 : LevelN true s11T 7 s11d7b0 :=
  stepNew (decCodes p0 8 772 11 0x165ea81975b536e9c761e9543b97f09523b81e3aa774bd09bd490fa155f51638a1f48ebea2072809f6d007edee4e0eb3e6ab26867d74cab3230e4ea819389c346bcf22346cb8e6063f68dfc5f11b223901939543c9c361ca361870239b6f805ee78763f6efb2fb66dda1ec1cbeea861ee117b961d8fda8d78a3478eed7ac28c3ab00d47ded6eb22ff56f727627d6a46bd48bdca0ef33c33468eed7ac18d54332355ec65f3b13f18cc6da1e530c3cb907b1960b0883f03e42a3c2c6950f634081f9a6c20f047710c88e40622be6223ce8f18884de8d1843cc648731989f28f6f21111000d28e386a10e47e6294c7e1d86e3070251e27cb8c30df2febf21fd7d7420ee7f1dd043b83f61c7db8b544fae10237cbfaf83c851878900f20c61e1fec40fb03f7796aac792a8794830f20061e508e4b8ff62207e8726eb1efa7d3dea3c376bd5207d43db1abdc48c3d90f59c61cb7b5ed7b5ec426ae43d76886c68edb5bdb6ce6e65aa25fea1ee4d0f6108e65d51c9d77907bd5591f50f73830f74032f62a1f7b0f730e5d0e5545545cab605ca88a37c9369b4da6ec5573634b987694e1a655fc60f01d3a7d33f07f1be1c683f341681e340dee33007f1a49a3e6d0f28c61e5c8d343e4427926394281078a7b00fe2f8a9af48a9c9af15309e2f00874889a914892c5b947ab9285e7cda21854d4c390f48d852981b57ac335e28f107db400fb5f9036b383ed0ea7055087204bc40206d698fda1d8043b88481511e400ce2aab8dc36d0369751e52ac530f581951848241000ab3a7aed5f17a87943c1fb70126c0738a28fa8785d64550f1a687c86ea1e1079b5a61f69f29251f5cae4d46ab4e548f2dbb489625c8a25272132af2fd3a3fcf3ccf8ff0065291e5253323d6676ed2) s11B s11tp s11l6 (by decide +kernel)
def s11d7 := s11d7b0
theorem s11l7 : LevelN true s11T 7 s11d7 := s11l7b0
def s11d8b0 : List (List Nat) := stockBlock words 8 6 0x40003020105
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11l8b0 : LevelN true s11T 8 s11d8b0 :=
  stepNew (decCodes p0 1 37 1 0xdb91386d5ed6d79ec36898003dce0ed545a68b9a5b4be652669a63da228ac499d4e) s11B s11tp s11l7 (by decide +kernel)
def s11d8 := s11d8b0
theorem s11l8 : LevelN true s11T 8 s11d8 := s11l8b0
theorem s11L : LowN true s11R s11T 9 :=
  lowSearch s11B s11l8 (by decide +kernel)
def s12T : Nat := 6142932985684437504
def s12R : List Nat := [0,1,2,3,4,5]
def s12E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,11,15),(3,1,9),(4,6,22),(5,8,40)]
theorem s12B : baseOK s12T s12R s12E = true := by decide +kernel
def s12Z : List SliceD := [(11068046444225730969,9,[5,2,4,0,3],false)]
set_option maxHeartbeats 0 in
theorem s12Zok : ∀ s ∈ s12Z, SliceProp true s12R s12T s := by
  intro s h; simp only [s12Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact packedSlice (n := 32) (words := 0x201244305340e31e74f35f722832c63873c2eb3ef6fb7ff) s11B s11L (by decide +kernel)
def s12C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
theorem s12Cok : ∀ c ∈ s12C.map (mkCut true s12Z), CutP true s12R s12T c := cutsGood s12Zok (by decide +kernel)
theorem s12L : LowN true s12R s12T 9 :=
  lowCut (k := 8) (z := 12297829382473034410) (rest := [14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320]) s12B rfl (by decide +kernel)
    (s12Cok (mkCut true s12Z (s12C.getD 0 (0,[]))) (List.mem_map_of_mem (by decide +kernel)))
    (by decide +kernel)
def raw : Nat := 6142932985684437504
def wit : Circuit := ⟨[⟨.or,[5,0]⟩,⟨.and,[5,0]⟩,⟨.and,[4,2]⟩,⟨.and,[2,1]⟩,⟨.not,[9]⟩,⟨.and,[6,10]⟩,⟨.or,[3,9]⟩,⟨.not,[7]⟩,⟨.and,[12,13]⟩,⟨.or,[8,11]⟩,⟨.and,[15,14]⟩],16⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 11 :=
  ⟨wit, legal, by decide +kernel, witOK_sound legal (by decide +kernel)⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 11 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := s12T) (V := 11) (p0 := 11) (p1 := 15) (p2 := 31) (p3 := 63)
    (by decide +kernel) (by decide +kernel) s12B s12L h hlt
end PEqualNP.Outside.V_meta_131906__k11

theorem PEqualNP.Outside.V_meta_131906__k11 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6142932985684437504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6142932985684437504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_131906__k11.upper, PEqualNP.Outside.V_meta_131906__k11.lower⟩
