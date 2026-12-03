import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_132886__k12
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
  [[17361641481138401520,18446462603027742720,18374966859414961920,14757395258967641292,12297829382473034410,723401728380766730,57421771435671756,18422818335611355050,18085043209519168250,18229723555195321596,18432388630850633676,9838263505978427528,2459565876494606882,4919131752989213764,17294086455919964160,18062524867779689130],
   [18216212550151634124,264913582878960,280375465148160,3472328296227680304,17365019232399323388,18377781652132396810,47851476196393130,17216961135462248174,17940362863843014904,18413248040372076424,1083695196212432650,6124988953138320640,12297641735351828480,14757170082422194176,67555025218437360,868082074056920076],
   [1080880403494997760,3684563667122271010,12316969972951591662,14902075604643794638,18229710309516177648,18422817605466914560,18442521884633399280,70932776479359228,778571665642490574,2459715994191571626,4919281870686178508,9857404096456984780,9982943851654580874,12153149036796881064,12297917687000660730,14738254668489084040],
   [14757451334060670924,17307597460963651632,17654379923751630080,3674993371882992384,5787213827046133840,18062249259728240640,18215934597048041472,18384537154654240546,70369817935872250,768438411859724970,922126094231669964,1084258154755919628,3617008641903833650,3688504376926679856,6144129543616877892,11574427654092267680],
   [11719107999768421026,12259548201515919906,13455272147882261178,14178673876263027908,14699973487531969536,14719114078010526788,14973571339666640844,15982393049595305420,17339123139398922400,17506321826814554866,17651002172490708212,17941488780929988860,18206079296368868520,18394107449893519172,18413810998915563402,273744035641592],
   [280959580700552,66992066674950382,71776119077928960,1012762419733073422,1085086035472220160,2497847057451721386,3038287259199220266,3617229403222899450,3689330050029789730,4957412933946328268,5497853135693827148,6076574518398440532,6144317044709195724,6148895926524396612,8102099357864587376,8574984534393648896],
   [9838300889373780616,9838334149600528584,9847833801217706154,10127624197330734220,11577242446809702570,12144141700101089416,12249977906276641280,12252792698994076170,12288259087233755784,12297922840961417130,12320347724212513530,12321473641299487486,12587190073825341102,12658122850304700330,12731870419501494448,13310591802206107832],
   [13522827173100698538,13889313184910721216,13892690936171643084,14450019894223751304,14468034567615334600,14703351238792891404,14757448241684217084,14766965554206919918,14770906264011328764,14974134298210127822,15914838024376868060,15924971278159633664,15963252459116748168,16493559407081481444,16927600444109941482,17072280789786094828],
   [17159539364026576418,17197820544983690922,17207390840222969548,17351508227355635916,17364456273855836410,17577817561837401072,17709549861013353924,17908837185407744136,18017488184300730890,18028747355170470450,18070969245931993800,18085032171453214960,18158790778715962368,18378344610675883788,18432387754677305088,18446650250148948650],
   [18446687779573189836]]
def h0 : List (List Nat) := []
def h1 : List (List Nat) := [[0,1,2]]
def h2 : List (List Nat) := [[25,19,17,49,0,1,46,4,3,2,12,6,15,20,38,40],[5,10,27,18,39,42,61,44,41,29,47,13,16,28,14,48],[26,50,11,60,58,65,57,8,52,30,54,68,63,7,45,70],[35,22,43,66,32,9,21,55,71,80,98,23,79,74,78,72],[75,77,51,59,73,84,85,93,33,36,64,76,81,82,83,86],[87,89,91,92,94,97,99,101,102,103,109,119,120,122,147,163],[172,31,34,62,88,90,95,100,107,108,110,111,112,114,116,117],[118,124,126,128,134,135,136,137,138,141,142,143,157,158,161,165],[171,173,174,24,69,96,105,106,115,123,125,127,130,139,140,144],[145,146,148,149,151,153,154,156,159,160,162,164,166,167,169,170],[37,56,104,113,121,129,131,132,133,150,152,155,168,186,187,202],[203,216,217,218,229,233,244,247,252,256,53,67,175,176,177,178],[179,180,181,182,183,184,185,188,189,190,191,192,193,194,195,196],[197,198,199,200,201,204,205,206,207,208,209,210,211,212,213,214],[215,219,220,221,222,223,224,225,226,227,228,230,231,232,234,235],[236,237,238,239,240,241,242,243,245,246,248,249,250,251,253,254],[255]]
def p0 : HintCode := (.fork (.fork (.fork (.fork (.fork (.leaf 17) (.fork (.leaf 41) (.fork (.fork (.fork (.fork (.leaf 113) (.leaf 114)) (.fork (.leaf 116) (.leaf 118))) (.leaf 24)) (.leaf 43)))) (.fork (.fork (.fork (.fork (.leaf 37) (.leaf 45)) (.fork (.leaf 68) (.leaf 70))) (.fork (.fork (.leaf 72) (.fork (.fork (.leaf 119) (.leaf 120)) (.leaf 81))) (.fork (.leaf 47) (.leaf 56)))) (.leaf 4))) (.fork (.leaf 0) (.fork (.fork (.fork (.leaf 28) (.leaf 15)) (.leaf 29)) (.leaf 22)))) (.fork (.leaf 27) (.fork (.fork (.fork (.fork (.leaf 16) (.fork (.leaf 32) (.fork (.leaf 57) (.fork (.leaf 35) (.leaf 38))))) (.leaf 12)) (.fork (.fork (.leaf 30) (.fork (.fork (.fork (.leaf 78) (.leaf 83)) (.fork (.leaf 84) (.leaf 85))) (.fork (.fork (.leaf 88) (.leaf 89)) (.fork (.leaf 91) (.leaf 93))))) (.fork (.fork (.fork (.fork (.leaf 94) (.leaf 96)) (.fork (.leaf 99) (.leaf 101))) (.fork (.fork (.leaf 103) (.leaf 104)) (.fork (.leaf 105) (.leaf 111)))) (.leaf 18)))) (.fork (.fork (.fork (.leaf 46) (.fork (.fork (.fork (.leaf 121) (.leaf 122)) (.fork (.leaf 124) (.leaf 149))) (.leaf 9))) (.leaf 20)) (.leaf 6))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 31) (.fork (.leaf 59) (.leaf 54))) (.leaf 42)) (.leaf 5)) (.fork (.fork (.leaf 7) (.fork (.fork (.fork (.fork (.leaf 165) (.leaf 174)) (.leaf 34)) (.leaf 50)) (.fork (.leaf 60) (.leaf 10)))) (.leaf 14))) (.fork (.fork (.leaf 3) (.fork (.fork (.fork (.leaf 13) (.leaf 52)) (.fork (.leaf 62) (.leaf 65))) (.fork (.leaf 63) (.fork (.fork (.fork (.leaf 75) (.leaf 86)) (.fork (.leaf 87) (.leaf 95))) (.fork (.leaf 73) (.leaf 82)))))) (.fork (.fork (.leaf 51) (.leaf 40)) (.leaf 2)))) (.fork (.leaf 1) (.fork (.fork (.leaf 21) (.fork (.fork (.fork (.fork (.leaf 100) (.fork (.leaf 74) (.leaf 77))) (.leaf 49)) (.leaf 44)) (.leaf 48))) (.fork (.leaf 19) (.fork (.leaf 8) (.fork (.fork (.fork (.leaf 11) (.leaf 23)) (.fork (.fork (.leaf 79) (.leaf 25)) (.leaf 67))) (.fork (.fork (.fork (.leaf 76) (.leaf 80)) (.fork (.fork (.leaf 33) (.leaf 36)) (.fork (.leaf 53) (.leaf 61)))) (.fork (.fork (.fork (.leaf 64) (.leaf 90)) (.fork (.leaf 92) (.leaf 97))) (.fork (.fork (.leaf 102) (.leaf 109)) (.fork (.leaf 110) (.leaf 112))))))))))))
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
def s0d2b0 : List (List Nat) := stockBlock words 8 3 0x30402
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0l2b0 : LevelN true s0T 2 s0d2b0 :=
  stepNew (decHints h0 0 []) s0B s0tp (LevelN_nil true s0T 1) (by decide +kernel)
def s0d2 := s0d2b0
theorem s0l2 : LevelN true s0T 2 s0d2 := s0l2b0
theorem s0L : LowN true s0R s0T 3 :=
  lowSearch s0B s0l2 (by decide +kernel)
def s1T : Nat := 3327647950551526958
def s1R : List Nat := [0,1,2]
def s1E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s1B : baseOK s1T s1R s1E = true := by decide +kernel
def s1Z : List SliceD := [(165,3,[1,0],false)]
set_option maxHeartbeats 0 in
theorem s1Zok : ∀ s ∈ s1Z, SliceProp true s1R s1T s := by
  intro s h; simp only [s1Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact packedSlice (n := 4) (words := 0x1c5080) s0B s0L (by decide +kernel)
def s1C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
theorem s1Cok : ∀ c ∈ s1C.map (mkCut true s1Z), CutP true s1R s1T c := cutsGood s1Zok (by decide +kernel)
theorem s1L : LowN true s1R s1T 3 :=
  lowCut (k := 2) (z := 12297829382473034410) (rest := [14757395258967641292,17361641481138401520]) s1B rfl (by decide +kernel)
    (s1Cok (mkCut true s1Z (s1C.getD 0 (0,[]))) (List.mem_map_of_mem (by decide +kernel)))
    (by decide +kernel)
def s2T : Nat := 1880844493789993498
def s2R : List Nat := [0,1,2]
def s2E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s2B : baseOK s2T s2R s2E = true := by decide +kernel
def s2Z : List SliceD := [(51,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem s2Zok : ∀ s ∈ s2Z, SliceProp true s2R s2T s := by
  intro s h; simp only [s2Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact packedSlice (n := 4) (words := 0x144040) s0B s0L (by decide +kernel)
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
def s3d3b0 : List (List Nat) := stockBlock words 8 30 0x170304040003040b04000304340400030413040003041f040003040504
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3l3b0 : LevelN true s3T 3 s3d3b0 :=
  stepNew (decHints h1 6 [4641]) s3B s3tp (LevelN_nil true s3T 2) (by decide +kernel)
def s3d3 := s3d3b0
theorem s3l3 : LevelN true s3T 3 s3d3 := s3l3b0
def s3d4b0 : List (List Nat) := stockBlock words 8 4 0x30403
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3l4b0 : LevelN true s3T 4 s3d4b0 :=
  stepNew (decHints h2 12 [0x5b7990b85544cc2d]) s3B s3tp s3l3 (by decide +kernel)
def s3d4 := s3d4b0
theorem s3l4 : LevelN true s3T 4 s3d4 := s3l4b0
theorem s3L : LowN true s3R s3T 5 :=
  lowSearch s3B s3l4 (by decide +kernel)
def s4T : Nat := 277538561939080154
def s4R : List Nat := [0,1,2,3]
def s4E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem s4B : baseOK s4T s4R s4E = true := by decide +kernel
def s4Z : List SliceD := [(21845,4,[2,1,3],false),(4369,3,[2,3],false),(2313,3,[0,3],false),(2720,3,[1,2],false),(255,4,[0,1,2],true),(42405,5,[1,0,3],false),(51,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem s4Zok : ∀ s ∈ s4Z, SliceProp true s4R s4T s := by
  intro s h; simp only [s4Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact packedSlice (n := 8) (words := 0x38a308182100) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x308100) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x2c80c0) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x2c91c5) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x187105083001) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x3cd2881c5080) s3B s3L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x144040) s0B s0L (by decide +kernel)
def s4C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
theorem s4Cok : ∀ c ∈ s4C.map (mkCut true s4Z), CutP true s4R s4T c := cutsGood s4Zok (by decide +kernel)
def s4t : Tabs := (s4C.map (mkCut true s4Z),[],[[]],[1,3,4,6,7,8,9],[0,2,5,10,11,12,13,14,15])
theorem s4tp : TabsP true s4R s4T s4t := mkTabsP s4Cok (by decide +kernel)
def s4d3b0 : List (List Nat) := stockBlock words 8 10 0x7370021040200211a04
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l3b0 : LevelN true s4T 3 s4d3b0 :=
  stepNew (decHints h2 1 [5]) s4B s4tp (LevelN_nil true s4T 2) (by decide +kernel)
def s4d3 := s4d3b0
theorem s4l3 : LevelN true s4T 3 s4d3 := s4l3b0
def s4d4b0 : List (List Nat) := stockBlock words 8 37 0x702004803050200043d040702001302000421040702000314020003041a05020003043805
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l4b0 : LevelN true s4T 4 s4d4b0 :=
  stepNew (decHints h2 21 [0xc0b0b580e582d884,0x80b0b552d80e0bc]) s4B s4tp s4l3 (by decide +kernel)
def s4d4 := s4d4b0
theorem s4l4 : LevelN true s4T 4 s4d4 := s4l4b0
def s4d5b0 : List (List Nat) := stockBlock words 8 36 0x7020003042641070232020932020800030405020003041305020003041e050200031604
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l5b0 : LevelN true s4T 5 s4d5b0 :=
  stepNew (decHints h2 106 [0x45b5b41e75e577e4,0x7990e0b0e792e0b5,0x50e0b70e5945b5b4,0x2e50e0b0e590e0b5,0x5e582d875e5480e9,0x88484be0b0e92e0b,0x885b6b84e51e71e4,0x85e0b0e85b7744cc,0xb7cbe0b590e71e8a,0xe4ad880c1e0]) s4B s4tp s4l4 (by decide +kernel)
def s4d5 := s4d5b0
theorem s4l5 : LevelN true s4T 5 s4d5 := s4l5b0
def s4d6b0 : List (List Nat) := stockBlock words 8 5 0x200030404
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4l6b0 : LevelN true s4T 6 s4d6b0 :=
  stepNew (decHints h2 22 [0x2d43ca45b56b1e54,0xcc0c1e0b5ad57c57,11]) s4B s4tp s4l5 (by decide +kernel)
def s4d6 := s4d6b0
theorem s4l6 : LevelN true s4T 6 s4d6 := s4l6b0
theorem s4L : LowN true s4R s4T 7 :=
  lowSearch s4B s4l6 (by decide +kernel)
def s5T : Nat := 276975603395593176
def s5R : List Nat := [0,1,2,3]
def s5E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s5B : baseOK s5T s5R s5E = true := by decide +kernel
def s5Z : List SliceD := [(21845,4,[2,1,3],false),(43690,4,[1,2,3],false),(13107,4,[2,0,3],false),(2570,3,[1,3],false),(60,3,[0,1],false),(4369,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem s5Zok : ∀ s ∈ s5Z, SliceProp true s5R s5T s := by
  intro s h; simp only [s5Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact packedSlice (n := 8) (words := 0x38a308182100) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x3cd2c91c50c1) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x4500424d20c) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x2c90c1) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x1440c2) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x308100) s0B s0L (by decide +kernel)
def s5C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,1,2)]),(3,[]),(4,[]),(2,[(2,1,2)]),(5,[])]
theorem s5Cok : ∀ c ∈ s5C.map (mkCut true s5Z), CutP true s5R s5T c := cutsGood s5Zok (by decide +kernel)
def s5t : Tabs := (s5C.map (mkCut true s5Z),[],[[]],[3,4,6,7,8,9],[0,1,2,5,10,11,12,13,14,15])
theorem s5tp : TabsP true s5R s5T s5t := mkTabsP s5Cok (by decide +kernel)
def s5d4b0 : List (List Nat) := stockBlock words 8 34 0xa070200030502850023020046030405020003043d05020003043b05260200031605
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5l4b0 : LevelN true s5T 4 s5d4b0 :=
  stepNew (decHints h2 0 []) s5B s5tp (LevelN_nil true s5T 3) (by decide +kernel)
def s5d4 := s5d4b0
theorem s5l4 : LevelN true s5T 4 s5d4 := s5l4b0
def s5d5b0 : List (List Nat) := stockBlock words 8 33 0x70200030426410a02320209000304050200030433050200030420050200031604
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5l5b0 : LevelN true s5T 5 s5d5b0 :=
  stepNew (decHints h2 99 [0x80e0b5b85b7859e4,0x6b0b4470e50e782d,0xe574880e73e870b7,0xe0b877c80b70e0b0,0xb2e70e89e0b1e71,0x72e0ba3e70b0b778,0xd80b0bcc82e71e0b,0xe8ad0b70b871e82,0x6e83e579a93e80e7,68]) s5B s5tp s5l4 (by decide +kernel)
def s5d5 := s5d5b0
theorem s5l5 : LevelN true s5T 5 s5d5 := s5l5b0
def s5d6b0 : List (List Nat) := stockBlock words 8 5 0x200030404
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5l6b0 : LevelN true s5T 6 s5d6b0 :=
  stepNew (decHints h2 26 [0x52d40c5454545454,0x8ad0b7c0b80b6b0b,52362]) s5B s5tp s5l5 (by decide +kernel)
def s5d6 := s5d6b0
theorem s5l6 : LevelN true s5T 6 s5d6 := s5l6b0
theorem s5L : LowN true s5R s5T 7 :=
  lowSearch s5B s5l6 (by decide +kernel)
def s6T : Nat := 273034893591184330
def s6R : List Nat := [0,1,2,3]
def s6E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem s6B : baseOK s6T s6R s6E = true := by decide +kernel
def s6Z : List SliceD := [(21845,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s6Zok : ∀ s ∈ s6Z, SliceProp true s6R s6T s := by
  intro s h; simp only [s6Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact packedSlice (n := 8) (words := 0x38c288184080) s3B s3L (by decide +kernel)
def s6C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
theorem s6Cok : ∀ c ∈ s6C.map (mkCut true s6Z), CutP true s6R s6T c := cutsGood s6Zok (by decide +kernel)
theorem s6L : LowN true s6R s6T 6 :=
  lowCut (k := 5) (z := 12297829382473034410) (rest := [14757395258967641292,17361641481138401520,18374966859414961920]) s6B rfl (by decide +kernel)
    (s6Cok (mkCut true s6Z (s6C.getD 0 (0,[]))) (List.mem_map_of_mem (by decide +kernel)))
    (by decide +kernel)
def s7T : Nat := 202102117111825102
def s7R : List Nat := [0,1,2,3]
def s7E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s7B : baseOK s7T s7R s7E = true := by decide +kernel
def s7Z : List SliceD := [(43605,4,[1,2,0],false)]
set_option maxHeartbeats 0 in
theorem s7Zok : ∀ s ∈ s7Z, SliceProp true s7R s7T s := by
  intro s h; simp only [s7Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact packedSlice (n := 8) (words := 0x3cd2c9184080) s2B s2L (by decide +kernel)
def s7C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
theorem s7Cok : ∀ c ∈ s7C.map (mkCut true s7Z), CutP true s7R s7T c := cutsGood s7Zok (by decide +kernel)
theorem s7L : LowN true s7R s7T 4 :=
  lowCut (k := 3) (z := 12297829382473034410) (rest := [14757395258967641292,17361641481138401520,18374966859414961920]) s7B rfl (by decide +kernel)
    (s7Cok (mkCut true s7Z (s7C.getD 0 (0,[]))) (List.mem_map_of_mem (by decide +kernel)))
    (by decide +kernel)
def s8T : Nat := 170576438676554334
def s8R : List Nat := [0,1,2,3]
def s8E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s8B : baseOK s8T s8R s8E = true := by decide +kernel
def s8Z : List SliceD := [(13107,4,[0,3,2],false),(3855,3,[0,1,3],false),(255,4,[0,1,2],true)]
set_option maxHeartbeats 0 in
theorem s8Zok : ∀ s ∈ s8Z, SliceProp true s8R s8T s := by
  intro s h; simp only [s8Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact packedSlice (n := 8) (words := 0x34c144248040) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x2ca2480c2040) s1B s1L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0xc20401c6144) s2B s2L (by decide +kernel)
def s8C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(1,1,2)])]
theorem s8Cok : ∀ c ∈ s8C.map (mkCut true s8Z), CutP true s8R s8T c := cutsGood s8Zok (by decide +kernel)
def s8t : Tabs := (s8C.map (mkCut true s8Z),[],[[]],[1,2,3,4,6,9],[0,7,8,10,11,12,13])
theorem s8tp : TabsP true s8R s8T s8t := mkTabsP s8Cok (by decide +kernel)
def s8d3b0 : List (List Nat) := stockBlock words 8 10 0x2090405040900042704
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8l3b0 : LevelN true s8T 3 s8d3b0 :=
  stepNew (decHints h2 0 []) s8B s8tp (LevelN_nil true s8T 2) (by decide +kernel)
def s8d3 := s8d3b0
theorem s8l3 : LevelN true s8T 3 s8d3 := s8l3b0
def s8d4b0 : List (List Nat) := stockBlock words 8 16 0x2090013020800030405020003040505
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8l4b0 : LevelN true s8T 4 s8d4b0 :=
  stepNew (decHints h2 8 [7758931146075]) s8B s8tp s8l3 (by decide +kernel)
def s8d4 := s8d4b0
theorem s8l4 : LevelN true s8T 4 s8d4 := s8l4b0
def s8d5b0 : List (List Nat) := stockBlock words 8 5 0x200030404
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8l5b0 : LevelN true s8T 5 s8d5b0 :=
  stepNew (decHints h2 15 [0x40b441e9575b51e4,125262]) s8B s8tp s8l4 (by decide +kernel)
def s8d5 := s8d5b0
theorem s8l5 : LevelN true s8T 5 s8d5 := s8l5b0
theorem s8L : LowN true s8R s8T 6 :=
  lowSearch s8B s8l5 (by decide +kernel)
def s9T : Nat := 166072770328658510
def s9R : List Nat := [0,1,2,3]
def s9E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s9B : baseOK s9T s9R s9E = true := by decide +kernel
def s9Z : List SliceD := [(4080,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s9Zok : ∀ s ∈ s9Z, SliceProp true s9R s9T s := by
  intro s h; simp only [s9Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact packedSlice (n := 8) (words := 0x28b209187105) s3B s3L (by decide +kernel)
def s9C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
theorem s9Cok : ∀ c ∈ s9C.map (mkCut true s9Z), CutP true s9R s9T c := cutsGood s9Zok (by decide +kernel)
theorem s9L : LowN true s9R s9T 5 :=
  lowCut (k := 4) (z := 12297829382473034410) (rest := [14757395258967641292,17361641481138401520,18374966859414961920]) s9B rfl (by decide +kernel)
    (s9Cok (mkCut true s9Z (s9C.getD 0 (0,[]))) (List.mem_map_of_mem (by decide +kernel)))
    (by decide +kernel)
def s10T : Nat := 164094199154014926
def s10R : List Nat := [0,1,2,3,4]
def s10E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10),(4,3,19)]
theorem s10B : baseOK s10T s10R s10E = true := by decide +kernel
def s10Z : List SliceD := [(1717986918,6,[4,0,2,3],true),(1515870810,6,[1,3,0,4],true),(1010580540,6,[3,0,1,4],false),(1437226410,6,[2,1,0,4],false),(869020620,6,[0,2,1,4],true),(3435934515,7,[2,0,3,1],false),(2863289685,7,[3,1,2,0],false),(2779096485,5,[0,3,4,1],false),(287445282,4,[2,4,0],false),(12779715,4,[0,4,1],true),(26214,5,[0,2,3],true),(570429696,3,[2,0],false),(3233820720,4,[3,0,1],false),(267386880,5,[0,1,2],false),(1431655765,4,[2,3,4,1],false),(3284336640,4,[0,3,1],false),(572657937,4,[2,3,0],false),(12779520,3,[0,1],false),(983055,4,[0,4,1],true),(1077940240,3,[3,1],false),(168102405,4,[1,4,0],true),(606348324,4,[0,4,3],false),(168099840,3,[1,0],false),(2223277188,3,[3,0,4],false),(2283964450,3,[2,1,4],false),(202116108,3,[3,0,4],false),(168468640,4,[1,3,2],true),(11141290,3,[2,1,4],false),(21845,3,[1,3,2],true),(13421568,4,[0,2,3],true),(13107,3,[0,2,3],true),(252641280,4,[0,3,1],false),(5140,3,[1,3],true),(983040,3,[0,1],false),(252702960,7,[0,3,1,2],true),(21930,4,[2,1,0],true),(16776960,7,[1,2,0,3],true),(3425946675,5,[2,1,0,4],false),(4386,3,[2,0],true)]
set_option maxHeartbeats 0 in
theorem s10Zok : ∀ s ∈ s10Z, SliceProp true s10R s10T s := by
  intro s h; simp only [s10Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact packedSlice (n := 16) (words := 0x48244158654568a64978e74d) s6B s6L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x24b04330e10665b45371e516) s8B s8L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x55d51c4db49a14d10c0cb08a) s8B s8L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x69e61c4d745528e20c0c7045) s8B s8L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x18708330d20959749371d619) s8B s8L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x6df69e4d749624d20c045004) s5B s5L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x5df55d4db45918e10c08a008) s5B s5L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x5507581403485d27da1c23ca) s9B s9L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x61c20c455045) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x187597001411) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x34e24a146042) s3B s3L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x759308) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x7d7796345304) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x69b619597515) s3B s3L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x51071810030859279a18238a) s7B s7L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x7de5d6658450) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x420c45565d) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x5d6450) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x83493001411) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x796304) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x24b65b002412) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x69d28d495085) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x6d9490) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x5df49a1cf08a) s1B s1L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x6df4552cf045) s1B s1L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x4db49a0cb08a) s1B s1L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x3cd1c56d94d1) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x4d74550c7045) s1B s1L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x30e10620a002) s1B s1L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x3ce2ca5d64d2) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x30d209105001) s1B s1L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0x6da4d2658450) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x30a102) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x4d2450) s0B s0L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x38f18730d10569b493619411) s4B s4L (by decide +kernel)
  · exact packedSlice (n := 8) (words := 0xc704528e20c) s2B s2L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x34f24b30e20a557453516412) s4B s4L (by decide +kernel)
  · exact packedSlice (n := 16) (words := 0x69e4146df45528e0042cf045) s9B s9L (by decide +kernel)
  · exact packedSlice (n := 4) (words := 0x308141) s0B s0L (by decide +kernel)
def s10C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(4,[(2,0,2)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(7,[]),(2,[(3,1,2)]),(8,[]),(9,[]),(10,[(2,0,2)]),(11,[]),(10,[(1,0,2)]),(10,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(14,[(2,0,2)]),(18,[]),(10,[(1,0,1)]),(19,[]),(10,[(2,0,1)]),(20,[]),(21,[]),(1,[(0,0,2),(1,1,4)]),(22,[]),(0,[(0,1,2)]),(23,[]),(3,[(3,1,2)]),(0,[(3,1,3)]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(2,[(3,0,2)]),(30,[]),(3,[(3,0,2)]),(31,[]),(32,[]),(6,[(1,2,3)]),(33,[]),(34,[(1,2,3)]),(1,[(1,0,2)]),(34,[]),(34,[(2,0,3),(1,2,4)]),(13,[(2,0,2)]),(6,[(3,2,3)]),(34,[(2,0,3),(2,2,4)]),(34,[(2,0,3)]),(35,[]),(35,[(3,1,2)]),(36,[(1,2,3)]),(37,[]),(38,[]),(36,[]),(4,[(1,0,2)]),(5,[(1,2,3)]),(5,[(3,2,3)]),(36,[(2,0,3),(1,2,4)]),(13,[(0,1,2)]),(36,[(2,0,3),(2,2,4)]),(36,[(2,0,3)])]
theorem s10Cok : ∀ c ∈ s10C.map (mkCut true s10Z), CutP true s10R s10T c := cutsGood s10Zok (by decide +kernel)
def s10t : Tabs := (s10C.map (mkCut true s10Z),[],[[]],[1,2,3,6,7,9,11,12,13,14,15,17,18,22,25],[0,4,5,8,10,16,19,20,21,23,24,26,27,28,29,30])
theorem s10tp : TabsP true s10R s10T s10t := mkTabsP s10Cok (by decide +kernel)
def s10d3b0 : List (List Nat) := stockBlock words 8 5 0x10e0b2804
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l3b0 : LevelN true s10T 3 s10d3b0 :=
  stepNew (decHints h2 1 [1839]) s10B s10tp (LevelN_nil true s10T 2) (by decide +kernel)
def s10d3 := s10d3b0
theorem s10l3 : LevelN true s10T 3 s10d3 := s10l3b0
def s10d4b0 : List (List Nat) := stockBlock words 8 50 0x10a0709080502090f3514250f3500030502241036140710360014014c0e030405010e0304140102000b2805010e0b050605
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l4b0 : LevelN true s10T 4 s10d4b0 :=
  stepNew (decHints h2 4 [59556442077]) s10B s10tp s10l3 (by decide +kernel)
def s10d4 := s10d4b0
theorem s10l4 : LevelN true s10T 4 s10d4 := s10l4b0
def s10d5b0 : List (List Nat) := stockBlock words 8 177 0x1020e030b15010200033e15010200032a15011542010242013200030d05060100036b04270601000322041e06010224230102090824010218230102091424010218330102490024010083030415010200042d15010200044015010208002401000e040b15010200043c150102000429150102143301020033010231040c15010e0304240102000b0506061900030450050200030429150100040c061206021803044f05020003042a150102030d051106
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l5b0 : LevelN true s10T 5 s10d5b0 :=
  stepNew (decHints h2 66 [0xf84f20ebdfb66f2c,0x9c1c00f00fbdbd84,0x1b1b1e9d20e9d94f,0x8b94fdd90fdd40f,0x91c0c1b00add56f,0xf1c1b0c3c1ecb0,0x1b0c3ca0e30aec0e,0x72f01b66f2d2e31c,221]) s10B s10tp s10l4 (by decide +kernel)
def s10d5b1 : List (List Nat) := stockBlock words 8 196 0x1020e03042d0601021000046506014e00032c0501024b042b05010200032e610601020030046006010a0208001501020f00031501021000040b0601020003045c06010a00040b1b0601020800032a06010200032c0d0601020003045706010208030b15010208030d1306010a0200042906010200042b15010a00041b0c0601027903041a060102230304200601020003042806010a073301253201193201071533011942014d02000315010200032f15010200034515010288030415010a02000b0506
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l5b1 : LevelN true s10T 5 s10d5b1 :=
  stepNew (decHints h2 89 [0xdbdb0082c07b2b00,0xceb7b7beb2b2b62f,0xb7beb2b2b5c2b9d2,0x40f2e32b0a32c2c7,0xeeb7c5a7cc3390f,0xeb00c1d0e0c5dec5,0x6b0bb00c0eb06b0,0xe3cb1b1e0a0e0eb,0xc3db07b7b3e02b,438507]) s10B s10tp s10l4 (by decide +kernel)
def s10d5b2 : List (List Nat) := stockBlock words 8 158 0x1020f00037306010209032e05010a022414010a02090815010a021814010a0709240107102302103623010a0218001501070030140102090f2401024b23014e320107103301024c3301028a33010289330102873301028600240107090e2401021433011500172401020080240102007d240102007c2401154201320023031501000e032f15010200036f150102143301023103220406010a0200042d06
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l5b2 : LevelN true s10T 5 s10d5b2 :=
  stepNew (decHints h2 108 [0x1efb7c7c40ea5d3c,0x72f5d5da20f5d5d4,0x29ec7c124456f16b,0xb3e3bbbb12920f81,0x66b6b0e8b1e01e1,0xe80f3380fbbbb1e,0x8dab2e301f350f3c,0xb4b350fbbbb4b2e0,0xf3c0ca80f4b10f4,0xf10f00f3ca00f0,0x33ca1c3b3c0ca00f,0xeec0e00e6fb6b6b,962667]) s10B s10tp s10l4 (by decide +kernel)
def s10d5b3 : List (List Nat) := stockBlock words 8 39 0x107020908150102090f14010a07330125320119320119020824020f3500030501020800032f06
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l5b3 : LevelN true s10T 5 s10d5b3 :=
  stepNew (decHints h2 43 [0xf119b1e630f62f7c,0x5c2bebebec5c4b60,0xc2bebebfb9d5c62f,0xe9d62f10f4b5c9d5,0xeec0630f6b6b000,264159503]) s10B s10tp s10l4 (by decide +kernel)
def s10d5 := ((s10d5b0 ++ s10d5b1) ++ (s10d5b2 ++ s10d5b3))
theorem s10l5 : LevelN true s10T 5 s10d5 := (LevelN_append (LevelN_append s10l5b0 s10l5b1) (LevelN_append s10l5b2 s10l5b3))
def s10d6b0 : List (List Nat) := stockBlock words 8 183 0x1020003045106010209002401021433010242010209430102084301021400340102313301000e330102001703250102001d240102000322041601020003044116010200040b150102003301020003040c16010200041f1501020003040516010003041e06060102080003150102000304150102000305160601070003240200031d0415020003041c1501020003040c160100030406120601020903240200031d0415020003041c1501020003040d1601020304051106
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l6b0 : LevelN true s10T 6 s10d6b0 :=
  stepNew (decCodes p0 8 624 8 0x3df6dbef4626dfdea39d0bf038a55e222121201c413345a885116b2dd6bd7481c47ad8c800320765a8b1deb4ac3871ce0035169ad8d6251aaae9242403f2511f5ecf0691ef630d419dae3deec63d3523cd6daf10b171b6195ab67755d6590a502ae406790323d119f592163921d906d49ad40e1dbeed5353a6a9acbb58846b919081e40bb72321adb6cfe2ed9d513c89fe2e1fadb249208508cdc84848f76ec0cd8d8decab76ec0d237e0f3e249ce7eb9ca0244244a763e376fafa5ec08ec7b0013a97ebaf6ede27d8365ffdbebd8303cf6ede367b76f76f0ff5edb7b764a21d6eddb3b3b512b0b873bb5b64470e4bb76f673e888835bb2ce33936a7f2fd0223b2b9a0b4d9714e9a683b4050500d7bc91ce2c1bffc0cfe8614b894b8c1880a452c2301c41a7befbe3129ce5efbc4f8251e712e162cd0d05e70ad285a20cb155557836934d691c3a1691695555a41a1fe3fe7507fa8c41941a38a0a2b8378335a7177946fb833eff7e7df9c7430b4efbbdeaaaaf03cef7efb8b3b4bd547f79d4a6cafc3801e403284b2070ffd9e0ca1640b86ba590500dae457c895957bc9da2d4bcbf0e12a95b6a172f4a92e69a0ed7be5655e77f0dec79a779cf73c5ef2e0d0771847bd050777a2ef3be13a0833d4d49ea4ef579d4fec10c9ece8e8e1d1d00d0527a96783415d16da95c97420839ba10e8) s10B s10tp s10l5 (by decide +kernel)
def s10d6b1 : List (List Nat) := stockBlock words 8 175 0x1020003040d0c0701020003043b0601023201020003041a0601020903042006010200030453060102002301020003043a06010a02002401020003041f060102000314010200030439060107020003150115420151010a52010752011502430132003301020e33010200173401020023032501020003430416010200031c15010200030b15010200032401020003040d16010203042005060141010200030427060102000304380601070003041e06
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l6b1 : LevelN true s10T 6 s10d6b1 :=
  stepNew (decCodes p0 8 567 7 0x7d39f175c959cde3852cc8ce2c0859e31079b10cbb3e6e734c8b2b3383575c859619c1e718c83283b8f71b56592b2a91ee06a209d8fbaeb718294dbd1ce8de059759d5a16717e178076e6dc8b38bf13c03cdb6e654924a05f99e3a821db6dc8b590c192f781da192178952497f8e7f0bc74a5eeb3ab42ce6e22cb9b6de0b3a388b2e6db78aafbe828e22cbdaf5fa2da18cc66834d6849068569a1a9146090368eda2821d175dd1c39ceda607c336e1c0e7992bae981346a4c0d5c916e71a05942e59efbf34633033cd1297b8c741ef75c8b6e460db4a27bd320570dbb18b342d082880aaee82b473b64a64ae16b8738d1303e09b0be131d4ca6cf23139c9ba3a129fd0be8170f4744c0e1ad913e8684b6d482f0c8a47a05f9c8c48d46ffdc38c582e5c8057b8dcb209337a18cc634d0c0d2c50658ff962cfbe0f953c28b6316b2cad8bf6d8596ffeffcb141f02e0f833858b38dc2c58a58af542184b1668bff34c58b26d9b74f48bb7a4b641834d070d882820d14a91cf75c982450672ab38bc0b3abae40af5c0ece2fd2e0604043383f24002a6717ee463c39f2a31767cfbc041c4580e2c02d2aaa9c02d0303425c) s10B s10tp s10l5 (by decide +kernel)
def s10d6b2 : List (List Nat) := stockBlock words 8 200 0x10a0003041501020003040b1b0701020003045b060102090304340601020003045a060102000304590601020003042a060102080003150102420102094301024a000325010200036e041601020003043f0d0701020003045806010200030421060107000304330601020003043c0601020803041501020003040b1601020003040d1307010200030456060102000304550601020003042906010a020024015101075201370200340102007b03250102000344041601020003041b160102000324010200040d0c06
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l6b2 : LevelN true s10T 6 s10d6b2 :=
  stepNew (decCodes p0 8 407 5 0x34d068082cd16b99cc1f132bde4bc1010f89102a676ec7214a4defa8c50b29be834626a69b7dd23232c607e3f7bd2c60a536f06bc2f0ade2d1b7a35827d001e8bbdf9ccb9ff7b4ef5f249160f62ebb04faf83e90bf4f7a7a44e15180e1ef4f7a921d3d230605fa45f5f2497fd18fb052e3a2d07821062b1480c1085fa7a700d00bf738285e3d019b5fbd25f7c95ef258c237df789bc907e4b1846fa6f26cdc83410a31d5abe308de4af790bc33eefb836fe9673bee2d09d274ba15152941a93901c4c2dd8a413b3853ba57bd22941bdf7d041a88b29befbcf78b46de8d14df717454b1eab550fe733de92fbe4c799896eb8a6fa0f3beb9ddcececc020306ee777a913b4306fae70be92fbe4c7de89718283ed7aefb2d06111c80ecb7eb9d9d1076fd7bc8fbeb20998151de47cf7f7b6da6de0e147d) s10B s10tp s10l5 (by decide +kernel)
def s10d6b3 : List (List Nat) := stockBlock words 8 205 0x10200037415010200034315010200037215010200037015010200034215010200036d15010200036c15010200036a15010200032215010200036915010200032e0406010208000315010a020003041c0701020003046806010200030441060102000304670601020003042d06010200030440060102000304640601020003046306010200031401020003042c060102002301020003042b0601020003046206010208000315010a0200240102000e03040b07010003045f05010203045e0501020003045d0601020003043e06
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l6b3 : LevelN true s10T 6 s10d6b3 :=
  stepNew (decCodes p0 8 691 9 0x6728c8cf249160f6320fa4f28d8ee1efce455e4922c1ec14b847d4b22ec8b51110f2492836819f38076673d405bdf5685f45a46f7c5ac14b856f16a69ba7a45f49ab1f39df9a313a32e7bdca42ca0e6233e73bea3142cb8ef7052e518a57ce77c5c66294f9ef73bee2d6720e1434dff0b54047ce77c5c662957ba877de41a5a620d0f1bc68c5fd526d2fc62fcc8282d22d67bdc9ced2d28d4b8b383a91681cc2ea73dee51d48b42e649042d18301ee301ef5353b8ce6fbcbd4d49a6d5a1a33718518f6830ef7d4f79e8018303c83b3397befbe3c07de44b75c5ec63df79fce041b7c7de896eb8a6fab7dc1f1a1a0a5071efbe831e033f222cbdaf5c5f0b2c864b5a1d26baee71c67befbe200466981f785e94bdb6d35ad987e6df1e6625c60a6fa2d2abefbc1c4a539cbdaf5fa2d03c0359192a492f06bccf1d297aaf70695ee585a47b9606a11170d954eaf5cb6fba17b9606b84cbce29dc2c59efbe822d4d22e44d97bdc63a6cd96ac2c10ecad031dd85f89a83448a841006392063bb1bf0b59c951dbb3c925e6fc4d4da2ce3deec63d481c41ae06557df79b88b45efbc2ec19c2cbac02751a4e46180ecaa4a94b2c18528c19d3d23001b3dbb97c4cb6d00818000def130d4493c81b3834eb97e4adb8fe880a9877caa3378b42de0d705f55a37e17156f1685bc1ae0be93f7bf7af924bea3148a8331bec502d9046f7c1c52296667d) s10B s10tp s10l5 (by decide +kernel)
def s10d6b4 : List (List Nat) := stockBlock words 8 155 0x18c32010a02083401028b3301020f330102183301323201024a33010249330102143301028400240102482301023123010209330107000e24012602001725010200822401020081240102007f240102007e2401020047240102007a2401020046240102002324010200782401020077240102003024010200760315010a02002401020800031d16010200032f1501020003451501020003750406
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l6b4 : LevelN true s10T 6 s10d6b4 :=
  stepNew (decCodes p0 8 635 8 0x14fd9aad435ebcbef71a02d7af2e95c014a164530080f717528e75beef7cd36338cef715f283e133befa058c4b31351ee7b953882ce2d1b992410b507f479df70b7cc00260b7cc002677abfe79305c166645454b82e26987e3fc66e5da8790f19ae6790f1e73bd1cf71d2ba7f3f9930a5c7719ca31b2bce77a39c1daeb5a6f05e97b35b68c27eced4dabae4598bc575c9d9e69b19c0157162507cd7b8b4af776b36a19d7b8b4ef776b36db9b6d39ed4b7dd5b6a568b585806b4eb61912ad453890c278499b0a50c3168b4e4a8114ca0350a515151e9fa8939c95683061685c7beef3818d3527ce77d5af7bb1ed858202d03cf69fcfd224e7245aee31d9fcfc5a165ee3bce167ce77c5ae94bdc63a5e9460c4a66fe0f2301bc95685bd5aa6f265a57db66a42f1de741cbda6a8985a49ce4af790bc70e18c0399bfd7e97a5ae5afc719c648939c947e6b8c1fde4681de77849ce4fbbd4b185ef03039ec7a0f82ce0f7e0daab48f7e2dabb43ffbcef21ae1830b95c126e6a50517034cee168e7ef3bc066eff7e686ca45a1b7fbf366d221a18dcd5018ef794a9a97ab860c1c0045a03065e492ff641f73ec5d703cb5253a67c6f77dd86116ff463ec5d763b0b4a424fa0d6312a492ff1cfe078179ea1d) s10B s10tp s10l5 (by decide +kernel)
def s10d6b5 : List (List Nat) := stockBlock words 8 111 0x10702082401020f000305010200034205010200032e05010a0209240102100014010200471401020030140102242301020908240102182301021423010a0733012532011932011532018e42012542011942014d42013742018d420115023301070209340102243301021000030406
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l6b5 : LevelN true s10T 6 s10d6b5 :=
  stepNew (decCodes p0 8 614 8 0x1042a6a5094ca40a41026808148204d20d0853a28a55722b3d421c5a567989a16716ad410a6406ab52da16f36854545bd5a17dc67188d52a240ce0ea45a07303a942d190480ebc457afbfdfd748e2eb8b3660340e6254295e1d1052acf3e876ad75a16750c34080e1af5e1535a16f5685bd5a17dc6707bf6ad55a0670c0d4ea1b50d70d0282df2b2a2df30174c06f002360522033b839516f99c3365975dc05bc58acaca831fa43f1ff4547fba85292397ae4062bc4855189bc7516f98004c7cfe7e0006c0a2404c983f15b0b09fcff93399e4dc1ff05f799c5812baec8b3a0649d99b24932aaaa0c02c23a0ca41011dff28de68501e78946114846555555bec00008378b00e023a5c08b7815555b2c0c2cab4b384de2b2b7d8000106f160c81b2c022de0799b2cfff655259c17de67260575c859d001c9aebb80e48a709d5afaa4920ebbded520e8ebc4f81e63c8f0dc835516f16aa2deacd028c03a2fc5f03c55066bcef02b7f7a7001580001460cc7d1f01e678ffea51e73be313a3af77d9ca386ffc308679cef94ca7de3e4e8eb20c09bf47b107c967f63d86aa3c8f1651fb3a301b4007379741a70004c2015cb4ea14ae4072a2de8e748e5666f76ef06693df32bb966a9e6f75db933924d706d45ac7b1e16716d5da994ef3bc86bd77e4) s10B s10tp s10l5 (by decide +kernel)
def s10d6 := ((s10d6b0 ++ (s10d6b1 ++ s10d6b2)) ++ (s10d6b3 ++ (s10d6b4 ++ s10d6b5)))
theorem s10l6 : LevelN true s10T 6 s10d6 := (LevelN_append (LevelN_append s10l6b0 (LevelN_append s10l6b1 s10l6b2)) (LevelN_append s10l6b3 (LevelN_append s10l6b4 s10l6b5)))
def s10d7b0 : List (List Nat) := stockBlock words 8 194 0x90518f0142012642010a42010702330102093301020800240102000e24010200170315010200031d150102000344150102000371040601020003041c060102000304660601020003043f0601020003040b0601020003041b060102000304340601020003040d06010200030433060102000304130601020003040c06010200030454060102000304200601020003041f06010200030405060102000304520601020003041e0601020003040606010200030416060102000304120601020003041106
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l7b0 : LevelN true s10T 7 s10d7b0 :=
  stepNew (decCodes p0 9 1567 21 0x193aa4ce859df824ce999dd935c7571c2f7542033bdefb3341ef68eaef7837f5499d0b3bf0499d333a65019def2559b08bdddbe2e107bf04383de2cf83ad4b3a067c4342ce819cb0d02c6c2037fbfd5d517e249f78d55d7b36f033521509f8da07bfaecb4024afd69f92d7e257000d35748a7427e5ca794c880f44024273951011e96db148231d5d58c55555f7e2d2d3f540d562ab45a5209089141a138b71220d36c93651349a6e53080e3d032500974001e8804b2e944d26a0d292b8a0a755100441208d44326efbac6307071895952491783521a505e1cc8b18df1752b2a90480d369160fa975dbef2f5cb60bbf12b8344f08e5d4bba5129109e16c980a55cf74bad4ea5b6d86efbaa9a9c1c11657df165342032a283dc9a2c9d75dbeeca449b395125909958c854aa2b9ee972a9a9df75da590ead0c01100695953e885882b52c07ece8d1b3a8d91a6d22473a010e7f43bed0ee74467069b280d1cd05a39cf8873da1dfe8771a1cb0c36daab456f86d6c25a8de0fb5b03ea07d40a03ea26fb775b61176bd1c84de2e1413042d7a7919bf504de3f8379a6ee73a32401b019680cef997dc193aa0def047941460e08b7be11d082de49b79bc339df8329381b7a411ef8378b365a063b26fc4d6a83f130d03f66de076108e56a1452439f79229e6b203f6bdc5a478c1078255a37b9f50deead66db738c24930d440787cfe4de3abd0504d37739c5bcd1cba41db8e97dcdbe69bc69b2c0c2c5da59c16f06feaea8b7bcd1de82df820dee4406f502037920dfecdcab50f21e1b88b5ccf21e3c1c5f8681c54280e2d7407155a3157ba356db29b782b40f8701ae232a692db78f0653cb452a890195aa80cb2714aadf6000ab406f001d604520ca512cb320dfc52a733659ffec56a59c96f07d552217d7923b905f552885f5ec8e2417d4f277a8e4ef4dfb354c8ecd02059a4112882951f068f6d2c115e82d3e91a682d038ebdc5a07b8526f71681cc2ca85a858fa3cc7b696680d34916260657c207bd1741f08010831c2c161a75827501d820f861ce50ed9ffa7d104d222110e886436f27271cf7a8630bb521f6526d0b970227131937dd66b56b4cd0692e86d436da0251da9e5a3b5f24ae4069868a2d55ee0d33dc1a07319ee8d25515ba75b6a5109068f0d0bc24b2458a0b4fe46120b4f2febbdf6d8fb2db2db2caefb67fdac8f4b51482ed07c2c44a588d4176711088744321b7bfc3f07bd22d3dc76223123c56e2d6fa5a5e1be93f66a07ba16f5c1a503dd0b783c1d57bf7ddfaa4f706f25efdf77b198cfbdeefd9a8243669357fc5a86c86cd5473e0b34c44069a280d2d101a60a0343b7dd03dc9abb7df28d6c9f92d073103c58586fb8e40ca575cb36db97cfc5eefca4798eb498913c5ab54b4b96025bdcf0df75bbd520a0abfe0d1cd15dbefc12ea272575c98cc6df70c38a56e29d54701cc0cbced9fff130fffc7f017bbe670a2cc11e678a3a90f285446606562a461899a08714ecc8fdfb350b7e335e90904bde69a0def837b34ef753a8b4af7069b636816da0c1473eab34c740699e80d2dd01a5fa03438564504cd4a754a364900c706d906d7de068d6b02d82f616069a3903292ea9b2ccffb5b7575b2f1c909048e7b507e6da2dfe8ed5ea8de43fe604c3507e5c22ff8b55f27add6a8cd26b81a68b02409750f21e0102a3106a56e6ad0f21e43c7c2ff1f85fc07148e05ba804bc64243ee33921ef01c7575799f50f42b2b42cf3fbc1afa9b5097ef7ea9b40cf820ce4922cef9466a0b3be0cebd43677e0e0d338fef46b174859c757934f506ad45ed7bf041a067d506707824833b31019df7c59dfa8bc4167) s10B s10tp s10l6 (by decide +kernel)
def s10d7 := s10d7b0
theorem s10l7 : LevelN true s10T 7 s10d7 := s10l7b0
def s10d8b0 : List (List Nat) := stockBlock words 8 6 0x10200030405
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10l8b0 : LevelN true s10T 8 s10d8b0 :=
  stepNew (decCodes p0 7 40 1 0x2b22fababf57ae0e0ea3173ffbfc926b6dd7561ff360d9569fd36f59f7cb65fe6b0ea17759752ff024ff9d6568dad6) s10B s10tp s10l7 (by decide +kernel)
def s10d8 := s10d8b0
theorem s10l8 : LevelN true s10T 8 s10d8 := s10l8b0
theorem s10L : LowN true s10R s10T 9 :=
  lowSearch s10B s10l8 (by decide +kernel)
def s11T : Nat := 3617233457874140686
def s11R : List Nat := [0,1,2,3,4,5]
def s11E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,4,12),(4,4,20),(5,2,34)]
theorem s11B : baseOK s11T s11R s11E = true := by decide +kernel
def s11Z : List SliceD := [(71777214294589695,9,[1,2,4,5,0],false)]
set_option maxHeartbeats 0 in
theorem s11Zok : ∀ s ∈ s11Z, SliceProp true s11R s11T s := by
  intro s h; simp only [s11Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact packedSlice (n := 32) (words := 0x822926c32d36002106412516863967c73d77043147453557) s10B s10L (by decide +kernel)
def s11C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
theorem s11Cok : ∀ c ∈ s11C.map (mkCut true s11Z), CutP true s11R s11T c := cutsGood s11Zok (by decide +kernel)
theorem s11L : LowN true s11R s11T 10 :=
  lowCut (k := 9) (z := 12297829382473034410) (rest := [14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320]) s11B rfl (by decide +kernel)
    (s11Cok (mkCut true s11Z (s11C.getD 0 (0,[]))) (List.mem_map_of_mem (by decide +kernel)))
    (by decide +kernel)
def raw : Nat := 3617233457874140686
def wit : Circuit := ⟨[⟨.or,[5,2]⟩,⟨.and,[5,0]⟩,⟨.or,[7,4]⟩,⟨.and,[4,1]⟩,⟨.or,[8,3]⟩,⟨.not,[9]⟩,⟨.and,[11,10]⟩,⟨.not,[6]⟩,⟨.or,[12,13]⟩,⟨.or,[2,1]⟩,⟨.or,[15,0]⟩,⟨.and,[14,16]⟩],17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide +kernel, witOK_sound legal (by decide +kernel)⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := s11T) (V := 12) (p0 := 3) (p1 := 7) (p2 := 15) (p3 := 31)
    (by decide +kernel) (by decide +kernel) s11B s11L h hlt
end PEqualNP.Outside.V_meta_132886__k12

theorem PEqualNP.Outside.V_meta_132886__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3617233457874140686 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3617233457874140686 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132886__k12.upper, PEqualNP.Outside.V_meta_132886__k12.lower⟩
