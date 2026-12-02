import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130106__k13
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
def w1 : Nat := 18446462603027742720
def w2 : Nat := 12297829382473034410
def w3 : Nat := 18374966859414961920
def w4 : Nat := 14757395258967641292
def w5 : Nat := 11574427654092267680
def w6 : Nat := 5497853135693827148
def w7 : Nat := 9838263505978427528
def w8 : Nat := 280375465148160
def w9 : Nat := 17361376567555522560
def w10 : Nat := 18446742978492890880
def w11 : Nat := 17361640450346250240
def w12 : Nat := 17294086455919964160
def w13 : Nat := 4919131752989213764
def w14 : Nat := 264913582878960
def w15 : Nat := 5787213827046133840
def w16 : Nat := 13889313184910721216
def w17 : Nat := 18374686483949813760
def w18 : Nat := 71776119077928960
def w19 : Nat := 868082074056920076
def w20 : Nat := 723401728380766730
def w21 : Nat := 12297641735351828480
def w22 : Nat := 12249977906276641280
def w23 : Nat := 6872211557990727680
def w24 : Nat := 17316604797659443280
def w25 : Nat := 47851476196393130
def w26 : Nat := 67555025218437360
def w27 : Nat := 17361464872083148880
def w28 : Nat := 18446639212082995360
def w29 : Nat := 768438411859724970
def w30 : Nat := 187647121205930
def w31 : Nat := 6845575888801652480
def w32 : Nat := 67818908009165040
def w33 : Nat := 12297828652328593920
def w34 : Nat := 18401706982208700160
def w35 : Nat := 5832250510525092080
def w36 : Nat := 48038393173158570
def w37 : Nat := 17072280789786094828
def w38 : Nat := 723578337436019370
def w39 : Nat := 868294004923223244
def w40 : Nat := 5787390436101386480
def w41 : Nat := 11529495424217972480
def w42 : Nat := 11574426966897500160
def w43 : Nat := 18420003542893920160
def w44 : Nat := 14468034567615334600
def w45 : Nat := 17316428875798958160
def w46 : Nat := 6872316011595390720
def w47 : Nat := 9259542123273814144
def w48 : Nat := 12297652773417781770
def w49 : Nat := 18446546492328987724
def w50 : Nat := 11529390970613309440
def w51 : Nat := 12948693356635160576
def w52 : Nat := 12898506148373639936
def w53 : Nat := 17361377598347673840
def w54 : Nat := 18085043209519168250
def w55 : Nat := 6148820867675914240
def w56 : Nat := 14699973487531969536
def w57 : Nat := 17361447211177623616
def w58 : Nat := 17361587673788104704
def w59 : Nat := 176609055252640
def w60 : Nat := 225176545447116
def w61 : Nat := 723402415575534250
def w62 : Nat := 1085086035472220160
def w63 : Nat := 45036683478958240
def w64 : Nat := 1081144286285725440
def w65 : Nat := 1152640029898506240
def w66 : Nat := 8102099357864587376
def w67 : Nat := 11596945995831746800
def w68 : Nat := 12252616777133591050
def w69 : Nat := 18378908608601456640
def w70 : Nat := 18419899089289257120
def w71 : Nat := 18446727516610621680
def w72 : Nat := 1080880403494997760
def w73 : Nat := 11574251045037015040
def w74 : Nat := 11719107999768421026
def w75 : Nat := 12252792698994076170
def w76 : Nat := 12731870419501494448
def w77 : Nat := 14757170082422194176
def w78 : Nat := 17294087486712115440
def w79 : Nat := 17361553176610775200
def w80 : Nat := 18446479095702163200
def w81 : Nat := 18446650250148948650
def w82 : Nat := 18446686903399861248
def w83 : Nat := 45212605339443360
def w84 : Nat := 868082898690641100
def w85 : Nat := 3038287259199220266
def w86 : Nat := 5787213483448750080
def w87 : Nat := 6872388167045980320
def w88 : Nat := 10127624197330734220
def w89 : Nat := 11574515958619894000
def w90 : Nat := 13889312360277000192
def w91 : Nat := 14178673876263027908
def w92 : Nat := 14703351238792891404
def w93 : Nat := 18229670572478745804
def w94 : Nat := 18422724877122972330
def w95 : Nat := 18422818335611355050
def w96 : Nat := 18446649520004508160
def w97 : Nat := 57421771435671756
def w98 : Nat := 624321024727058602
def w99 : Nat := 5497853685449641164
def w100 : Nat := 5497994422938029260
def w101 : Nat := 6124988953138320640
def w102 : Nat := 12659529495044140800
def w103 : Nat := 14468034292737427592
def w104 : Nat := 14757253971723439180
def w105 : Nat := 17339123139398922400
def w106 : Nat := 18085042865921784490
def w107 : Nat := 18374702976624234240
def w108 : Nat := 18374779942438196480
def w109 : Nat := 18398611856975790080
def w110 : Nat := 18442505391958978800
def w111 : Nat := 72056494543077120
def w112 : Nat := 768614333720210090
def w113 : Nat := 868152717679021132
def w114 : Nat := 4539697694678990592
def w115 : Nat := 5479838462302243852
def w116 : Nat := 5533882482476993740
def w117 : Nat := 5787214514240901360
def w118 : Nat := 6125175870115086080
def w119 : Nat := 6196671613727866880
def w120 : Nat := 6917247554274918400
def w121 : Nat := 9838338564826909900
def w122 : Nat := 11574532107696930720
def w123 : Nat := 12297650565804591112
def w124 : Nat := 12948890169216578304
def w125 : Nat := 17293822573129236480
def w126 : Nat := 17650807902529930308
def w127 : Nat := 18062524867779689130
def w128 : Nat := 18374742559042843392
def w129 : Nat := 18377512271783528970
def w130 : Nat := 18396359284067467084
def w131 : Nat := 18398892232440938240
def w132 : Nat := 18442521884633399280
def w133 : Nat := 18446463333172183210
def w134 : Nat := 18446567056632405760
def w135 : Nat := 18446674533894045888
def w136 : Nat := 18446726485818470400
def w137 : Nat := 104453604663040
def w138 : Nat := 263882790727680
def w139 : Nat := 48115702584504570
def w140 : Nat := 922126094231669964
def w141 : Nat := 1085350949055099120
def w142 : Nat := 3472540227093983472
def w143 : Nat := 3526372316402430192
def w144 : Nat := 6149008514797120170
def w145 : Nat := 11574391782525403136
def w146 : Nat := 11601167776886005920
def w147 : Nat := 12297642465496268970
def w148 : Nat := 12297917687000660730
def w149 : Nat := 13527611517561453312
def w150 : Nat := 14738254668489084040
def w151 : Nat := 14757394382794312704
def w152 : Nat := 17307597460963651632
def w153 : Nat := 17339035178468679840
def w154 : Nat := 17361429550272098352
def w155 : Nat := 17578660955975578368
def w156 : Nat := 17723341293061797120
def w157 : Nat := 18229529285234543692
def w158 : Nat := 18374862405810298880
def w159 : Nat := 18379188984066604800
def w160 : Nat := 18397292786619535440
def w161 : Nat := 18419722480234004480
def w162 : Nat := 18446463633819894000
def w163 : Nat := 18446550907555369040
def w164 : Nat := 281062659915680
def w165 : Nat := 22606302669721680
def w166 : Nat := 67554681621053600
def w167 : Nat := 67730947078922480
def w168 : Nat := 70644695842880250
def w169 : Nat := 723577650241251850
def w170 : Nat := 768437724664957450
def w171 : Nat := 913681716079365294
def w172 : Nat := 2459565876494606882
def w173 : Nat := 2459715994191571626
def w174 : Nat := 2497847057451721386
def w175 : Nat := 3675217672255110912
def w176 : Nat := 3746713415867891712
def w177 : Nat := 4557361348983324672
def w178 : Nat := 4919326022949991668
def w179 : Nat := 4957412933946328268
def w180 : Nat := 4968672104816067828
def w181 : Nat := 5787389748906618960
def w182 : Nat := 6510615899024284330
def w183 : Nat := 6655278240197528652
def w184 : Nat := 6845471435196989440
def w185 : Nat := 6845751810662137600
def w186 : Nat := 6849693559848632320
def w187 : Nat := 6890612572280610720
def w188 : Nat := 8574984534393648896
def w189 : Nat := 8608349214746279936
def w190 : Nat := 9838262921862875136
def w191 : Nat := 9857404096456984780
def w192 : Nat := 11574438692158220970
def w193 : Nat := 11577242446809702570
def w194 : Nat := 11596769043179110400
def w195 : Nat := 11600991167830753280
def w196 : Nat := 12250071364765024000
def w197 : Nat := 12259548201515919906
def w198 : Nat := 12295003594639319200
def w199 : Nat := 12295014589755599520
def w200 : Nat := 12297652730468108800
def w201 : Nat := 12297679264776069666
def w202 : Nat := 12297791268933240832
def w203 : Nat := 12320435685142756090
def w204 : Nat := 12610271374108307200
def w205 : Nat := 12659337080509235200
def w206 : Nat := 12731869663587250176
def w207 : Nat := 13474975696904305408
def w208 : Nat := 13892690936171643084
def w209 : Nat := 14721225174696086604
def w210 : Nat := 14721365912184474700
def w211 : Nat := 17294102948594384640
def w212 : Nat := 17361552489416007680
def w213 : Nat := 17365598692207165440
def w214 : Nat := 17601461820663854148
def w215 : Nat := 17650808658444174580
def w216 : Nat := 17651001416576463940
def w217 : Nat := 17654379923751630080
def w218 : Nat := 17678035916428738560
def w219 : Nat := 17678299799219466240
def w220 : Nat := 17723071912712929280
def w221 : Nat := 17940309606248532104
def w222 : Nat := 17940362382806677640
def w223 : Nat := 18014673391583296000
def w224 : Nat := 18062513142518968320
def w225 : Nat := 18084954904991541930
def w226 : Nat := 18374790937554476800
def w227 : Nat := 18389041707765399552
def w228 : Nat := 18393901841219077188
def w229 : Nat := 18396162471486049356
def w230 : Nat := 18401426606743552000
def w231 : Nat := 18422537230001766400
def w232 : Nat := 18422553765625859850
def w233 : Nat := 18442521541036015520
def w234 : Nat := 18446463290222510240
def w235 : Nat := 18446463479201071308
def w236 : Nat := 18446473641093696010
def w237 : Nat := 18446537661876225092
def w238 : Nat := 18446556061516125440
def w239 : Nat := 18446612720724707464
def w240 : Nat := 18446638524888227840
def w241 : Nat := 18446726829415854160
def w242 : Nat := 150117696964744
def w243 : Nat := 186916976765440
def w244 : Nat := 196812581417728
def w245 : Nat := 211930866303168
def w246 : Nat := 224300372118528
def w247 : Nat := 264226388111440
def w248 : Nat := 264569985495200
def w249 : Nat := 275951648832250
def w250 : Nat := 280701882662732
def w251 : Nat := 281105609588650
def w252 : Nat := 281406257299440
def w253 : Nat := 3002396888967850
def w254 : Nat := 22782911724974320
def w255 : Nat := 38468243962768042
def w256 : Nat := 45141137083621280
def w257 : Nat := 45223643405396650
def w258 : Nat := 45300909867069680
def w259 : Nat := 47862471312673450
def w260 : Nat := 48001009777805482
def w261 : Nat := 48027398056878250
def w262 : Nat := 49733865873387696
def w263 : Nat := 54255126407332032
def w264 : Nat := 54308109123907824
def w265 : Nat := 57646071807790284
def w266 : Nat := 67554338023669840
def w267 : Nat := 67642986148679920
def w268 : Nat := 67741985144875770
def w269 : Nat := 67766131451019504
def w270 : Nat := 70369817935872250
def w271 : Nat := 578721932460427400
def w272 : Nat := 578900199373056682
def w273 : Nat := 578937728797297868
def w274 : Nat := 723401685431093760
def w275 : Nat := 723437599947631274
def w276 : Nat := 723567299370066080
def w277 : Nat := 868153267434835148
def w278 : Nat := 868223361301122188
def w279 : Nat := 868260890725363374
def w280 : Nat := 868293180289502220
def w281 : Nat := 886167116192697420
def w282 : Nat := 904111420840086668
def w283 : Nat := 922337200464252108
def w284 : Nat := 1085102528146640640
def w285 : Nat := 1085273682593426090
def w286 : Nat := 1374463202319078144
def w287 : Nat := 3038287808955034282
def w288 : Nat := 4629965331597684976
def w289 : Nat := 4679311413463761136
def w290 : Nat := 4919132337104766156
def w291 : Nat := 4919281870686178508
def w292 : Nat := 4968865618862601460
def w293 : Nat := 5476657523622739712
def w294 : Nat := 5497852809276312576
def w295 : Nat := 5498049948275244876
def w296 : Nat := 5547393487520681212
def w297 : Nat := 5548153267235520512
def w298 : Nat := 5548237156536765516
def w299 : Nat := 5832249823330324560
def w300 : Nat := 5832426432385577200
def w301 : Nat := 6147507294877799760
def w302 : Nat := 6148826365234054400
def w303 : Nat := 6148914326164296960
def w304 : Nat := 6149085781258793200
def w305 : Nat := 6510615211829516810
def w306 : Nat := 6510616242621668090
def w307 : Nat := 6510792164482153210
def w308 : Nat := 6555652238905858810
def w309 : Nat := 6845487927871409920
def w310 : Nat := 6845564893685372160
def w311 : Nat := 6849787018337015040
def w312 : Nat := 6869396808222965760
def w313 : Nat := 6869413300897386240
def w314 : Nat := 6872295120874458112
def w315 : Nat := 8102098876828250112
def w316 : Nat := 8102099907620401392
def w317 : Nat := 9151454082924314368
def w318 : Nat := 9187061766998130688
def w319 : Nat := 9187201404974890752
def w320 : Nat := 9259541573518000128
def w321 : Nat := 9259588483150817962
def w322 : Nat := 9259665749612490992
def w323 : Nat := 9271364252687040682
def w324 : Nat := 9291067801709084912
def w325 : Nat := 9799982325021313024
def w326 : Nat := 9838113388281462784
def w327 : Nat := 9838334149600528584
def w328 : Nat := 9856348548114204872
def w329 : Nat := 10091594850547567628
def w330 : Nat := 10127482910086532108
def w331 : Nat := 10127624472208641228
def w332 : Nat := 11529478931543552000
def w333 : Nat := 11574262083102968330
def w334 : Nat := 11574339349564641360
def w335 : Nat := 11719107450012607010
def w336 : Nat := 12249790989299875840
def w337 : Nat := 12249978636421081770
def w338 : Nat := 12275223079803312730
def w339 : Nat := 12297653460612549290
def w340 : Nat := 12297783022596030592
def w341 : Nat := 12297817657212313600
def w342 : Nat := 12297818344407081120
def w343 : Nat := 12297906648934707440
def w344 : Nat := 12321567108377804800
def w345 : Nat := 12541590431802895884
def w346 : Nat := 12587011257156897804
def w347 : Nat := 12610095452247822080
def w348 : Nat := 12614301084225044480
def w349 : Nat := 12614488001201809920
def w350 : Nat := 12657946198299774720
def w351 : Nat := 12658122850304700330
def w352 : Nat := 12731869869745680432
def w353 : Nat := 12898309335792222208
def w354 : Nat := 13527405908887011328
def w355 : Nat := 13835269164735971328
def w356 : Nat := 13853283838127554624
def w357 : Nat := 13889101254044418048
def w358 : Nat := 13889171897666519104
def w359 : Nat := 13889326430589865164
def w360 : Nat := 14178673326507213892
def w361 : Nat := 14450019894223751304
def w362 : Nat := 14468034533255596224
def w363 : Nat := 14699749187159851008
def w364 : Nat := 14699974363705298124
def w365 : Nat := 14703140132560309260
def w366 : Nat := 14703210501304503308
def w367 : Nat := 14703351788548705420
def w368 : Nat := 14719114078010526788
def w369 : Nat := 14754017507706719424
def w370 : Nat := 14757170958595522764
def w371 : Nat := 14757183328101338124
def w372 : Nat := 14757245141270676548
def w373 : Nat := 14757320200119158920
def w374 : Nat := 14757382013288497344
def w375 : Nat := 15914838024376868060
def w376 : Nat := 16204198715729174752
def w377 : Nat := 17072280652347141324
def w378 : Nat := 17076784458133990652
def w379 : Nat := 17216961135462248174
def w380 : Nat := 17311907615265013824
def w381 : Nat := 17316464060171055184
def w382 : Nat := 17316616522920164090
def w383 : Nat := 17325436075055796304
def w384 : Nat := 17361447967091867888
def w385 : Nat := 17361464528485765120
def w386 : Nat := 17361465559277916400
def w387 : Nat := 17361517854799724672
def w388 : Nat := 17361564214676728490
def w389 : Nat := 17361652519204354810
def w390 : Nat := 17364280351995351290
def w391 : Nat := 17364467268972116730
def w392 : Nat := 17510262536618963712
def w393 : Nat := 17578393774649966592
def w394 : Nat := 17601462576578098420
def w395 : Nat := 17654204001891144960
def w396 : Nat := 17721757996317431040
def w397 : Nat := 17721934948970067440
def w398 : Nat := 17723247834573414400
def w399 : Nat := 17723347864361761530
def w400 : Nat := 18037004816346009680
def w401 : Nat := 18039830604179724890
def w402 : Nat := 18082139425079339520
def w403 : Nat := 18082228416801733360
def w404 : Nat := 18084767257870336000
def w405 : Nat := 18085032171453214960
def w406 : Nat := 18085042135777344000
def w407 : Nat := 18085043166569495280
def w408 : Nat := 18179989689321933900
def w409 : Nat := 18229705894289796332
def w410 : Nat := 18374770046833544192
def w411 : Nat := 18374873400926579200
def w412 : Nat := 18374950366740541440
def w413 : Nat := 18377605730271911690
def w414 : Nat := 18378077429350272012
def w415 : Nat := 18379095568527895050
def w416 : Nat := 18396078582184804352
def w417 : Nat := 18397309279293955920
def w418 : Nat := 18398876083363901520
def w419 : Nat := 18401437644809505290
def w420 : Nat := 18401514911271178320
def w421 : Nat := 18401602528604037120
def w422 : Nat := 18410856568221368448
def w423 : Nat := 18419826933838667520
def w424 : Nat := 18419919980010189728
def w425 : Nat := 18422801799987261600
def w426 : Nat := 18425247113848004768
def w427 : Nat := 18442240478376099840
def w428 : Nat := 18442334280461866320
def w429 : Nat := 18442428082547632800
def w430 : Nat := 18442521197438631760
def w431 : Nat := 18446475848706886668
def w432 : Nat := 18446603890271944832
def w433 : Nat := 18446659415609160448
def w434 : Nat := 18446727173013237920
def w435 : Nat := 18446744069414584320

def s0_T : Nat := 9404222468949967490
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,7],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,128]
def s0_QM : List Nat := [1,8,32,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 2 4 16 17 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w20,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w7,w2,w0],[w20,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 2 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [4656]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 13599952493558414524
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[1],[]],[2,3,4,5,7],[1,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,16,32,128]
def s1_QM : List Nat := [2,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 5 2 4 341 1023 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w6,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w7,w4,w0],[w13,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [4146]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 2893606913523066920
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[3,5],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,32]
def s2_QM : List Nat := [2,4,16,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 2 4 16 17 255 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w7,w5],[w20,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w7,w2,w0],[w20,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [4656]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3182967604875373612
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,32]
def s3_QM : List Nat := [1,2,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 2 5 32 33 1023 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w4,w376],[w375,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w4,w379,w0],[w172,w4,w0],[w5,w4,w0],[w15,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 7957419012188434030
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[0],[]],[1,2,3,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32,64]
def s4_QM : List Nat := [1,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 5 2 4 341 1023 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w74,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w5,w2,w4],[w20,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [4146]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,2,5],[0,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,32]
def s5_QM : List Nat := [1,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 3 3 8 73 511 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,5],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,32]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 2 4 16 17 255 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 12457146650279849184
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,1)]),(1,[]),(2,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[5,6,7,10,11,13,15],[1,2,3,4,9,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [32,64,128,1024,2048,8192,32768]
def s7_QM : List Nat := [2,4,8,16,512,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 4 4 63 7 6 64 69810262081 4398046511103 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,3,4,5,1,6]]
def s7_d_3 : List (List Nat) := [[w140,w2,w0,w3],[w351,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w15,w4,w0,w3],[w2,w4,w12,w0,w3],[w72,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decHints s7_P 7 [70313216]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 3 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 3) (nx := s7_x_4) (decHints s7_P 13 [2470190439654621665,6]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 770127287490185904
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(0,2,3)]),(0,[(3,0,2),(1,1,3)]),(1,[]),(0,[]),(1,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(0,[(3,0,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,5,7,9],[0,1,3,6,8,10,12,13,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,32,128,512]
def s8_QM : List Nat := [1,2,8,64,256,1024,4096,8192,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 12 12 511 4 9 512 134480385 68719476735 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[3,2,20,5,9,10,12,13,14,15,16,17,18,19,0,1],[4,6,7,8,11,21,22,23]]
def s8_d_3 : List (List Nat) := [[w2,w4,w0,w223],[w270,w2,w4,w0],[w2,w4,w397,w3],[w67,w2,w4,w3],[w4,w0,w127,w3],[w29,w4,w0,w3],[w199,w4,w0,w3],[w301,w4,w0,w3],[w26,w72,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [19259]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 9 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w5,w2,w4,w0,w3],[w2,w4,w0,w54,w3],[w20,w2,w4,w0,w3],[w15,w2,w4,w0,w3],[w22,w2,w4,w0,w3],[w2,w4,w0,w3,w95],[w25,w2,w4,w0,w3],[w101,w2,w4,w0,w3],[w2,w4,w12,w0,w3],[w2,w4,w0,w3,w132],[w26,w2,w4,w0,w3],[w72,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 9) (nx := s8_x_3) (decHints s8_P 42 [555825218488326913,13366777156890832913,1301558069632764841,32]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 12 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 12) (nx := s8_x_4) (decHints s8_P 23 [12803938904591884544,14680515564319878658]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 211109453807616750
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,2,5,6,9],[0,4,10,13])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,32,64,512]
def s9_QM : List Nat := [1,16,1024,8192]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 5 4 16 69905 1048575 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 1995125078117850032
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,4,[2,3,0],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,3,[2,1,0],true),(17361641481138401520,3,[3,1,0],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,1,2),(2,0,3)]),(1,[]),(0,[]),(0,[(0,0,2)]),(2,[]),(0,[(2,0,2)]),(3,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[2],[]],[4,5,7,8,9,11,12],[0,3,6,10,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,32,128,256,512,2048,4096]
def s10_QM : List Nat := [1,8,64,1024,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 7 7 63 7 6 64 69810262081 4398046511103 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[2,6,4,1,7,0,3,5,8,10,11,12]]
def s10_d_3 : List (List Nat) := [[w67,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [5]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w5,w2,w4,w0,w3],[w15,w2,w4,w0,w3],[w2,w4,w12,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 1) (nx := s10_x_3) (decHints s10_P 7 [24389123]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 19 [16177533085796066048,1183925]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 1842000354289392016
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (71777214294589695,4,[2,0,1],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[3,0,1],false),(17361641481138401520,4,[3,0,1],true),(71777214294589695,4,[2,0,1],false),(18374966859414961920,4,[2,0,1],true)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_5
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,7,8,11],[0,5,6,9,10,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,128,256,2048]
def s11_QM : List Nat := [1,32,64,512,1024,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 6 6 63 4 6 64 266305 16777215 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s11_d_5 : List (List Nat) := [[w7,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 15 [1288105721098014976]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 1 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 1) (nx := s11_x_5) (decHints s11_P 24 [216758908030685190,842138884]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 3241515293398019324
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s3_B s3_L (by decide +kernel)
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
def s12_d_4 : List (List Nat) := [[w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [1504]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 9406474303123915402
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,3,7,9,15],[0,5,6,8,11])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,128,512,32768]
def s13_QM : List Nat := [1,32,64,256,2048]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 5 5 32 1082401 33554431 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [2016]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 551610690132489984
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (225176545447116,4,[3,0,2],false) := mkSlice (w := 2) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (14757170082422194176,4,[3,0,2],true) := mkSlice (w := 18) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (280375465148160,4,[1,0,2],true) := mkSlice (w := 8) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (2459565876494606882,4,[3,4,2],false) := mkSlice (w := 1) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (1229782938247303441,3,[3,4,2],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (71776119077928960,4,[1,2,0],true) := mkSlice (w := 16) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (18374966859414961920,6,[4,1,2,0],true) := mkSlice (w := 8) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (14699973487531969536,4,[4,0,2],true) := mkSlice (w := 10) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SliceProp true s14_R s14_T (12297641735351828480,3,[3,1,2],true) := mkSlice (w := 17) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SliceProp true s14_R s14_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SliceProp true s14_R s14_T (6148914691236517205,4,[3,4,1,2],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_14 : SliceProp true s14_R s14_T (57421771435671756,4,[4,0,2],false) := mkSlice (w := 2) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_15 : SliceProp true s14_R s14_T (12297829382473034410,6,[2,1,3,4],false) := mkSlice (w := 1) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_16 : SliceProp true s14_R s14_T (14757395258967641292,7,[0,2,3,4],false) := mkSlice (w := 2) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_17 : SliceProp true s14_R s14_T (12249977906276641280,3,[4,1,2],true) := mkSlice (w := 9) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_18 : SliceProp true s14_R s14_T (3689348814741910323,5,[0,3,4,2],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_19 : SliceProp true s14_R s14_T (71777214294589695,5,[4,0,2,1],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(225176545447116,4,[3,0,2],false),(14757170082422194176,4,[3,0,2],true),(280375465148160,4,[1,0,2],true),(3472328296227680304,4,[0,3,4],false),(2459565876494606882,4,[3,4,2],false),(1229782938247303441,3,[3,4,2],false),(71776119077928960,4,[1,2,0],true),(18374966859414961920,6,[4,1,2,0],true),(17361641481138401520,6,[0,1,3,4],false),(9838263505978427528,4,[2,3,4],false),(14699973487531969536,4,[4,0,2],true),(12297641735351828480,3,[3,1,2],true),(13889313184910721216,4,[0,3,4],false),(6148914691236517205,4,[3,4,1,2],false),(57421771435671756,4,[4,0,2],false),(12297829382473034410,6,[2,1,3,4],false),(14757395258967641292,7,[0,2,3,4],false),(12249977906276641280,3,[4,1,2],true),(3689348814741910323,5,[0,3,4,2],false),(71777214294589695,5,[4,0,2,1],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_19
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(2,0,1),(2,0,2)]),(3,[(3,0,2),(1,1,3)]),(4,[]),(3,[]),(5,[]),(6,[]),(7,[(0,2,3),(2,1,4)]),(8,[(3,0,3),(1,2,4)]),(8,[(3,0,3),(2,2,4)]),(8,[(0,2,3),(1,0,4)]),(8,[(1,2,3),(3,0,4)]),(9,[]),(10,[]),(3,[(2,0,1)]),(11,[]),(6,[(0,0,2)]),(7,[(0,1,3),(3,0,2)]),(9,[(0,0,2)]),(2,[(0,0,2),(0,0,1)]),(12,[]),(9,[(0,0,2),(0,0,1)]),(13,[]),(2,[]),(4,[(0,1,2)]),(6,[(2,0,1)]),(14,[]),(2,[(2,0,1)]),(8,[(0,2,3),(2,0,4)]),(15,[(3,0,1),(3,0,3),(2,2,5)]),(3,[(3,0,2)]),(3,[(0,0,2)]),(3,[(1,0,1)]),(16,[(0,1,3),(0,1,2),(1,2,3)]),(7,[(3,2,3),(1,0,4)]),(8,[(3,2,3),(2,2,3)]),(8,[(1,2,3),(0,0,4)]),(12,[(0,0,1)]),(8,[(1,0,2)]),(7,[(0,1,3)]),(8,[(3,0,2)]),(8,[(1,0,3)]),(8,[(3,0,3)]),(8,[(0,2,3)]),(8,[(1,2,3)]),(2,[(0,0,1)]),(8,[(2,2,3)]),(8,[(3,2,3)]),(7,[(2,2,3)]),(9,[(0,0,1)]),(15,[(0,0,2)]),(15,[(0,2,3)]),(15,[(3,2,3)]),(15,[(0,0,3)]),(7,[(0,2,3)]),(16,[(0,0,1)]),(15,[(3,0,2),(3,0,1)]),(4,[(2,1,2)]),(4,[(0,0,2)]),(15,[(2,0,2)]),(17,[]),(8,[(2,0,3)]),(15,[(3,0,3),(2,2,4)]),(8,[(0,0,3)]),(7,[(3,0,2)]),(15,[(3,0,3)]),(16,[(0,1,3),(0,1,2)]),(7,[(3,2,3)]),(8,[(2,0,2)]),(8,[(0,0,2)]),(12,[(2,0,1)]),(2,[(2,0,2)]),(6,[(1,0,1)]),(12,[(2,0,2)]),(2,[(0,0,2)]),(7,[]),(16,[]),(8,[]),(15,[]),(16,[(2,0,2)]),(16,[(2,1,2)]),(15,[(1,2,3)]),(15,[(2,2,3)]),(7,[(2,1,3)]),(15,[(2,0,3)]),(15,[(1,0,2)]),(15,[(3,0,2)]),(15,[(1,0,3)]),(7,[(1,2,3)]),(16,[(0,0,3),(0,0,2)]),(18,[]),(16,[(2,0,1)]),(19,[]),(16,[(0,0,2)]),(16,[(0,0,3)]),(16,[(2,0,3)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[8,9,10,12,13,15,16,17,18,21,23,24,25,26],[0,1,2,4,5,6,7,11,14,19,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [256,512,1024,4096,8192,32768,65536,131072,262144,2097152,8388608,16777216,33554432,67108864]
def s14_QM : List Nat := [1,2,4,16,32,64,128,2048,16384,524288,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 97 97 131071 14 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,2199040032896]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[7,4,0,5,24,23,1,27,16,13,76,79,6,78,14,55],[77,8,40,21,45,52,54,47,51,56,44,48,49,53,61,68],[15,60,25,62,82,32,64,29,97,37,84,43,26,65,70,42],[46,69,98,31,80,101,17,33,104,28,330,371,66,83,99,125],[335,112,116,117,75,81,109,114,120,123,124,127,128,138,141,218],[302,394,3,39,103,110,111,113,115,118,119,121,122,126,131,133],[177,178,179,322,337,354,395,417,41,59,100,102,105,107,108,132],[137,139,140,142,150,259,300,306,319,347,352,400,416,428,72,106],[129,134,135,136,143,146,155,156,160,163,207,287,289,291,293,310],[321,332,339,361,370,425,10,12,85,86,87,89,95,130,144,145],[149,152,159,186,187,188,194,195,196,200,202,206,212,216,220,222],[224,225,227,228,229,257,258,263,277,285,292,295,303,308,315,317],[318,326,327,329,333,338,342,345,364,366,367,372,385,386,389,398],[404,408,409,411,413,415,419,429,431,432,473,496,2,9,36,58],[74,96,147,148,151,154,157,162,164,165,166,168,173,174,181,182],[183,184,185,189,190,191,192,193,198,199,204,208,209,210,211,213],[215,223,226,230,231,235,236,239,244,250,268]]
def s14_d_3 : List (List Nat) := [[w145,w221,w3,w1],[w6,w2,w57,w34],[w2,w0,w157,w34]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 3 = s14_d_3.length := rfl
def s14_d_4_0 : List (List Nat) := [[w8,w7,w16,w24,w1],[w2,w58,w221,w3,w1],[w7,w145,w58,w3,w1],[w42,w4,w222,w3,w1],[w8,w19,w13,w24,w1],[w19,w2,w126,w3,w10],[w19,w2,w215,w3,w1],[w6,w41,w2,w0,w1],[w2,w4,w0,w34,w49],[w6,w2,w0,w34,w49],[w6,w23,w2,w57,w3],[w6,w2,w51,w0,w34],[w29,w6,w0,w1,w10],[w8,w29,w6,w0,w1],[w8,w6,w120,w2,w0],[w8,w6,w2,w24,w1],[w6,w2,w9,w0,w34],[w14,w6,w2,w0,w34],[w23,w2,w0,w157,w3],[w2,w52,w51,w0,w10],[w98,w6,w0,w1,w10],[w8,w98,w6,w0,w1],[w6,w2,w384,w3,w1],[w6,w123,w57,w3,w1],[w6,w2,w57,w3,w10],[w18,w6,w2,w57,w3],[w2,w0,w408,w3,w1],[w8,w65,w6,w2,w0],[w6,w2,w12,w9,w10],[w18,w64,w6,w2,w0],[w111,w6,w2,w0,w1],[w256,w2,w4,w0,w1],[w2,w104,w0,w34,w1],[w87,w2,w4,w0,w34],[w87,w41,w2,w4,w0],[w46,w2,w4,w12,w9],[w38,w183,w0,w3,w1],[w305,w4,w11,w3,w1],[w5,w103,w11,w3,w1],[w42,w44,w11,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_0 : LevelN true s14_T 4 s14_d_4_0 := levelStep_fast (nl := 3) (nx := s14_x_3) (decHints s14_P 15 [17858973397678452162,1310786527024]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_1 : List (List Nat) := [[w306,w4,w11,w3,w1],[w8,w20,w4,w45,w1],[w4,w45,w401,w3,w1],[w20,w4,w45,w1,w10],[w29,w15,w4,w9,w10],[w2,w102,w4,w12,w9],[w338,w4,w0,w3,w1],[w182,w4,w0,w3,w1],[w182,w4,w11,w3,w1],[w42,w103,w11,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_1 : LevelN true s14_T 4 s14_d_4_1 := levelStep_fast (nl := 3) (nx := s14_x_3) (decHints s14_P 1 [27]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4 : List (List Nat) := (s14_d_4_0 ++ s14_d_4_1)
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := (LevelN_append s14_l_4_0 s14_l_4_1)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 50 = s14_d_4.length := by decide +kernel
def s14_d_5_0 : List (List Nat) := [[w6,w2,w0,w17,w3,w1],[w8,w6,w2,w0,w3,w1],[w2,w4,w0,w3,w422,w1],[w319,w2,w4,w0,w3,w1],[w47,w2,w4,w11,w3,w1],[w32,w66,w2,w4,w3,w1],[w66,w33,w4,w0,w3,w1],[w66,w2,w4,w11,w3,w1],[w7,w5,w4,w0,w34,w1],[w7,w41,w5,w4,w0,w1],[w7,w4,w0,w3,w70,w1],[w46,w7,w4,w0,w3,w1],[w7,w5,w4,w11,w3,w1],[w7,w4,w0,w3,w160,w1],[w7,w102,w4,w0,w3,w1],[w15,w7,w4,w11,w3,w1],[w7,w4,w0,w3,w232,w1],[w7,w16,w24,w3,w1],[w8,w7,w4,w24,w0,w1],[w25,w114,w7,w0,w1],[w8,w25,w7,w16,w0,w1],[w139,w7,w4,w0,w3,w1],[w7,w21,w0,w3,w135],[w7,w21,w0,w3,w82],[w7,w4,w0,w224,w3,w1],[w7,w4,w0,w219,w3,w1],[w7,w2,w16,w9,w3,w10],[w7,w2,w16,w11,w3,w1],[w7,w2,w16,w53,w3,w1],[w7,w2,w58,w3,w1],[w29,w7,w4,w0,w1,w10],[w7,w2,w4,w12,w9,w10],[w7,w4,w45,w0,w3,w1],[w117,w7,w4,w0,w3,w1],[w320,w2,w4,w11,w3,w1],[w2,w4,w11,w222,w3,w1],[w271,w2,w4,w11,w3,w1],[w315,w2,w4,w11,w3,w1],[w7,w42,w4,w11,w3,w1],[w86,w7,w4,w11,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 50) (nx := s14_x_4) (decHints s14_P 84 [2245873447813709840,7809002816474406695,3300509271806030057,15856819730072214289,9394876618211659250,12975115928234689070,7185637306854160520,17507375994024882214,65914699515014]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := [[w7,w2,w90,w11,w3,w1],[w181,w7,w4,w0,w3,w1],[w262,w2,w4,w0,w3,w1],[w33,w76,w4,w0,w3,w1],[w2,w206,w4,w0,w3,w1],[w2,w76,w4,w11,w3,w1],[w19,w2,w57,w3,w1],[w13,w5,w4,w0,w34,w1],[w13,w41,w5,w4,w0,w1],[w13,w4,w0,w3,w70,w1],[w5,w149,w4,w0,w3,w1],[w13,w46,w4,w0,w3,w1],[w13,w5,w4,w11,w3,w1],[w19,w13,w24,w3,w1],[w8,w13,w4,w24,w0,w1],[w8,w25,w19,w13,w0,w1],[w139,w13,w4,w0,w3,w1],[w19,w2,w126,w3,w1],[w19,w13,w2,w9,w3,w10],[w19,w2,w0,w3,w228,w1],[w13,w2,w0,w155,w3,w1],[w19,w2,w149,w0,w3,w1],[w19,w13,w2,w11,w3,w1],[w19,w13,w2,w53,w3,w1],[w2,w4,w0,w214,w1,w10],[w29,w13,w4,w0,w1,w10],[w13,w2,w4,w12,w9,w10],[w8,w180,w2,w4,w0,w1],[w2,w4,w0,w126,w3,w10],[w18,w178,w2,w4,w0,w3],[w2,w4,w380,w0,w3,w1],[w13,w4,w45,w0,w3,w1],[w292,w2,w4,w0,w3,w1],[w2,w4,w0,w216,w3,w1],[w2,w4,w11,w216,w3,w1],[w2,w206,w4,w11,w3,w1],[w13,w42,w4,w11,w3,w1],[w84,w13,w2,w11,w3,w1],[w2,w4,w0,w215,w3,w1],[w2,w4,w0,w394,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 50) (nx := s14_x_4) (decHints s14_P 71 [3920321642784052504,1016514331784716758,10003248681876354875,2323591441735098851,160193408535294015,1278109772539772909,723416028460545]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_2 : List (List Nat) := [[w6,w31,w2,w0,w3,w1],[w6,w2,w0,w3,w1,w28],[w6,w23,w2,w0,w3,w1],[w47,w2,w4,w0,w34,w1],[w47,w41,w2,w4,w0,w1],[w5,w2,w37,w0,w34,w1],[w41,w5,w2,w37,w0,w1],[w2,w37,w0,w3,w70,w1],[w46,w2,w37,w0,w3,w1],[w5,w2,w37,w11,w3,w1],[w122,w2,w37,w0,w3,w1],[w146,w2,w37,w0,w3,w1],[w2,w52,w4,w0,w43,w1],[w23,w2,w4,w0,w3,w49],[w2,w51,w4,w0,w3,w28],[w6,w2,w4,w0,w34,w1],[w6,w41,w2,w4,w0,w1],[w6,w31,w2,w0,w130,w1],[w6,w2,w52,w0,w43,w1],[w6,w31,w2,w52,w0,w1],[w6,w2,w0,w3,w49,w28],[w6,w23,w2,w0,w3,w49],[w6,w5,w2,w57,w3,w1],[w6,w2,w51,w0,w3,w28],[w6,w23,w2,w51,w0,w3],[w29,w6,w0,w3,w1],[w6,w35,w2,w0,w3,w1],[w6,w2,w0,w3,w1,w240],[w6,w120,w2,w0,w3,w1],[w6,w50,w2,w0,w1,w10],[w8,w6,w50,w2,w0,w1],[w6,w2,w12,w0,w43,w1],[w6,w2,w0,w3,w161,w1],[w164,w6,w2,w0,w3,w1],[w6,w2,w24,w0,w3,w1],[w6,w2,w24,w3,w1],[w6,w2,w0,w3,w1,w234],[w6,w2,w0,w3,w230,w1],[w8,w63,w6,w2,w0,w1],[w6,w184,w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_2 : LevelN true s14_T 5 s14_d_5_2 := levelStep_fast (nl := 50) (nx := s14_x_4) (decHints s14_P 54 [3607908231846550891,8210647001087481522,17380023543312307999,15970321796905038115,18023190057102588703,7737455417849828785,3714119531]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_3 : List (List Nat) := [[w6,w2,w0,w3,w1,w134],[w137,w6,w2,w0,w3,w1],[w6,w195,w2,w0,w3,w1],[w6,w31,w2,w12,w0,w1],[w26,w6,w31,w2,w0,w1],[w6,w40,w2,w0,w3,w1],[w6,w185,w2,w0,w3,w1],[w6,w2,w9,w0,w3,w28],[w14,w6,w2,w0,w3,w28],[w6,w2,w0,w158,w3,w1],[w6,w48,w0,w3,w1],[w6,w2,w27,w0,w3,w1],[w6,w2,w27,w3,w1],[w6,w2,w0,w226,w3,w1],[w6,w5,w2,w0,w34,w1],[w6,w41,w5,w2,w0,w1],[w6,w23,w2,w0,w34,w1],[w6,w2,w0,w34,w1],[w6,w23,w41,w2,w0,w1],[w6,w41,w2,w0,w3,w1],[w6,w41,w2,w0,w1],[w6,w23,w2,w9,w0,w3],[w14,w6,w23,w2,w0,w3],[w296,w5,w2,w0,w3,w1],[w5,w2,w0,w157,w3,w1],[w6,w2,w0,w3,w70,w1],[w5,w2,w124,w0,w3,w1],[w6,w46,w2,w0,w3,w1],[w6,w5,w2,w11,w3,w1],[w6,w122,w2,w0,w3,w1],[w6,w146,w2,w0,w3,w1],[w2,w4,w0,w3,w229,w1],[w2,w124,w4,w0,w3,w1],[w6,w2,w4,w11,w3,w1],[w8,w6,w2,w0,w130,w1],[w6,w2,w0,w3,w416,w1],[w250,w6,w2,w0,w3,w1],[w2,w52,w51,w0,w3,w1],[w98,w6,w52,w0,w3,w1],[w98,w6,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_3 : LevelN true s14_T 5 s14_d_5_3 := levelStep_fast (nl := 50) (nx := s14_x_4) (decHints s14_P 67 [8210649634431571233,7742240950665154034,7742240947814289259,18307378139153309470,1105875734710182157,1843047527410479388,17776006924461323026,248455521784176]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_4 : List (List Nat) := [[w6,w2,w353,w0,w3,w1],[w6,w2,w0,w3,w1,w433],[w244,w6,w2,w0,w3,w1],[w6,w297,w2,w0,w3,w1],[w6,w2,w52,w0,w1,w10],[w8,w6,w2,w52,w0,w1],[w2,w51,w0,w3,w1,w49],[w6,w123,w0,w3,w1,w49],[w6,w123,w0,w3,w1],[w6,w2,w57,w3,w1,w49],[w6,w2,w57,w3,w1],[w6,w2,w0,w3,w49,w10],[w18,w6,w2,w0,w3,w49],[w6,w2,w0,w410,w3,w1],[w293,w6,w2,w0,w3,w1],[w6,w2,w51,w0,w3,w10],[w18,w6,w2,w51,w0,w3],[w6,w2,w0,w3,w1,w96],[w6,w119,w2,w0,w3,w1],[w6,w22,w2,w0,w1,w10],[w8,w6,w22,w2,w0,w1],[w6,w2,w0,w3,w1,w133],[w6,w2,w0,w3,w109,w1],[w8,w25,w6,w2,w0,w1],[w6,w118,w2,w0,w3,w1],[w6,w2,w0,w108,w3,w1],[w6,w12,w0,w127,w3,w1],[w29,w6,w12,w0,w3,w1],[w6,w2,w125,w0,w3,w1],[w6,w2,w0,w3,w1,w136],[w138,w6,w2,w0,w3,w1],[w65,w6,w2,w0,w3,w1],[w6,w2,w12,w9,w3,w1],[w6,w2,w12,w0,w1,w10],[w8,w6,w2,w12,w0,w1],[w6,w2,w0,w3,w1,w162],[w6,w2,w0,w3,w69,w1],[w8,w26,w6,w2,w0,w1],[w14,w6,w2,w9,w3,w1],[w64,w6,w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_4 : LevelN true s14_T 5 s14_d_5_4 := levelStep_fast (nl := 50) (nx := s14_x_4) (decHints s14_P 75 [17541788769102949201,14613352943956734336,17525309088111333146,3680271233788751618,6986967453233395471,17362310509807669013,17524649302688754556,157405843162075041]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_5 : List (List Nat) := [[w6,w2,w9,w0,w3,w10],[w18,w6,w2,w9,w0,w3],[w14,w6,w148,w0,w3,w1],[w14,w6,w48,w0,w3,w1],[w6,w2,w0,w107,w3,w1],[w14,w6,w2,w0,w3,w10],[w14,w18,w6,w2,w0,w3],[w6,w2,w0,w3,w229,w1],[w32,w6,w2,w0,w3,w1],[w8,w6,w2,w0,w17,w1],[w6,w2,w0,w17,w1,w10],[w6,w2,w124,w0,w3,w1],[w2,w124,w0,w3,w1],[w6,w33,w0,w3,w1],[w6,w2,w11,w0,w3,w1],[w6,w2,w11,w3,w1],[w6,w295,w2,w0,w3,w1],[w6,w2,w53,w0,w3,w1],[w8,w18,w6,w2,w0,w1],[w6,w298,w2,w0,w3,w1],[w6,w2,w78,w0,w3,w1],[w29,w5,w4,w0,w1,w10],[w8,w29,w5,w4,w0,w1],[w116,w23,w2,w0,w3,w1],[w8,w35,w5,w2,w4,w1],[w41,w5,w2,w4,w0,w1],[w8,w120,w5,w2,w4,w0],[w187,w2,w4,w0,w1],[w2,w4,w0,w3,w421,w1],[w46,w50,w2,w4,w0,w1],[w50,w122,w2,w4,w0,w1],[w2,w4,w0,w158,w43,w1],[w2,w4,w0,w3,w161,w28],[w2,w4,w0,w3,w70,w1],[w2,w104,w0,w3,w43,w1],[w2,w4,w0,w3,w423,w1],[w8,w5,w75,w4,w0,w1],[w2,w210,w0,w3,w1,w28],[w31,w2,w4,w24,w0,w1],[w8,w5,w2,w4,w24,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_5 : LevelN true s14_T 5 s14_d_5_5 := levelStep_fast (nl := 50) (nx := s14_x_4) (decHints s14_P 32 [4019397946401571062,1103686481855127310,2500046299712954875,26022637855]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_6 : List (List Nat) := [[w31,w187,w2,w4,w0,w1],[w63,w2,w4,w0,w1,w134],[w137,w63,w2,w4,w0,w1],[w23,w2,w4,w0,w3,w134],[w100,w31,w2,w0,w3,w1],[w100,w2,w0,w3,w1,w28],[w87,w2,w4,w0,w3,w1],[w87,w2,w4,w0,w3,w28],[w87,w2,w4,w0,w3],[w2,w4,w0,w34,w1,w28],[w39,w2,w9,w0,w3,w28],[w23,w2,w104,w0,w3,w1],[w23,w2,w4,w27,w0,w3],[w59,w2,w4,w0,w34,w1],[w23,w87,w2,w4,w0,w3],[w59,w23,w2,w4,w0,w34],[w59,w23,w41,w2,w4,w0],[w5,w2,w4,w9,w0,w34],[w14,w5,w2,w4,w0,w34],[w46,w22,w2,w4,w0,w1],[w314,w2,w4,w0,w3,w1],[w5,w2,w4,w58,w3,w1],[w2,w4,w0,w3,w426,w1],[w2,w4,w0,w3,w424,w1],[w8,w65,w5,w2,w4,w0],[w5,w2,w4,w12,w9,w10],[w46,w2,w4,w12,w0,w1],[w38,w5,w0,w93,w3,w1],[w183,w2,w9,w0,w3,w1],[w18,w64,w5,w2,w4,w0],[w46,w2,w4,w9,w0,w3],[w14,w46,w2,w4,w0,w3],[w2,w209,w0,w17,w3,w1],[w8,w83,w2,w4,w0,w1],[w2,w4,w45,w0,w3,w1],[w83,w2,w4,w0,w1,w10],[w111,w5,w2,w4,w0,w1],[w294,w46,w2,w0,w3,w1],[w286,w46,w2,w0,w3,w1],[w5,w4,w11,w106,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_6 : LevelN true s14_T 5 s14_d_5_6 := levelStep_fast (nl := 50) (nx := s14_x_4) (decHints s14_P 67 [17469274878041325855,2499429564194910002,15205151806679165967,4896555333796695852,4823693038530608898,2469094506220417675,7401299928057770533,1962299174]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_7 : List (List Nat) := [[w61,w5,w4,w11,w3,w1],[w2,w44,w4,w11,w3,w1],[w36,w44,w0,w17,w3,w1],[w36,w44,w0,w3,w1],[w33,w44,w0,w3,w1],[w2,w44,w11,w3,w1],[w36,w4,w0,w400,w3,w1],[w42,w4,w11,w54,w3,w1],[w2,w91,w4,w11,w3,w1],[w8,w20,w35,w2,w4,w1],[w2,w4,w0,w398,w3,w1],[w22,w2,w4,w0,w156,w1],[w8,w20,w2,w4,w24,w1],[w2,w4,w0,w3,w419,w1],[w2,w4,w0,w3,w413,w1],[w8,w2,w4,w0,w129,w1],[w2,w4,w0,w129,w1,w10],[w20,w4,w45,w17,w3,w1],[w8,w36,w20,w4,w0,w1],[w20,w4,w45,w3,w1],[w36,w20,w4,w0,w1,w10],[w111,w20,w2,w4,w0,w1],[w42,w4,w0,w156,w3,w1],[w20,w42,w4,w11,w3,w1],[w20,w86,w4,w11,w3,w1],[w88,w2,w4,w11,w3,w1],[w39,w2,w9,w0,w3,w163],[w29,w308,w4,w0,w3,w1],[w29,w15,w4,w9,w3,w1],[w29,w15,w4,w0,w1,w10],[w8,w29,w15,w4,w0,w1],[w112,w15,w4,w0,w3,w1],[w8,w65,w15,w2,w4,w0],[w38,w15,w4,w12,w3,w1],[w15,w2,w4,w12,w9,w10],[w2,w102,w4,w12,w0,w1],[w8,w15,w75,w4,w0,w1],[w2,w4,w0,w3,w420,w1],[w39,w2,w27,w0,w3,w1],[w38,w15,w0,w93,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_7 : LevelN true s14_T 5 s14_d_5_7 := levelStep_fast (nl := 50) (nx := s14_x_4) (decHints s14_P 52 [9822211941953812496,1378347261494621503,7201732670658847218,7372111612978788159,4247457613096098587,5206140193458372420,4]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_8 : List (List Nat) := [[w38,w39,w15,w0,w3,w1],[w38,w307,w4,w0,w3,w1],[w18,w64,w15,w2,w4,w0],[w2,w102,w4,w9,w0,w3],[w2,w4,w0,w3,w417,w1],[w15,w68,w4,w0,w3,w1],[w61,w15,w4,w0,w3,w1],[w61,w15,w4,w11,w3,w1],[w169,w15,w4,w0,w3,w1],[w170,w15,w4,w0,w3,w1],[w142,w35,w2,w4,w3,w1],[w39,w35,w2,w0,w3,w1],[w35,w2,w4,w9,w0,w10],[w277,w2,w212,w0,w3,w1],[w22,w2,w16,w4,w9,w10],[w19,w22,w2,w4,w9,w10],[w116,w2,w24,w0,w3,w1],[w2,w4,w382,w0,w3,w1],[w2,w4,w24,w27,w3,w1],[w8,w2,w16,w4,w24,w1],[w8,w19,w2,w4,w24,w1],[w2,w4,w24,w154,w3,w1],[w8,w2,w4,w24,w0,w241],[w2,w4,w0,w390,w3,w1],[w8,w171,w2,w4,w0,w1],[w115,w194,w2,w0,w3,w1],[w115,w186,w2,w0,w3,w1],[w143,w40,w2,w4,w3,w1],[w144,w4,w0,w399,w3,w1],[w144,w334,w4,w0,w3,w1],[w113,w2,w0,w3,w233,w1],[w166,w113,w2,w0,w3,w1],[w100,w2,w27,w0,w3,w1],[w2,w4,w152,w27,w3,w1],[w2,w367,w27,w0,w3,w1],[w2,w4,w27,w0,w3,w69],[w2,w92,w27,w0,w3,w1],[w167,w2,w366,w0,w3,w1],[w85,w2,w4,w11,w3,w1],[w2,w16,w4,w12,w9,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_8 : LevelN true s14_T 5 s14_d_5_8 := levelStep_fast (nl := 50) (nx := s14_x_4) (decHints s14_P 34 [17063158218613829408,14131821062806177087,8590069032089201965,2334159276]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_9 : List (List Nat) := [[w84,w2,w16,w11,w3,w1],[w74,w2,w4,w11,w3,w1],[w19,w2,w58,w3,w1],[w2,w90,w0,w155,w3,w1],[w19,w2,w90,w11,w3,w1],[w145,w2,w4,w58,w3,w1],[w275,w2,w4,w58,w3,w1],[w84,w2,w58,w3,w1],[w2,w4,w383,w0,w3,w1],[w2,w4,w381,w0,w3,w1],[w29,w2,w4,w0,w218,w10],[w29,w2,w4,w9,w0,w10],[w112,w4,w45,w0,w3,w1],[w48,w2,w4,w0,w3,w69],[w276,w141,w2,w4,w3,w1],[w141,w333,w2,w4,w3,w1],[w198,w4,w0,w3,w94,w1],[w2,w4,w153,w3,w110,w1],[w68,w4,w0,w3,w94,w1],[w32,w2,w4,w153,w3,w1],[w281,w2,w0,w17,w3,w1],[w2,w4,w45,w3,w110,w1],[w32,w2,w4,w45,w3,w1],[w8,w2,w4,w45,w0,w1],[w2,w4,w45,w0,w1,w10],[w8,w68,w2,w4,w0,w1],[w32,w2,w209,w0,w3,w1],[w83,w203,w4,w0,w3,w1],[w32,w328,w2,w0,w3,w1],[w165,w68,w4,w0,w3,w1],[w68,w2,w4,w0,w1,w10],[w316,w33,w4,w0,w3,w1],[w117,w190,w4,w0,w3,w1],[w33,w352,w4,w0,w3,w1],[w99,w33,w0,w3,w1],[w33,w362,w0,w3,w1],[w99,w2,w11,w0,w3,w1],[w42,w4,w0,w106,w3,w1],[w2,w103,w11,w0,w3,w1],[w61,w86,w4,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_9 : LevelN true s14_T 5 s14_d_5_9 := levelStep_fast (nl := 50) (nx := s14_x_4) (decHints s14_P 43 [3679214286585738928,16515249748404108342,1987479915374714625,12804700768432353563,14756040465]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_10 : List (List Nat) := [[w61,w42,w4,w11,w3,w1],[w42,w2,w377,w11,w3,w1],[w99,w42,w2,w11,w3,w1],[w99,w2,w4,w11,w3,w1],[w99,w2,w11,w3,w1],[w42,w4,w11,w106,w3,w1],[w2,w103,w4,w11,w3,w1],[w2,w103,w11,w3,w1],[w2,w360,w4,w11,w3,w1],[w61,w86,w4,w11,w3,w1],[w331,w2,w4,w11,w3,w1],[w287,w2,w4,w11,w3,w1],[w84,w2,w90,w11,w3,w1],[w335,w2,w4,w11,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_10 : LevelN true s14_T 5 s14_d_5_10 := levelStep_fast (nl := 50) (nx := s14_x_4) (decHints s14_P 10 [8037324054890243768,27524]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := (s14_d_5_0 ++ (s14_d_5_1 ++ (s14_d_5_2 ++ (s14_d_5_3 ++ (s14_d_5_4 ++ (s14_d_5_5 ++ (s14_d_5_6 ++ (s14_d_5_7 ++ (s14_d_5_8 ++ (s14_d_5_9 ++ s14_d_5_10))))))))))
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append s14_l_5_0 (LevelN_append s14_l_5_1 (LevelN_append s14_l_5_2 (LevelN_append s14_l_5_3 (LevelN_append s14_l_5_4 (LevelN_append s14_l_5_5 (LevelN_append s14_l_5_6 (LevelN_append s14_l_5_7 (LevelN_append s14_l_5_8 (LevelN_append s14_l_5_9 s14_l_5_10))))))))))
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 414 = s14_d_5.length := by decide +kernel
def s14_d_6_0 : List (List Nat) := [[w6,w2,w0,w3,w1],[w47,w2,w4,w0,w17,w3,w1],[w47,w2,w4,w0,w3,w1,w10],[w8,w47,w2,w4,w0,w3,w1],[w18,w47,w2,w4,w0,w3,w1],[w66,w2,w4,w0,w17,w3,w1],[w66,w2,w4,w0,w3,w1,w10],[w8,w66,w2,w4,w0,w3,w1],[w18,w66,w2,w4,w0,w3,w1],[w324,w2,w4,w0,w3,w1],[w26,w188,w2,w4,w0,w1],[w2,w4,w9,w0,w3,w239],[w2,w4,w387,w0,w3,w1],[w322,w2,w4,w0,w3,w1],[w14,w189,w2,w4,w0,w3],[w7,w5,w4,w0,w3,w43,w1],[w31,w7,w5,w4,w0,w3,w1],[w7,w5,w4,w0,w3,w1,w28],[w23,w7,w5,w4,w0,w3,w1],[w7,w5,w4,w0,w17,w3,w1],[w7,w5,w4,w0,w3,w1,w10],[w8,w7,w5,w4,w0,w3,w1],[w18,w7,w5,w4,w0,w3,w1],[w15,w7,w4,w0,w17,w3,w1],[w15,w7,w4,w0,w3,w1,w10],[w8,w15,w7,w4,w0,w3,w1],[w18,w15,w7,w4,w0,w3,w1],[w35,w7,w2,w4,w0,w3,w1],[w7,w22,w2,w4,w0,w1,w10],[w7,w4,w105,w0,w3,w1],[w14,w7,w4,w0,w3,w95,w1],[w7,w2,w4,w24,w0,w3,w1],[w8,w25,w7,w2,w4,w0,w1],[w7,w4,w24,w0,w3,w1],[w25,w7,w16,w0,w3,w1],[w60,w25,w7,w0,w3,w1],[w14,w25,w7,w4,w0,w3,w1],[w8,w25,w7,w4,w0,w1],[w40,w7,w2,w4,w0,w3,w1],[w40,w7,w4,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelN true s14_T 6 s14_d_6_0 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 395 [7745465528364347361,17505493310682231004,2312546749655126293,17510153952288769712,145314962457825681,3719411317722927381,2441007201991749973,2162291742037118981,16153905990072356867,3955288713496690779,17560067330294224227,7867640216835968385,946968768730468941,1851570237854130829,15407853333980862393,17348456264581720341,10489360657833075105,10440042750465095183,13332064204926064913,8867052829342793239,17397789491593945723,12840008026573832897,13670694543229800829,14101810458683333021,6150856590789230837,2268509493396185617,2454955433696276765,18148335584741389537,12790490896434938125,1950356012619981089,1576814581267960156,12747326025769213703,8611155726839182311,9913973649953626504,2516043798614094562,46]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := [[w7,w21,w16,w0,w3,w1],[w7,w21,w56,w0,w3,w1],[w7,w21,w4,w12,w0,w3,w1],[w7,w2,w4,w27,w0,w3,w1],[w7,w89,w4,w0,w3,w1],[w7,w4,w0,w131,w1],[w55,w7,w4,w12,w0,w3,w1],[w114,w7,w2,w0,w3,w1],[w7,w2,w0,w3,w1,w135],[w7,w2,w16,w9,w3,w1],[w7,w2,w16,w0,w17,w3,w1],[w7,w2,w16,w0,w3,w1,w10],[w8,w7,w2,w16,w0,w3,w1],[w18,w7,w2,w16,w0,w3,w1],[w7,w2,w0,w3,w1,w82],[w7,w2,w0,w128,w3,w1],[w29,w7,w4,w0,w3,w1],[w7,w2,w4,w12,w9,w3,w1],[w7,w2,w4,w12,w0,w1,w10],[w8,w26,w7,w2,w4,w0,w1],[w7,w2,w4,w9,w0,w3,w10],[w7,w48,w4,w0,w3,w1],[w14,w18,w7,w2,w4,w0,w3],[w36,w7,w4,w0,w3,w1],[w32,w7,w2,w4,w0,w3,w1],[w7,w33,w4,w0,w3,w1],[w7,w2,w4,w11,w0,w3,w1],[w7,w2,w4,w11,w3,w1],[w7,w147,w4,w0,w3,w1],[w7,w2,w4,w53,w0,w3,w1],[w7,w2,w4,w78,w0,w3,w1],[w2,w76,w4,w0,w17,w3,w1],[w2,w76,w4,w0,w3,w1,w10],[w8,w2,w76,w4,w0,w3,w1],[w18,w2,w76,w4,w0,w3,w1],[w289,w2,w4,w0,w3,w1],[w19,w2,w207,w0,w3,w1],[w19,w2,w0,w3,w1,w237],[w2,w4,w57,w0,w3,w1],[w288,w2,w4,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelN true s14_T 6 s14_d_6_1 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 605 [16229631292631754209,6778448442946212128,16247716059891317522,17294435062060337856,16070348809822515714,3325311406522311440,11016154475535694715,16696218337350377790,16222255789874044449,1014404004954650483,3538663631761535223,16241688837004972382,2454874292388508208,1006486492539658467,3324708973065735745,13337437447926787599,1783161436381450675,12837527797684968219,3895070717319982104,1015105543454407443,2513956879549292771,2369753389897670963,1043521259164278814,16652919448445220130,1294279118711550385,12701015097127144944,3539795178549206791,1036017770477784578,7039433770295173717,1248892750196172315,8222202931526247714,18424808067684164110,657504570424223235,2481295440000073796,15643559415367736094,1589683744193231290,17599841911683084530,1036954090221227842,6050137188187731192,16645320119750735798,1593836326935983440,5837106300158301209,7716705988743715873,4053120024076813376,174235227868971824,4481328139392336148,3319153900387774944,1017100007751160035,1300997003965522147,7125575186741334558,1302212291970623823,670823249241815995,72357624126911374,4675620296512774672,4]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_2 : List (List Nat) := [[w13,w5,w4,w0,w3,w43,w1],[w13,w31,w5,w4,w0,w3,w1],[w13,w5,w4,w0,w3,w1,w28],[w13,w23,w5,w4,w0,w3,w1],[w13,w5,w4,w0,w17,w3,w1],[w13,w5,w4,w0,w3,w1,w10],[w8,w13,w5,w4,w0,w3,w1],[w18,w13,w5,w4,w0,w3,w1],[w13,w4,w24,w0,w3,w1],[w25,w19,w13,w0,w3,w1],[w14,w25,w13,w4,w0,w3,w1],[w8,w25,w13,w4,w0,w1],[w13,w40,w4,w0,w3,w1],[w19,w13,w21,w0,w3,w1],[w13,w21,w4,w12,w0,w3,w1],[w19,w13,w2,w9,w3,w1],[w19,w13,w2,w0,w17,w3,w1],[w19,w13,w2,w0,w3,w1,w10],[w8,w19,w13,w2,w0,w3,w1],[w18,w19,w13,w2,w0,w3,w1],[w2,w4,w0,w214,w3,w1],[w29,w13,w4,w0,w3,w1],[w13,w2,w4,w12,w9,w3,w1],[w13,w2,w4,w12,w0,w1,w10],[w180,w2,w4,w0,w3,w1],[w8,w26,w13,w2,w4,w0,w1],[w2,w4,w0,w126,w3,w1],[w13,w2,w4,w9,w0,w3,w10],[w178,w2,w4,w0,w3,w1],[w13,w48,w4,w0,w3,w1],[w14,w18,w13,w2,w4,w0,w3],[w2,w4,w0,w3,w228,w1],[w36,w13,w4,w0,w3,w1],[w32,w13,w2,w4,w0,w3,w1],[w2,w149,w4,w0,w3,w1],[w13,w33,w4,w0,w3,w1],[w13,w2,w4,w11,w0,w3,w1],[w13,w2,w4,w11,w3,w1],[w13,w147,w4,w0,w3,w1],[w13,w2,w4,w53,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_2 : LevelN true s14_T 6 s14_d_6_2 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 509 [8013859112139607355,8859057355764174116,15228633086690440114,15814244797570035422,1953317539136385755,12626947583420080657,1266626128990662937,1941525813726863650,9312102183068921659,8656967071003960248,2918931689971803895,1310004516465228603,1419683650175045138,3522428647144325665,17852868027132062450,2040091234791460378,16073859286527553969,3708427660204162704,2118652794540071703,1225264087398294045,8187789451133333520,6134481289458689294,8984429953241865243,14624314001882763107,3602923560462138959,12818350567583331131,2536146387237591795,4228652322595388238,12618558682467339811,16499869539197955886,4900498177965166851,6153881875823788048,13268279761522313928,2588075527721324977,4555286428252917518,1206713522513252406,1949530928045183521,2385524890046165282,4289813842294466049,2342772439909406822,6153862187020452098,4612816593204727496,1953261389457614373,17994616310783975647,7453282734206688131,10133344952376067718,9807703155733971012,2441044895347041851,1004779591653949874,3746113722260474]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_3 : List (List Nat) := [[w13,w2,w4,w78,w0,w3,w1],[w6,w5,w2,w0,w3,w1],[w317,w5,w2,w4,w0,w3,w1],[w5,w2,w4,w0,w3,w1,w432],[w318,w5,w2,w4,w0,w3,w1],[w47,w2,w4,w0,w3,w43,w1],[w31,w47,w2,w4,w0,w3,w1],[w47,w2,w4,w0,w3,w1,w28],[w23,w47,w2,w4,w0,w3,w1],[w5,w2,w37,w0,w3,w43,w1],[w31,w5,w2,w37,w0,w3,w1],[w5,w2,w37,w0,w3,w1,w28],[w23,w5,w2,w37,w0,w3,w1],[w5,w2,w37,w12,w0,w3,w1],[w26,w5,w2,w37,w0,w3,w1],[w5,w2,w37,w9,w0,w3,w1],[w14,w5,w2,w37,w0,w3,w1],[w5,w2,w37,w0,w17,w3,w1],[w5,w2,w37,w0,w3,w1,w10],[w8,w5,w2,w37,w0,w3,w1],[w18,w5,w2,w37,w0,w3,w1],[w5,w2,w52,w4,w0,w3,w1],[w5,w2,w4,w0,w3,w1,w49],[w5,w2,w51,w4,w0,w3,w1],[w6,w2,w4,w0,w3,w43,w1],[w6,w31,w2,w4,w0,w3,w1],[w6,w2,w4,w0,w3,w1,w28],[w6,w23,w2,w4,w0,w3,w1],[w6,w5,w2,w0,w3,w130,w1],[w6,w5,w2,w52,w0,w3,w1],[w6,w5,w2,w0,w3,w1,w49],[w6,w5,w2,w51,w0,w3,w1],[w6,w50,w2,w0,w3,w1],[w6,w5,w2,w0,w3,w43,w1],[w6,w2,w0,w3,w43,w1],[w63,w6,w2,w0,w3,w1],[w6,w31,w5,w2,w0,w3,w1],[w6,w31,w2,w0,w3,w1],[w6,w73,w2,w0,w3,w1],[w6,w5,w2,w0,w3,w1,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_3 : LevelN true s14_T 6 s14_d_6_3 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 396 [2670953098117844465,17677462751964902161,1679913111717606754,1320119977250199120,17736916215767984978,13210583223421061901,5473603449207083763,8336542737078875583,3979829367851283801,1953308294007625314,2696515829259145746,10500520485758154603,4285128288004257903,1658609353419812667,2493850796820596927,17375460361415775120,1299498753615794859,1174033848289258713,1808504213605384601,18140245935332991497,6438862598607572427,8054399168761239019,6439513444301628701,8040591448212444651,6141532320997051902,13786977905389035375,13785245734825680735,8028737042461842643,1373850558433794332,7718313598557532367,4391261913245725391,1006190369717309823,13212706667365512557,13184603131097583094,2879296816578379119,1007628598950613215,15050810006598377363,1965805714083525053,12442415731349351275,120542565]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_4 : List (List Nat) := [[w6,w2,w0,w3,w1,w28],[w59,w6,w2,w0,w3,w1],[w6,w23,w5,w2,w0,w3,w1],[w6,w23,w2,w0,w3,w1],[w6,w5,w2,w12,w0,w3,w1],[w26,w6,w5,w2,w0,w3,w1],[w6,w5,w2,w9,w0,w3,w1],[w14,w6,w5,w2,w0,w3,w1],[w6,w5,w2,w0,w17,w3,w1],[w6,w5,w2,w0,w3,w1,w10],[w8,w6,w5,w2,w0,w3,w1],[w18,w6,w5,w2,w0,w3,w1],[w6,w2,w4,w0,w17,w3,w1],[w6,w2,w4,w0,w3,w1,w10],[w8,w6,w2,w4,w0,w3,w1],[w18,w6,w2,w4,w0,w3,w1],[w6,w2,w0,w3,w130,w1],[w6,w2,w52,w0,w3,w1],[w6,w2,w0,w3,w1,w49],[w6,w2,w51,w0,w3,w1],[w6,w22,w2,w0,w3,w1],[w25,w6,w2,w0,w3,w1],[w6,w21,w2,w0,w3,w1],[w30,w6,w2,w0,w3,w1],[w6,w2,w12,w0,w3,w1],[w26,w6,w2,w0,w3,w1],[w6,w2,w9,w0,w3,w1],[w14,w6,w2,w0,w3,w1],[w6,w2,w0,w17,w3,w1],[w6,w2,w0,w3,w1,w10],[w8,w6,w2,w0,w3,w1],[w18,w6,w2,w0,w3,w1],[w29,w5,w4,w0,w3,w1],[w116,w5,w2,w0,w3,w1],[w35,w5,w2,w4,w0,w3,w1],[w35,w5,w2,w4,w3,w1],[w31,w5,w2,w4,w0,w3,w1],[w5,w2,w4,w0,w3,w1,w240],[w120,w5,w2,w4,w0,w3,w1],[w50,w2,w4,w0,w43,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_4 : LevelN true s14_T 6 s14_d_6_4 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 672 [1035460204545032415,9003561067390431537,17677221235780755307,14946157820495000951,16203842565469253464,15625554129127667928,3544641705240157176,16203788310885334803,6187398313225811642,16203763764793234607,17352337415361514750,5859487752690553143,5845406178092119735,3827743983169683793,17666723483621609749,17577794614699831053,16074997397154261767,17461616217058260464,2474367290453643252,1297117064675782879,14956895342794170112,144401170907022142,7740305333513361809,1007663784017146593,7714128216778042319,3323358415850746083,4481329019853205727,3692984655091858047,17501853880432263647,16104905187894227911,16113912387172440321,16127423250143525633,14407263060386823681,2176894243777220081,3679986382022294143,16505150648597090783,2386332834094510896,1287766594540346869,14938689683350214644,2158738377687767027,9303863645795587441,7740373289860486113,1031572070092837343,10950642479335887073,1217398657963701941,2158661359965113905,3705173740928069569,152542256989863551,6855074512693848883,16387280820260779826,3942535746224125616,3328553961889068723,7775450501520495893,17357741523179003755,2178090613899916040,8644012906967604725,15140528786792984719,17517020264388398899,4503341335150002973,17358763970327032287,5773041562061583133,7740305334050095055,12975397549509096079,17396022959614683990,16091916867449070109,12928545366184736561,13245621636383599414,17658985378598739734,7772302536280584965,18266424295535206251,13564668483423142173,1638239200102381238,13899995827061608725,11681758067540631037,1166731615211532687,15788484436609544529,2671149105627923792,22636105460560865,17821026579989414367,13839016669732453389,14222152236269457638,4045925587955571,206055018182221858,2158549254058230239,19268]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_5 : List (List Nat) := [[w23,w50,w2,w4,w0,w3,w1],[w50,w5,w2,w4,w0,w1,w10],[w8,w50,w5,w2,w4,w0,w1],[w29,w2,w4,w0,w3,w1],[w116,w2,w0,w3,w1],[w35,w2,w4,w0,w3,w1],[w2,w4,w0,w3,w43,w1,w28],[w59,w2,w4,w0,w3,w43,w1],[w5,w2,w4,w12,w0,w43,w1],[w5,w2,w4,w0,w3,w161,w1],[w164,w5,w2,w4,w0,w3,w1],[w5,w75,w4,w0,w3,w1],[w5,w2,w210,w0,w3,w1],[w5,w2,w4,w24,w0,w3,w1],[w5,w2,w4,w24,w3,w1],[w5,w2,w4,w0,w3,w1,w234],[w5,w2,w4,w0,w3,w230,w1],[w63,w31,w2,w4,w0,w1],[w63,w2,w4,w0,w3,w1,w28],[w8,w63,w5,w2,w4,w0,w1],[w184,w5,w2,w4,w0,w3,w1],[w5,w2,w4,w0,w3,w1,w134],[w137,w5,w2,w4,w0,w3,w1],[w5,w195,w2,w4,w0,w3,w1],[w31,w73,w2,w4,w0,w3,w1],[w31,w23,w2,w4,w0,w3,w1],[w31,w5,w2,w4,w12,w0,w1],[w26,w31,w5,w2,w4,w0,w1],[w25,w31,w2,w4,w0,w1],[w26,w31,w2,w4,w0,w1],[w38,w5,w4,w0,w3,w1],[w100,w5,w2,w0,w3,w1],[w40,w5,w2,w4,w0,w3,w1],[w40,w5,w2,w4,w3,w1],[w185,w5,w2,w4,w0,w3,w1],[w23,w5,w2,w4,w0,w3,w1],[w73,w2,w4,w0,w3,w1,w28],[w73,w2,w4,w0,w3,w28],[w38,w2,w4,w0,w3,w1],[w100,w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_5 : LevelN true s14_T 6 s14_d_6_5 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 381 [17583211770459537887,17883628025446612056,8305164748261900408,6302189823692013391,1245773109761663195,2157752354278023700,16085485746379093124,2667627205271878465,2323902002385199567,1032184413011586294,5427705139833357676,12989856947603650959,4256779145624805188,16562921462719316943,6072278244472123827,2158549535435109701,1004900868481152517,17955585956012950125,18054738431015863325,6864965636856870517,4252838380804988743,1006316964273968591,12682775495522711453,6878157114980241748,7345946933919350823,4980402865011236343,8371724655208432818,384230183246090463,14360398028670128,5454392623698686226,1239402570847507726,1235597032322626629,2702868407993372691,326601469319454945,3398017918087647012,9432073766232352039,63629135444254197,1217304212554383377,129484655358]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_6 : List (List Nat) := [[w40,w2,w4,w0,w3,w1],[w23,w2,w4,w0,w3,w1,w28],[w5,w2,w4,w9,w0,w3,w28],[w14,w5,w2,w4,w0,w3,w28],[w5,w2,w4,w0,w158,w3,w1],[w5,w2,w4,w0,w3,w1,w28],[w21,w2,w4,w0,w3,w28],[w2,w4,w9,w0,w3,w28],[w5,w48,w4,w0,w3,w1],[w5,w2,w104,w0,w3,w1],[w5,w2,w4,w27,w0,w3,w1],[w5,w2,w4,w27,w3,w1],[w5,w2,w4,w0,w226,w3,w1],[w59,w23,w2,w4,w0,w3,w1],[w59,w23,w2,w4,w0,w3],[w48,w2,w4,w0,w3,w1],[w2,w104,w0,w3,w1],[w2,w4,w27,w0,w3,w1],[w23,w5,w2,w4,w0,w34,w1],[w5,w2,w4,w0,w34,w1],[w23,w41,w5,w2,w4,w0,w1],[w41,w5,w2,w4,w0,w3,w1],[w41,w5,w2,w4,w0,w1],[w23,w5,w2,w4,w9,w0,w3],[w14,w23,w5,w2,w4,w0,w3],[w41,w2,w4,w0,w1],[w30,w23,w2,w4,w0,w3],[w14,w23,w2,w4,w0,w3],[w5,w2,w4,w0,w3,w1,w96],[w119,w5,w2,w4,w0,w3,w1],[w5,w22,w2,w4,w0,w1,w10],[w8,w5,w22,w2,w4,w0,w1],[w5,w2,w4,w0,w3,w1,w133],[w5,w2,w4,w0,w3,w109,w1],[w8,w25,w5,w2,w4,w0,w1],[w118,w5,w2,w4,w0,w3,w1],[w5,w2,w4,w0,w108,w3,w1],[w5,w2,w16,w4,w9,w3,w1],[w5,w2,w4,w0,w3,w1,w82],[w176,w5,w2,w4,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_6 : LevelN true s14_T 6 s14_d_6_6 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 413 [6134551679990825232,6160749352103042850,17809061830619092261,3413873781734627196,6129645445816788310,16145406865502036982,5766889524817880368,4472658155516548352,14203772704157605360,2157241987632280033,1988323515463061973,12804214570876932320,2158631959198135643,17658141210492924533,18253616154923758877,1234305217766481907,792090240472145410,2189332251620223456,16203714169401113056,5408245561696403241,16203876665897395391,18037443319259448266,3095032250777134365,7052534709883224751,4617911396035855539,6863556219122807360,1004551601462949371,18388443423364136846,16088815339504333581,1221335297241251632,16504941869212314159,16347517781192859392,1094620682150445809,6724401257128780318,3261169227627479589,22590642667446829,157940387424523533,4343191808367261504,16097377824276484161,5559431915091543569,17799666019959353605,4652532816348152093,2391980407850606071,6205379765886686091,1297602075229622611,2]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_7 : List (List Nat) := [[w5,w2,w4,w0,w3,w1,w235],[w5,w2,w4,w0,w3,w227,w1],[w175,w5,w2,w4,w0,w3,w1],[w5,w2,w4,w0,w128,w3,w1],[w5,w4,w12,w0,w127,w3,w1],[w29,w5,w4,w12,w0,w3,w1],[w5,w2,w4,w125,w0,w3,w1],[w5,w2,w4,w0,w3,w1,w136],[w138,w5,w2,w4,w0,w3,w1],[w65,w5,w2,w4,w0,w3,w1],[w5,w2,w4,w12,w9,w3,w1],[w5,w2,w4,w12,w0,w1,w10],[w8,w5,w2,w4,w12,w0,w1],[w5,w2,w92,w0,w3,w1],[w5,w2,w4,w0,w3,w1,w162],[w5,w2,w4,w0,w3,w69,w1],[w8,w26,w5,w2,w4,w0,w1],[w2,w4,w9,w79,w0,w3,w1],[w5,w4,w9,w0,w225,w3,w1],[w38,w5,w4,w9,w0,w3,w1],[w5,w2,w9,w0,w93,w3,w1],[w39,w5,w2,w9,w0,w3,w1],[w39,w5,w2,w0,w3,w1],[w14,w5,w2,w4,w9,w3,w1],[w64,w5,w2,w4,w0,w3,w1],[w5,w2,w4,w9,w0,w3,w10],[w18,w5,w2,w4,w9,w0,w3],[w14,w89,w2,w4,w0,w3,w1],[w14,w5,w148,w4,w0,w3,w1],[w14,w5,w48,w4,w0,w3,w1],[w5,w2,w4,w0,w107,w3,w1],[w14,w5,w2,w4,w0,w3,w10],[w14,w18,w5,w2,w4,w0,w3],[w5,w2,w4,w0,w3,w70,w1],[w2,w4,w0,w17,w3,w70,w1],[w2,w4,w0,w3,w70,w1],[w83,w2,w4,w0,w17,w3,w1],[w83,w2,w4,w0,w3,w1],[w32,w5,w2,w4,w0,w3,w1],[w8,w5,w2,w4,w0,w17,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_7 : LevelN true s14_T 6 s14_d_6_7 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 343 [2699377952180667410,9664144336581967936,17367341279626523397,1175772101267734813,12758416673390686613,3467807307433513220,6860123492789132786,17844983510460530753,17694561700730577437,4559654891332806173,4932534032218162685,17867489591546420551,145665731168568324,1612884565812068419,2527422197880905778,7052393363533565710,7001182177565053549,4474767009855497201,1235783025595978035,4620693832596173331,17503508267540620096,7052527035037553181,10307791896645339578,802168204242846254,9016733604120629251,2158420842184377660,13812555388284961543,16115271720380599798,2387192591856564992,2157822374093783297,1247745716757986583,13958097813138374901,2670652555063327948,42206694923645407]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_8 : List (List Nat) := [[w8,w5,w2,w4,w0,w3,w1],[w5,w2,w4,w0,w17,w1,w10],[w42,w2,w4,w0,w3,w1],[w46,w5,w2,w4,w0,w3,w1],[w46,w2,w4,w0,w3,w1],[w5,w33,w4,w0,w3,w1],[w5,w2,w151,w0,w3,w1],[w5,w2,w4,w11,w0,w3,w1],[w5,w2,w4,w11,w3,w1],[w5,w122,w2,w4,w0,w3,w1],[w5,w2,w4,w53,w0,w3,w1],[w5,w2,w4,w0,w17,w3,w1],[w8,w18,w5,w2,w4,w0,w1],[w5,w146,w2,w4,w0,w3,w1],[w5,w2,w4,w78,w0,w3,w1],[w2,w44,w4,w0,w17,w3,w1],[w2,w44,w4,w0,w3,w1,w10],[w8,w2,w44,w4,w0,w3,w1],[w18,w2,w44,w4,w0,w3,w1],[w2,w44,w0,w17,w3,w1],[w2,w44,w0,w3,w1,w10],[w8,w2,w44,w0,w3,w1],[w18,w2,w44,w0,w3,w1],[w36,w4,w0,w54,w17,w3,w1],[w36,w4,w0,w54,w3,w1],[w168,w2,w4,w0,w17,w3,w1],[w168,w2,w4,w0,w3,w1],[w33,w4,w0,w54,w3,w1],[w2,w4,w11,w54,w3,w1],[w2,w4,w0,w406,w3,w1],[w2,w91,w4,w0,w17,w3,w1],[w2,w91,w4,w0,w3,w1,w10],[w8,w2,w91,w4,w0,w3,w1],[w18,w2,w91,w4,w0,w3,w1],[w25,w2,w4,w0,w217,w1],[w21,w2,w4,w0,w3,w236],[w30,w2,w4,w0,w220,w3],[w273,w2,w0,w3,w1],[w20,w35,w2,w4,w3,w1],[w20,w2,w4,w0,w3,w1,w96]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_8 : LevelN true s14_T 6 s14_d_6_8 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 551 [2536053411029336128,1018347153089757343,1968636125124251925,5420523137406921755,17633439230249925727,1617319062403833797,16478926201217474337,10012415803284744438,17632826053823022584,5406322861139539485,12997137083885572910,5995717445556650113,306295448324387043,6283048563700211714,7525423849325822208,13272635785669041934,12750816721012003556,114593268420777327,8660219289825835375,2422009784242418143,17438596493230461660,10315478314884669496,1159988182156058884,16109817389760231705,144424773886360177,17359882447402768785,13337721168101095197,13381259373750813167,1734200924364021385,10264230779114064153,11051414300655368248,10141183366876836737,1950370366447467704,14606238476639770907,51542873889554912,12329673766588959944,9376500311423480287,229703513956957214,4340493932694733072,9860382860601986796,16092487644520732294,2159659768361799809,289427215069120743,9331741036775061568,2452262981969912097,1945989462535241744,1171834889457827857,1228925466917601793,2171016839020569056,11389656105333564723,5841184469651695075,17294737378927131756,342045]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_9 : List (List Nat) := [[w20,w119,w2,w4,w0,w3,w1],[w20,w22,w2,w4,w0,w1,w10],[w8,w20,w22,w2,w4,w0,w1],[w20,w2,w4,w24,w3,w1],[w20,w2,w4,w0,w3,w1,w133],[w20,w2,w4,w0,w3,w109,w1],[w8,w25,w20,w2,w4,w0,w1],[w20,w40,w2,w4,w3,w1],[w20,w118,w2,w4,w0,w3,w1],[w20,w2,w4,w27,w3,w1],[w20,w2,w4,w0,w108,w3,w1],[w2,w4,w0,w17,w3,w129,w1],[w2,w4,w0,w3,w129,w1],[w20,w4,w0,w17,w3,w94,w1],[w36,w20,w4,w0,w17,w3,w1],[w36,w20,w4,w0,w3,w1],[w8,w20,w2,w4,w0,w17,w1],[w20,w2,w4,w0,w17,w1,w10],[w2,w4,w0,w156,w3,w1],[w20,w33,w4,w0,w3,w1],[w20,w2,w4,w11,w3,w1],[w8,w18,w20,w2,w4,w0,w1],[w88,w2,w4,w0,w17,w3,w1],[w88,w2,w4,w0,w3,w1,w10],[w8,w88,w2,w4,w0,w3,w1],[w18,w88,w2,w4,w0,w3,w1],[w26,w2,w204,w4,w0,w1],[w2,w4,w9,w0,w3,w163],[w14,w2,w205,w4,w0,w3],[w29,w15,w4,w12,w0,w3,w1],[w29,w15,w4,w0,w3,w1],[w15,w2,w4,w125,w0,w3,w1],[w65,w15,w2,w4,w0,w3,w1],[w15,w2,w4,w12,w9,w3,w1],[w15,w2,w4,w12,w0,w1,w10],[w8,w15,w2,w4,w12,w0,w1],[w15,w75,w4,w0,w3,w1],[w15,w2,w4,w0,w3,w69,w1],[w8,w26,w15,w2,w4,w0,w1],[w2,w4,w9,w27,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_9 : LevelN true s14_T 6 s14_d_6_9 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 403 [16087984055582203909,3021986835732874369,13061580470596865624,4176180302548152801,5779949967695163468,2370447262833722561,1949592462972978449,13068245112178214939,6377624082954968843,81647604522492127,17978896593515119361,5828221018646218781,3337256053342560752,770592435700096972,9358228443002434080,2157787824801918728,2158802612222468056,5496676282315854072,2315422031367119137,12805529127139299840,4922440165240361089,1870798920150335717,17370470899131891848,1265539129188227357,4842092938774296832,8078347332166455568,6994093729759632414,21673635006766862,9645045527416834,12817767193812939076,2159147893860991457,1297054349420257129,11460588066043836063,18055457954952642631,16125452857482279138,18863889520899729,14107182371912097268,17357366993859241043,18894016017723545,9260816910031348]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_10 : List (List Nat) := [[w38,w15,w4,w9,w0,w3,w1],[w38,w15,w4,w0,w3,w1],[w15,w2,w9,w0,w93,w3,w1],[w39,w15,w2,w9,w0,w3,w1],[w64,w15,w2,w4,w0,w3,w1],[w15,w2,w4,w9,w0,w3,w10],[w18,w15,w2,w4,w9,w0,w3],[w15,w48,w4,w0,w3,w1],[w15,w2,w4,w0,w107,w3,w1],[w14,w18,w15,w2,w4,w0,w3],[w2,w4,w0,w17,w3,w160,w1],[w2,w4,w0,w3,w160,w1],[w32,w15,w2,w4,w0,w3,w1],[w2,w102,w4,w0,w3,w1],[w15,w33,w4,w0,w3,w1],[w15,w2,w4,w11,w0,w3,w1],[w15,w2,w4,w11,w3,w1],[w15,w2,w4,w53,w0,w3,w1],[w15,w2,w4,w78,w0,w3,w1],[w179,w21,w4,w0,w3,w1],[w35,w329,w2,w4,w0,w3,w1],[w35,w2,w348,w4,w0,w3,w1],[w35,w21,w2,w4,w0,w3,w1],[w35,w2,w16,w4,w0,w3,w1],[w35,w2,w77,w4,w0,w3,w1],[w35,w2,w4,w9,w0,w3,w1],[w35,w2,w4,w0,w1,w10],[w8,w35,w2,w4,w0,w1],[w36,w2,w4,w0,w3,w1],[w300,w2,w4,w0,w3,w1],[w21,w2,w4,w0,w3,w96],[w2,w4,w9,w0,w3,w96],[w2,w4,w212,w0,w3,w1],[w2,w4,w386,w0,w3,w1],[w40,w22,w2,w4,w0,w3,w1],[w22,w2,w16,w4,w9,w3,w1],[w62,w22,w2,w16,w4,w3,w1],[w22,w2,w16,w4,w0,w1,w10],[w2,w345,w4,w0,w3,w1],[w19,w22,w2,w4,w9,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_10 : LevelN true s14_T 6 s14_d_6_10 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 424 [3034859003062575665,14596693188389495227,1808390205705709096,4336705002705918623,340581088281956416,3605615972331429360,1288045002798898956,37614151295652177,14608192984182169652,23081987775463692,16073435108327588097,10024873136979314337,576601868053113886,16076945900240375842,16264293654315435169,1392545856133022720,13292970171140715776,1011201679374581993,1098882709344224437,19140885247630982,16073384529124548372,1057239108056828577,14134690374532231456,1612572070554637569,5724706253773594429,4484527517140451778,11481348770573978783,6773430552639967234,16290946274731338530,4614014647192083970,8554475430089440,7068541801392709124,5323288166321479438,14330557858315587905,981503408382936003,2452176848380026625,3635468204343615744,15333158]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_11 : List (List Nat) := [[w19,w22,w2,w4,w0,w1,w10],[w142,w22,w2,w4,w0,w3,w1],[w2,w4,w0,w402,w3,w1],[w39,w22,w2,w0,w3,w1],[w22,w2,w4,w9,w0,w10],[w2,w349,w4,w0,w3,w1],[w14,w2,w150,w0,w3,w1],[w2,w4,w105,w0,w3,w1,w434],[w248,w2,w4,w105,w0,w3,w1],[w14,w2,w4,w105,w0,w3,w1],[w2,w4,w0,w3,w231,w71],[w2,w4,w0,w3,w425,w1],[w2,w4,w0,w3,w232,w1],[w254,w2,w4,w0,w3,w1],[w50,w2,w4,w24,w0,w3,w1],[w29,w2,w4,w24,w0,w3,w1],[w30,w2,w4,w24,w0,w3,w1],[w2,w356,w4,w24,w0,w3,w1],[w282,w2,w4,w24,w0,w3,w1],[w2,w16,w4,w24,w0,w3,w1],[w2,w16,w4,w24,w3,w1],[w19,w2,w4,w24,w3,w1],[w60,w2,w4,w24,w0,w3,w1],[w2,w4,w24,w0,w3,w1,w241],[w247,w2,w4,w24,w0,w3,w1],[w14,w2,w4,w24,w0,w3,w1],[w8,w2,w4,w24,w0,w1],[w30,w2,w4,w0,w3,w109],[w258,w2,w4,w0,w3,w1],[w25,w2,w4,w27,w0,w3,w1],[w25,w2,w4,w0,w108,w1],[w25,w114,w2,w4,w0,w1],[w8,w25,w2,w16,w4,w0,w1],[w171,w2,w4,w0,w3,w1],[w8,w25,w19,w2,w4,w0,w1],[w25,w2,w4,w154,w0,w3,w1],[w2,w4,w0,w3,w418,w1],[w139,w2,w4,w0,w3,w1],[w191,w21,w4,w0,w3,w1],[w67,w2,w378,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_11 : LevelN true s14_T 6 s14_d_6_11 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 429 [16082463183789621308,2169574078407396257,1433306943932537668,18275400708744218084,1306340789672010985,3350924713481093856,1027070587165360355,16150543802476717088,16198828843197432336,10096927436946149907,11403115498319254496,1362372148280230160,1275045615161737442,17680487084860968732,266239512252066589,1420675534974297541,6636963743728878107,8362611941092495964,2370070000639861169,1953219889654875163,12745667795801291554,1016568807985266915,410354486135692859,1950723203738817026,15277414665224602116,18239365472586047970,12817026768848224410,16463785783243513332,207751623934476806,2157472905554699492,16520243431809807499,1004778874223005185,103889619883397492,4963257126116782144,5701013970058544162,11177364392553166067,3617300239103418171,16166897989997474271,2387490409959002643,16183982121031696947,7052275659834067,2194063489895534817,511394129506]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_12 : List (List Nat) := [[w115,w67,w2,w0,w3,w1],[w115,w2,w0,w3,w1],[w194,w67,w2,w4,w0,w3,w1],[w186,w67,w2,w4,w0,w3,w1],[w67,w2,w4,w9,w0,w3,w1],[w2,w4,w9,w0,w3,w238],[w2,w4,w385,w0,w3,w1],[w2,w4,w0,w396,w3,w1],[w311,w2,w4,w0,w3,w1],[w21,w2,w4,w27,w0,w3,w1],[w40,w330,w2,w4,w0,w3,w1],[w40,w2,w347,w4,w0,w3,w1],[w40,w2,w16,w4,w0,w3,w1],[w40,w2,w56,w4,w0,w3,w1],[w40,w2,w4,w12,w0,w3,w1],[w144,w4,w0,w3,w1],[w21,w2,w4,w0,w3,w135],[w2,w346,w4,w0,w3,w1],[w143,w21,w2,w4,w0,w3,w1],[w21,w2,w4,w0,w3,w82],[w2,w4,w0,w224,w3,w1],[w2,w350,w4,w0,w3,w1],[w21,w2,w4,w0,w3,w80],[w304,w2,w4,w0,w3,w1],[w2,w343,w4,w0,w3,w1],[w2,w4,w0,w3,w429,w1],[w2,w4,w0,w3,w415,w1],[w26,w2,w4,w79,w0,w3,w1],[w285,w2,w4,w0,w3,w1],[w2,w4,w0,w159,w1,w81],[w2,w4,w388,w0,w3,w1],[w2,w79,w0,w409,w3,w1],[w113,w2,w79,w0,w3,w1],[w113,w2,w0,w3,w1],[w2,w4,w79,w0,w3,w233,w1],[w166,w2,w4,w79,w0,w3,w1],[w267,w2,w4,w0,w3,w1],[w73,w2,w4,w27,w0,w3,w1],[w38,w2,w4,w27,w0,w3,w1],[w2,w358,w4,w27,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_12 : LevelN true s14_T 6 s14_d_6_12 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 441 [15758622257087123687,12673541744434737617,17438342839010811440,13483198961365855005,1026836207572627970,224621429971502919,2189332279177847072,2387222537728764384,4746812845278178272,2918650455880163358,9998340990337294629,2160543377072536322,17874260258791106763,2399865457348238109,2242530828139356302,2173234270470999553,1518420121098454080,9287004076188048883,1013837758259650816,1288080621508100370,1011844000346161682,4630947272570511892,296683641721270302,16290047678984806502,2440966540986834436,85911304419745282,1301544573285306896,6782495199484894722,4764810750275234784,208324798860762660,12949834749397830114,16578288168159044211,873135042197286416,3508270154200277789,292648073130024286,265925542526588446,13970003179247583508,13498696913387386897,1861426832933]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_13 : List (List Nat) := [[w278,w2,w4,w27,w0,w3,w1],[w2,w16,w4,w27,w0,w3,w1],[w2,w16,w4,w27,w3,w1],[w19,w2,w4,w27,w3,w1],[w97,w2,w4,w27,w0,w3,w1],[w2,w4,w27,w0,w3,w430,w1],[w266,w2,w4,w27,w0,w3,w1],[w26,w2,w4,w27,w0,w3,w1],[w167,w2,w4,w0,w3,w1],[w30,w177,w2,w4,w0,w3],[w279,w2,w4,w0,w3,w1],[w30,w2,w4,w152,w0,w3,w1],[w2,w4,w0,w3,w428,w1],[w268,w2,w4,w0,w3,w1],[w30,w2,w92,w0,w3,w1],[w30,w2,w4,w0,w3,w69],[w30,w39,w2,w0,w3,w1],[w30,w2,w4,w0,w159,w1],[w121,w2,w12,w0,w3,w1],[w14,w121,w2,w0,w3,w1],[w332,w89,w2,w4,w0,w3,w1],[w309,w89,w2,w4,w0,w3,w1],[w89,w2,w4,w12,w0,w3,w1],[w2,w4,w0,w131,w1,w71],[w14,w2,w4,w0,w131,w1],[w2,w4,w0,w219,w3,w1],[w313,w2,w4,w0,w3,w1],[w55,w2,w4,w0,w3,w80],[w85,w2,w4,w0,w17,w3,w1],[w85,w2,w4,w0,w3,w1,w10],[w8,w85,w2,w4,w0,w3,w1],[w18,w85,w2,w4,w0,w3,w1],[w323,w2,w4,w0,w3,w1],[w39,w2,w0,w3,w1],[w340,w2,w4,w0,w3,w1],[w321,w2,w4,w0,w3,w1],[w2,w16,w4,w12,w9,w3,w1],[w2,w16,w4,w12,w0,w1,w10],[w8,w26,w2,w16,w4,w0,w1],[w2,w16,w4,w9,w0,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_13 : LevelN true s14_T 6 s14_d_6_13 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 436 [6552772649472628226,16573282776747021743,1969517911863308720,16580954075145569806,16158963970244810514,4954486316369829729,4954486522561814368,1687756885158334800,567835041139334112,8300668811175264290,2387189355097366003,71495889928137696,16455060068852949316,342800246354559249,12246191589642277390,3675748739292664292,145313801243082892,4691362893341401120,6981162044198495028,4675618097489676305,9574427030011950,3333261862371332584,2306093710255329536,1365155974079324162,16153921558801297115,86431656010849857,288386014027579876,3693853356057435712,7351015897065340941,23943313606333696,4904705300796870993,1576421725926645776,2172392031627793678,5828042786117640448,496531755929570821,10018470535251574786,10096500490733404639,14607]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_14 : List (List Nat) := [[w2,w16,w4,w9,w3,w10],[w14,w18,w2,w16,w4,w0,w3],[w32,w2,w16,w4,w0,w3,w1],[w33,w16,w4,w0,w3,w1],[w2,w16,w4,w11,w0,w3,w1],[w2,w16,w4,w11,w3,w1],[w2,w16,w4,w53,w0,w3,w1],[w2,w16,w4,w53,w3,w1],[w2,w16,w4,w78,w0,w3,w1],[w74,w2,w4,w0,w17,w3,w1],[w74,w2,w4,w0,w3,w1,w10],[w8,w74,w2,w4,w0,w3,w1],[w18,w74,w2,w4,w0,w3,w1],[w98,w2,w4,w0,w3,w1],[w123,w2,w4,w0,w3,w1],[w272,w2,w4,w0,w3,w1],[w19,w2,w0,w3,w1,w82],[w19,w2,w56,w9,w3,w1],[w19,w2,w0,w128,w3,w1],[w19,w2,w4,w9,w3,w10],[w2,w4,w0,w3,w414,w1],[w2,w4,w0,w155,w3,w1],[w19,w33,w4,w0,w3,w1],[w19,w2,w4,w11,w3,w1],[w19,w2,w4,w53,w3,w1],[w174,w2,w4,w9,w0,w3,w1],[w202,w2,w4,w0,w3,w1],[w202,w4,w0,w3,w1],[w2,w4,w9,w0,w3,w82],[w2,w4,w58,w0,w3,w1],[w2,w4,w58,w3,w1],[w14,w197,w2,w4,w0,w3,w1],[w255,w2,w4,w0,w3,w1],[w264,w2,w4,w0,w3,w1],[w173,w2,w4,w12,w0,w3,w1],[w26,w201,w2,w4,w0,w3,w1],[w260,w2,w4,w0,w3,w1],[w269,w2,w4,w0,w3,w1],[w2,w361,w12,w0,w3,w1],[w29,w2,w4,w0,w218,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_14 : LevelN true s14_T 6 s14_d_6_14 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 564 [11212571713162128911,16313764682348782048,1983137531369153120,12805532542715561518,8943577859547553377,306330990655500536,12780769073921409028,16150154746499907836,991106516835694369,1247778932647891025,565505291520318969,3755456760208429124,16213329270728953923,16243923324606950913,4612583486760288593,1018342673227178270,6995794550813958369,7764732839784025622,12830328947462061686,2369206890138902051,12817826053138489569,5696596173556573737,9111152980539730427,1565834635987914786,16630700444470713109,1153205318166045618,18089191306647685,9843512407750482788,289426706706121183,4255459377356928576,15345734454948718094,8970098784163131623,1576404133740544373,6363839255102690590,1955188824856419848,2513064727849869568,16074777959915729632,16090852283604219489,2189364252326771649,3882260941635502559,1273963329724739814,2098100410651895061,4621273765476929088,1539720774393598094,16083288721080865057,5971866624861418193,3612869878268171537,8134474970076115936,2162342162374835592,4199925264823]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_15 : List (List Nat) := [[w29,w2,w4,w9,w0,w3,w1],[w29,w2,w4,w0,w1,w10],[w8,w29,w2,w4,w0,w1],[w140,w2,w4,w9,w3,w1],[w112,w2,w4,w0,w3,w1],[w112,w4,w0,w3,w1],[w283,w2,w0,w3,w1],[w32,w2,w4,w0,w3,w1],[w341,w2,w4,w0,w3,w1],[w2,w4,w9,w0,w3,w136],[w339,w2,w4,w0,w3,w1],[w8,w65,w2,w4,w0],[w38,w2,w4,w12,w0,w3,w1],[w39,w2,w12,w0,w3,w1],[w2,w4,w12,w9,w0,w10],[w2,w4,w12,w9,w10],[w253,w2,w4,w0,w3,w1],[w14,w75,w2,w4,w0,w3,w1],[w8,w75,w2,w4,w0,w1],[w14,w2,w92,w0,w3,w1],[w257,w2,w4,w0,w3,w1],[w14,w2,w4,w0,w3,w69],[w26,w48,w2,w4,w0,w3,w1],[w26,w2,w4,w0,w107,w1],[w312,w193,w2,w4,w0,w3,w1],[w2,w208,w4,w9,w3,w1],[w200,w2,w4,w0,w3,w1],[w2,w4,w9,w3,w80],[w200,w2,w4,w0,w3,w80],[w302,w2,w4,w0,w3,w80],[w38,w2,w0,w93,w3,w1],[w38,w39,w2,w0,w3,w1],[w14,w38,w2,w4,w0,w3,w1],[w38,w2,w4,w0,w395,w3,w1],[w14,w39,w2,w0,w3,w1],[w48,w2,w4,w9,w0,w3,w1],[w18,w64,w2,w4,w0],[w141,w2,w4,w3,w1],[w259,w2,w4,w0,w3,w1],[w14,w327,w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_15 : LevelN true s14_T 6 s14_d_6_15 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 553 [1978647999835022722,16069094160402870348,6412192392325235665,12539378019254833631,2163858536494756324,2422431888384843878,14203831918791824654,14755232910766898380,2008779319322418684,207751697078946558,6188088983736615166,288263792085718406,16159219006080680494,9651744026156095317,6034856656200463279,3684262980401609472,4770232171846807835,7052440332463391550,13969959338232101306,4621502604503529912,2368631664449307104,568612499761532402,63633015922680862,6036297104071327795,5305127051752498221,3739129197221712308,17295245479390536515,135896115895484416,3606822610757145055,15122807956411286016,229687089451503174,1009705616966550704,3607982664263414667,3832009499746951203,7928275096901140710,2164035985807237171,846820631696402056,9227087575349355294,940520631726953168,7148938842110814208,16438724669120332258,7125279849980817953,5489636305212710673,1289159815994552350,2175770930130804962,13152061305741643314,17559509597717921281,17908513199476154170,18303159253996834077,16669476175022792964,4351471273191346176,13646811085617937724]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_16 : List (List Nat) := [[w261,w2,w4,w0,w3,w1],[w310,w192,w2,w4,w0,w3,w1],[w2,w4,w0,w3,w94,w110,w1],[w32,w2,w4,w0,w3,w94,w1],[w2,w4,w153,w0,w17,w3,w1],[w2,w4,w45,w0,w17,w3,w1],[w36,w2,w4,w0,w3,w110,w1],[w36,w32,w2,w4,w0,w3,w1],[w8,w36,w2,w4,w0,w1],[w36,w2,w4,w0,w391,w3,w1],[w36,w2,w4,w45,w0,w3,w1],[w2,w4,w45,w0,w3,w1],[w36,w2,w4,w0,w1,w10],[w198,w2,w4,w0,w17,w3,w1],[w68,w2,w4,w0,w17,w3,w1],[w8,w32,w2,w4,w0,w1],[w83,w32,w2,w4,w0,w3,w1],[w32,w2,w203,w4,w0,w3,w1],[w165,w32,w2,w4,w0,w3,w1],[w32,w68,w2,w4,w0,w3,w1],[w68,w2,w4,w0,w3,w1],[w263,w32,w2,w4,w0,w3,w1],[w32,w2,w365,w4,w0,w3,w1],[w32,w2,w4,w0,w1,w10],[w111,w2,w4,w0,w1],[w117,w2,w4,w0,w3,w1],[w190,w33,w4,w0,w3,w1],[w290,w33,w4,w0,w3,w1],[w42,w33,w4,w0,w3,w1],[w33,w4,w0,w407,w3,w1],[w274,w33,w4,w0,w3,w1],[w117,w33,w4,w0,w3,w1],[w42,w2,w4,w11,w0,w3,w1],[w2,w4,w11,w0,w106,w3,w1],[w61,w2,w4,w11,w0,w3,w1],[w61,w2,w4,w0,w3,w1],[w86,w2,w4,w11,w0,w3,w1],[w2,w90,w4,w11,w0,w3,w1],[w84,w2,w4,w11,w0,w3,w1],[w42,w2,w4,w11,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_16 : LevelN true s14_T 6 s14_d_6_16 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 498 [16141168473758875069,18011025336871733077,2157526861342383601,2376718757095609789,18073471996429980127,2308863025700982045,3522342661803397599,12347381075261968863,17717260713981901587,10029377969142751125,771614216615425368,15122820098156352757,2434228570081218821,16077852873301302049,2157399190125015521,9358341624664556062,17320795651453374093,17707342230747567609,207692892970429981,16140089572869480766,6781846083927495905,1648844207211798354,76581126162750965,16098712756630455088,17443022870381721569,16150717633826774793,17429498996860256288,9267883464243828509,4578389254082606,17029814841091041009,6052908560136921068,12759739780210578790,16135531622327262049,12746968155373701857,6225067282053314689,289427202005655323,17205262193544770880,7523418079267764352,13141755775775162453,16164545309967417777,1974407249575363664,9935467718994313230,16275870369325706270,2225304903205642078,9801363179950338527,8205289093638652315,1247517029280914937,16072874280626687493,16105064751994460065,3345543263362097553,17636643557613887329,17578076073486311218,4630835688225328925,17794249351073428480,532253]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_17 : List (List Nat) := [[w2,w4,w11,w106,w3,w1],[w61,w2,w4,w11,w3,w1],[w86,w2,w4,w11,w3,w1],[w2,w90,w4,w11,w3,w1],[w84,w2,w4,w11,w3,w1],[w181,w2,w4,w0,w3,w1],[w169,w2,w4,w0,w3,w1],[w280,w2,w0,w3,w1],[w299,w2,w4,w0,w3,w1],[w170,w2,w4,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_17 : LevelN true s14_T 6 s14_d_6_17 := levelStep_fast (nl := 414) (nx := s14_x_5) (decHints s14_P 180 [17906063568272301560,306390762856681245,7368720985435881476,17582123606199628255,7353968012984590109,36280036693373407,18082479301098160132,2159005399462574130,17754315907020154591,17428798904037990173,18089169173552638,16406867288465260388,2269322876795559520,3459063658850823810,18307665361671029251,81647608246166282,148936692926010750,16148687934452774238,2]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := (s14_d_6_0 ++ (s14_d_6_1 ++ (s14_d_6_2 ++ (s14_d_6_3 ++ (s14_d_6_4 ++ (s14_d_6_5 ++ (s14_d_6_6 ++ (s14_d_6_7 ++ (s14_d_6_8 ++ (s14_d_6_9 ++ (s14_d_6_10 ++ (s14_d_6_11 ++ (s14_d_6_12 ++ (s14_d_6_13 ++ (s14_d_6_14 ++ (s14_d_6_15 ++ (s14_d_6_16 ++ s14_d_6_17)))))))))))))))))
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := (LevelN_append s14_l_6_0 (LevelN_append s14_l_6_1 (LevelN_append s14_l_6_2 (LevelN_append s14_l_6_3 (LevelN_append s14_l_6_4 (LevelN_append s14_l_6_5 (LevelN_append s14_l_6_6 (LevelN_append s14_l_6_7 (LevelN_append s14_l_6_8 (LevelN_append s14_l_6_9 (LevelN_append s14_l_6_10 (LevelN_append s14_l_6_11 (LevelN_append s14_l_6_12 (LevelN_append s14_l_6_13 (LevelN_append s14_l_6_14 (LevelN_append s14_l_6_15 (LevelN_append s14_l_6_16 s14_l_6_17)))))))))))))))))
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 690 = s14_d_6.length := by decide +kernel
def s14_d_7_0 : List (List Nat) := [[w47,w2,w4,w0,w3,w1],[w66,w2,w4,w0,w3,w1],[w325,w2,w4,w0,w3,w1],[w188,w2,w4,w0,w3,w1],[w326,w2,w4,w0,w3,w1],[w2,w4,w0,w3,w1,w239],[w242,w2,w4,w0,w3,w1],[w189,w2,w4,w0,w3,w1],[w7,w5,w2,w4,w0,w3,w1],[w7,w5,w4,w0,w3,w1],[w15,w7,w4,w0,w3,w1],[w7,w22,w2,w4,w0,w3,w1],[w7,w4,w0,w3,w95,w1],[w25,w7,w2,w4,w0,w3,w1],[w25,w7,w4,w0,w3,w1],[w7,w21,w2,w4,w0,w3,w1],[w7,w21,w4,w0,w3,w1],[w30,w7,w2,w4,w0,w3,w1],[w55,w7,w4,w0,w3,w1],[w7,w2,w16,w0,w3,w1],[w7,w2,w56,w0,w3,w1],[w60,w7,w2,w0,w3,w1],[w7,w2,w4,w12,w0,w3,w1],[w26,w7,w2,w4,w0,w3,w1],[w7,w2,w4,w9,w0,w3,w1],[w14,w7,w2,w4,w0,w3,w1],[w7,w2,w4,w0,w17,w3,w1],[w7,w2,w4,w0,w3,w1,w10],[w8,w7,w2,w4,w0,w3,w1],[w18,w7,w2,w4,w0,w3,w1],[w2,w76,w4,w0,w3,w1],[w2,w207,w4,w0,w3,w1],[w2,w4,w0,w3,w1,w237],[w2,w354,w4,w0,w3,w1],[w13,w5,w4,w0,w3,w1],[w25,w13,w4,w0,w3,w1],[w13,w21,w4,w0,w3,w1],[w19,w13,w2,w0,w3,w1],[w13,w2,w4,w12,w0,w3,w1],[w26,w13,w2,w4,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_0 : LevelN true s14_T 7 s14_d_7_0 := levelStep_fast (nl := 690) (nx := s14_x_6) (decHints s14_P 1800 [1156890871256171489,15412174436166406158,3594254286029009143,3462762399202685118,10515974803685370190,3521862522933166045,16185398165285298190,1011636483984056493,10233391174885892107,1153734137660477921,16225183127061133024,9214717849788620336,13033556486620577344,16149399192867986181,17501088405100093457,17150467009091395635,1504380272106452193,1156943383354335406,795763020529752897,16253009602470392036,12823969255221493393,4508632277497811684,1808504321353853713,8626565019748339257,3522009389253469794,815350592757370379,3103739575904342833,3670075131684894435,2268503276763787443,13250455221634658908,18311496408516932334,13236273590070981617,4458892458323551712,215345254408317246,135576449559097647,1153219064388726288,8133816012761691136,12732351730717495091,1806142973516927248,12713117355446694297,1250714894359694864,2196387665643245977,2659288429977652573,1689149196149071371,12731991927521415657,1054151383719241248,796592535211350273,13045611870705897653,1043521161479657744,11050561973410945883,16191107493377861553,1806111785646364944,3349444047957864217,1043561691173723537,5696626324403084381,16232114422743439286,4904859871943430546,8597146429982413074,1519143587606395771,11029765295360314901,10489177149239465394,10491417947535907073,6049709217953413346,6727643334663336674,16288978793930285740,13219176744752376080,1225420628075575223,10453388072688619744,16227022380153575825,1192910896616437680,17371203028208967937,814612645379136916,2167043977005675745,17501432222923690799,11885812016196030774,4125111409790611939,7933739678292454931,2238705858875977236,1016035680928886290,16216087970489005539,16365546215975108158,1301896473430864204,10898208837884830494,3459625035801562673,1006362589444076544,1691470425826211737,2369864784103960803,12084551615763395174,1043443381920037649,8134513816438368177,3524733249532601143,1022574466632459248,11598933855886474107,2585949939916923763,229758546231747353,5840644310390997823,16364149280804647457,8897744101108327666,196735756816544567,1015105294143403537,2457107351792050006,307620404962768823,1022570767393546291,3687991673511669791,18157244498942785270,1011359490592739391,17802635929240748202,2483503537465725648,2454031965601277871,14042912444110212595,12252359014422215113,10376575641273499712,1081699606448728443,13239649948756207540,2190921738382048023,7759556700192608657,8247070816344174159,8579719650512629986,1835095317405855969,2374003621097042743,765855804022780431,1368565563108311044,16669777317114236791,11139985872139908961,10529786335645012233,13236776455128617513,4543020062019948071,2246185861936884225,8874693958043427071,16191328114304934523,16357605857198936223,17334323083724514208,11592170942874312459,797383484963360267,1022563478506430654,2015205908959333872,1360296042370710247,17754052504458365696,11591987736858322475,1227510225649741327,12744976814422692329,1265820565939260992,12793331310198472265,3394325655950454320,8282712776699396037,13764124373196791579,10481859216040479731,6844481812736094494,16190728597982087954,14370596664028813584,17277880298869018863,1300170348267611888,16794116593416166923,17862116297411846673,16333691274441187995,3882540741613592085,2168170048528695102,13776003155226597487,15491379649962778171,63918737840137075,1041233114273820208,13796552598648631665,2369864148637130170,4028175111523873382,1025196307103611918,4594148468389383932,3977353722361602969,1126167311509662286,16389512595889963834,16187328]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1 : List (List Nat) := [[w13,w2,w4,w9,w0,w3,w1],[w14,w13,w2,w4,w0,w3,w1],[w13,w2,w4,w0,w17,w3,w1],[w13,w2,w4,w0,w3,w1,w10],[w8,w13,w2,w4,w0,w3,w1],[w18,w13,w2,w4,w0,w3,w1],[w47,w5,w2,w4,w0,w3,w1],[w5,w2,w37,w0,w3,w1],[w6,w5,w2,w4,w0,w3,w1],[w6,w5,w2,w0,w3,w1],[w6,w2,w4,w0,w3,w1],[w6,w2,w0,w3,w1],[w50,w5,w2,w4,w0,w3,w1],[w50,w2,w4,w0,w3,w1],[w5,w2,w4,w0,w3,w43,w1],[w63,w5,w2,w4,w0,w3,w1],[w31,w5,w2,w4,w0,w3,w1],[w31,w2,w4,w0,w3,w1],[w73,w5,w2,w4,w0,w3,w1],[w73,w2,w4,w0,w3,w1],[w5,w2,w4,w0,w3,w1,w28],[w2,w4,w0,w3,w1,w28],[w59,w5,w2,w4,w0,w3,w1],[w59,w2,w4,w0,w3,w1],[w23,w5,w2,w4,w0,w3,w1],[w23,w2,w4,w0,w3,w1],[w5,w22,w2,w4,w0,w3,w1],[w25,w5,w2,w4,w0,w3,w1],[w5,w21,w2,w4,w0,w3,w1],[w30,w5,w2,w4,w0,w3,w1],[w5,w2,w16,w4,w0,w3,w1],[w5,w2,w56,w4,w0,w3,w1],[w97,w5,w2,w4,w0,w3,w1],[w5,w2,w77,w4,w0,w3,w1],[w60,w5,w2,w4,w0,w3,w1],[w5,w2,w4,w12,w0,w3,w1],[w26,w5,w2,w4,w0,w3,w1],[w5,w2,w4,w9,w0,w3,w1],[w14,w5,w2,w4,w0,w3,w1],[w5,w2,w4,w0,w17,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_1 : LevelN true s14_T 7 s14_d_7_1 := levelStep_fast (nl := 690) (nx := s14_x_6) (decHints s14_P 2006 [4675611353332048675,3324558125343977012,10534235007510254001,4034376594205134385,1023157082718989299,1612538268853788470,16400251784329803278,5634581717424304672,15416725749121429572,8020735990034475375,4714688607365814,765627472104190635,2588078569350148578,3666717282085052879,14311364461576991439,13974599936645904825,16579461247790358537,14177086340370229699,7025450226467979753,10817964504960603670,1006076190437396079,4499345008933168749,8133913317148213775,2878705137834381083,13596947207538239266,1040588941120114172,2375014526460305410,17795911217318393630,2382653380442857703,17524036231121215758,877114243552550157,16153321878182747916,3183037724008123936,2820085640512725756,1815304628564203921,16074331252460571467,17667092192588676560,1542471155526202695,16952110541725569806,17561007729912375772,10563182302529214327,10778689570931814123,11310993666004981141,10060493979497062283,16000721920496165087,13020437716013239947,1084788947800690164,2237710332718920419,1963303294297235227,1233478191217229263,3380829694774391267,3886851799186084145,17356652996585779423,17075944304077246008,16072780756624863455,8444184329384159,1441679251127360127,16074777625260789297,16085871838996935937,16113912422047102977,11953554039167056641,6908839454117527777,1291384180376821296,14996412693463821291,3463795810812953055,1287801971278754273,4752443157114904370,2157612477726585139,17550842145930080625,13915546365681967389,2440676111837816819,16999845395164407120,17723901349753642773,8206975745958737205,13104097910712284430,16068931454129806836,2158698929051097377,2441148842937278370,5904233550610292827,8494030092737870048,14936179503405719774,1004849036423914423,9375919061340151743,16075867170925387339,9367029084897361969,10489185970420054047,4563607882669568479,6126385654459659452,3593615130678874767,17632917947090755413,1954097359059911453,7790047639264115515,4104084509496289877,16090049574352303429,1842301075405978673,15273271254813029169,9181992122145849823,16082088178682367607,13063535553750105840,2270641068018179572,17725376291674219260,1216046794815954773,1009103193495482592,17536768978507730435,6061266622012534738,384460143034528480,16075013842024238933,16090036968738478145,1968321657086892865,6151710776626245855,12805178867792607631,6570229653361642433,1020398613737370338,5457179422306078250,17689942857098060382,17577794537222366855,1797082546367946663,26531076410508175,8285514089923738255,16538640551782142175,4980408752777794320,13636701025647923979,1005662656274523476,194464527548604549,9592089825305846062,5932874597182517984,2157609869733382389,5425531682816259493,5829380146273800671,224600358112689947,5899685953705891077,17577643407761415007,99605934650368480,17714334220289090288,10351798486636552405,807008107370713867,12997915513691436175,8511229771019329012,17357602998788623701,1220773742049611683,12173833987110281695,16127952467704225269,17676926561134113968,3102453537995458077,16332900124367927522,15048320131667189505,11395433196949868784,12261900264031188452,9157356885823732309,6052908289650655517,2735139813275572494,6813767436174712703,10307347911895485963,3720735641823550975,3110638592205934672,8205366481033053685,17391170962608185169,2157313188806353181,805670309389665364,383568115194138443,8150936230303781411,5797573013314748433,5959022435047105826,5841343862435469455,5773140698306256395,5879746535238075061,6652344294766750517,7070177617564879691,5909919054941778262,5827857711608516832,1434690122642819886,7360917242476830443,16226717444818538002,10022959658906542385,16217052583208085681,16942000500548678064,4472637520223592734,2157666101135351315,1017445057103262071,5627056288139698667,12042046610003300835,147106057572757731,1958571821661020448,3319696848106640923,3594213218639283264,16940601649222339358,5625648911914098958,16398106649706148323,2306410632864460464,1026454453435110161,1287806300604758223,15780642393130991705,3755422552430604507,13650937227683824640,12745944603433230160,17806655909388687645,5416478635759534559,4176105549982080499,5787144903028161114,5409543696329781579,13021738167714102969,9358281529969914082,16114154411106700856,5406226973890393601,4612927318539755294,12876718546889878323,16325001027526335988,17343966557599156208,4664527594044328801,2157370585145274884,16091567279488311942,17950136327013465217,11493713232710588445,8205324346344239583,9358254733668955327,17478997004661088947,1156030210262448413,17343557161316590881,12704401187767937309,3330290837690718706,16084608128157081823,16077925493945793553,12915636709924668497,7634361338425635042,16334008256781334431,12387147484593397232,2159651570024711595,16161447165294147017,12338727248445180576,16109816861824908283,5459191020914687857,82553342123790]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_2 : List (List Nat) := [[w5,w2,w4,w0,w3,w1,w10],[w8,w5,w2,w4,w0,w3,w1],[w18,w5,w2,w4,w0,w3,w1],[w2,w44,w4,w0,w3,w1],[w2,w44,w0,w3,w1],[w2,w4,w0,w223,w3,w1],[w2,w4,w0,w404,w3,w1],[w249,w2,w4,w0,w3,w1],[w2,w4,w0,w54,w17,w3,w1],[w2,w4,w0,w54,w3,w1,w10],[w8,w2,w4,w0,w54,w3,w1],[w18,w2,w4,w0,w54,w3,w1],[w5,w2,w4,w0,w3,w1],[w2,w91,w4,w0,w3,w1],[w2,w4,w0,w217,w3,w1],[w2,w4,w0,w3,w1,w236],[w2,w4,w0,w220,w3,w1],[w20,w22,w2,w4,w0,w3,w1],[w25,w20,w2,w4,w0,w3,w1],[w20,w21,w2,w4,w0,w3,w1],[w30,w20,w2,w4,w0,w3,w1],[w20,w2,w4,w0,w17,w3,w1],[w20,w2,w4,w0,w3,w1,w10],[w8,w20,w2,w4,w0,w3,w1],[w18,w20,w2,w4,w0,w3,w1],[w88,w2,w4,w0,w3,w1],[w2,w204,w4,w0,w3,w1],[w2,w4,w0,w3,w1,w163],[w2,w205,w4,w0,w3,w1],[w15,w2,w4,w12,w0,w3,w1],[w26,w15,w2,w4,w0,w3,w1],[w15,w2,w4,w9,w0,w3,w1],[w14,w15,w2,w4,w0,w3,w1],[w15,w2,w4,w0,w17,w3,w1],[w15,w2,w4,w0,w3,w1,w10],[w8,w15,w2,w4,w0,w3,w1],[w18,w15,w2,w4,w0,w3,w1],[w179,w2,w4,w0,w3,w1],[w22,w2,w4,w0,w403,w3,w1],[w35,w22,w2,w4,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_2 : LevelN true s14_T 7 s14_d_7_2 := levelStep_fast (nl := 690) (nx := s14_x_6) (decHints s14_P 1866 [2159021566322514843,11285142285215457184,2306439269323514335,13015929856728888501,11212920701027229172,11664124387276070043,2158544783479714998,5196589597211708282,13304160420363362123,17632354173264307700,361620780654209565,6076496361542000116,11664097746433414417,18211629681358083323,2160322505542979570,12834680659866836976,17437973674968611328,17442383955120996321,17978896627373377309,2157757195264674580,10471173720071938282,2661878882846853913,14919913059373616140,198932585265569279,14035116334614847658,16480816429050020032,6790268451930884592,1013888328229981722,10455547548911900131,3106905064223667683,12890059357226775007,3139450469657810400,12817063248737197918,1175405082363764214,232502376640152291,359737243988910128,9091416357515439665,2180341320355324130,1009370437669228768,12817682153729101313,12339304281091021792,2159671593979809531,12342992166516140955,22231650807755435,13524837082005039793,502294295511433450,16843719590372411406,1953982926860443522,1629223111783210908,12817109203894737176,768367313037244557,2159647682740634268,8042474627273951467,12914100063120920192,12359148485978884108,9417553617913426152,13171565865120223,14413480894677428874,156537336255549922,12323810659723710993,14101297289084406828,874474772643913202,2306617212167430174,2251495879846453359,6853998167988227764,3541622632246879491,1576454555666952417,5719056481019597283,16225973445798851762,1013325378277236283,2161641917547163922,1041224445974404876,17573243589656321579,16155291739821718557,8061496123409534577,13969935154759657008,16153902987318603268,16155221242295643749,1090168123500323390,2585987310019297829,4387187862885587726,63790239376421634,11791919173662286051,16884010505979888986,6132091681937555536,16091669065012957411,2164839824549173441,12376419181320515813,1032222226356589875,14708183352988750233,16567650070986355985,2157313188806138256,16504300999230358588,2467904285624545456,2453989372079325013,342800259766026465,14199345299722228261,2098102127381257723,16191860177393202449,3684038301390478928,16108338904512958693,5842243898617647825,1010249167859163662,16504297415625531173,12817001526572593329,17641127484520577727,147106822295870749,15122830244399807264,1264700020576178358,1030422689127315737,11190208454045913567,12748172156047843106,11183609614327029769,13627317194571579406,14216927368445467547,1203799533864951284,5489496018398581580,5520176419215102431,3676288260260942303,1518086032416853172,5498046296036782489,9807747014475919307,14636700991384104112,13817571130799339723,14902938160747642044,1248395280777265636,12746524790001604885,3182951962413150415,2453351293428342828,16072867743349345292,16213206761140526801,16806924047750324480,1017250367716339986,12686886638978195935,1009103193278267360,113031504818277891,2168729777974272025,1827900223473909259,3316023574317379073,16315991616893356591,3390683226830528690,5395908357849222697,3994942794797014878,15780854617944731649,4612812859178332203,9087691073075993395,3450594150602448603,16107280326575899086,3147486119565408737,13961469792393880031,14044124765263385078,2021713544577152705,16275877232418429969,16891879286346550846,14065867827737200320,2157719771013722342,791422015178335230,4900685718280190511,3615176975451208480,12894332532877880243,17407522927232627179,16275877646587481885,16275784061957554632,17428771257377153722,9300505565774483719,9338645874748166414,2514027967961745451,9799982461319559218,3114383240680825311,15122843520138681848,18154536895720520383,12829243372965973789,12820267161967332874,17549997753614068415,9351866333454917405,16897588818811494926,74451785439379584,11177512268543686784,10484681099905462760,8006821570504792209,9477843205421542904,5206493783334067243,17525786068661649536,16275765161631424557,9808848847463264129,17909885428454164480,1333567484973796893,2174131421141019649,14448395187193125265,3183514912368544433,16343016727921729611,16270082546042007745,1013325388211544448,4624617888971624672,16162909018362098657,5905292498677270258,1360339913417839584,10493697255217695001,7927412758223052825,115371093]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_3 : List (List Nat) := [[w35,w2,w4,w0,w3,w1],[w336,w2,w4,w0,w3,w1],[w2,w4,w0,w3,w1,w96],[w243,w2,w4,w0,w3,w1],[w119,w2,w4,w0,w3,w1],[w22,w21,w2,w4,w0,w3,w1],[w22,w21,w4,w0,w3,w1],[w55,w22,w4,w0,w3,w1],[w22,w2,w16,w4,w0,w3,w1],[w19,w22,w2,w4,w0,w3,w1],[w22,w2,w77,w4,w0,w3,w1],[w22,w2,w4,w9,w0,w3,w1],[w62,w22,w2,w4,w0,w3,w1],[w22,w2,w4,w0,w1,w10],[w8,w22,w2,w4,w0,w1],[w2,w150,w4,w0,w3,w1],[w2,w150,w0,w3,w1],[w2,w4,w105,w0,w3,w1],[w2,w4,w0,w3,w95,w1,w71],[w14,w2,w4,w0,w3,w95,w1],[w2,w4,w0,w3,w231,w1],[w251,w2,w4,w0,w3,w1],[w22,w2,w4,w0,w3,w1],[w2,w368,w4,w0,w3,w1],[w2,w4,w24,w0,w3,w1],[w2,w4,w0,w3,w1,w133],[w2,w4,w0,w3,w109,w1],[w30,w25,w2,w4,w0,w3,w1],[w25,w2,w16,w4,w0,w3,w1],[w25,w19,w2,w4,w0,w3,w1],[w60,w25,w2,w4,w0,w3,w1],[w25,w2,w4,w0,w3,w1,w71],[w14,w25,w2,w4,w0,w3,w1],[w8,w25,w2,w4,w0,w1],[w191,w2,w4,w0,w3,w1],[w67,w2,w4,w0,w3,w1],[w2,w4,w0,w3,w1,w238],[w2,w344,w4,w0,w3,w1],[w101,w21,w4,w0,w3,w1],[w101,w2,w4,w9,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_3 : LevelN true s14_T 7 s14_d_7_3 := levelStep_fast (nl := 690) (nx := s14_x_6) (decHints s14_P 1537 [16650874606876105756,8475233217424881,9155578361242583612,2158304833120368327,505211306857491580,16081918688792278720,16068874377284843778,17343412673883146754,2369122299730247725,16302483106622735198,13693725035531184977,615900203624296934,3317475405887364910,5311938245420545,143555734243827502,1009666139153894916,9621112075661218527,16145424622313961440,837109880314716176,11249414413219668192,3317431090400124972,793233733107712226,16172476821365854752,1842253863784033778,765700108807558101,815350592757371150,16187113541165441038,12686609762876403190,18305532554572533233,3317473836648106757,18305189763643334667,5625014124160096004,16223762534953251639,76175304243132277,16087189857441677328,3312135736419808530,1200782481528316273,8133882850405610496,13218593936279420211,17570814695473356305,1288136154133532973,4473165764759859262,74893093819454432,2324103783691378858,2458414622273822770,84991014563869488,10452292764779749600,17587365012662337908,16433083790886469933,280579072049024513,1518065881026794207,2179989241538150809,64244480839004704,4468767115462237966,8363024026622193162,10234582718483500935,8724281126385814273,5620702207749781728,6776794697932926465,9852783035888300519,16361856798969197280,3522132534334926501,6788069887417969246,16869975809037570538,4544940388915616016,431794769336668650,1054283842305759505,157050143145607569,2252994588762582512,14829560035295768056,4769932344289149952,9097517737642098710,2512731515381818079,11063111236479696388,16087385708066694145,3459961366619620642,2462895335726460404,3317796271875425091,1053844503807265552,3310676112399544546,2309802216344773170,4674790152124506336,17152268271931744670,220114591463376868,423533947281284878,1080318895871594862,1013325378276603363,6788101192833446162,18281163886492250602,2512968850860072827,8295054781234000888,12979002202346450395,4258754742489067005,2512792242140405563,13700758676662529532,11665377616314712803,86376534819947614,7864179912465443396,16077404487806525668,1027630564441555313,16141743707518157024,10805229442874344518,16149521281807671211,2608392592337067809,3310762423536845822,11736943626674430547,16199498386150515230,17786632586555755169,8299553616753091373,2512881651112088032,816333366963863833,16246469578455115019,12805107724957364656,15145038348619025969,8147908094486520091,9452475148357637089,13335036386759229441,11758319314285047283,13092440967507483162,17785190892921622037,11571120897591992877,4474193128240185610,3311187303819451963,1200805245661100979,16239430718980975934,1233424581186761537,16149366964207293503,3316870808244265522,5765739770050436868,16171933699082817792,5841355762763489090,4837483788667722128,10877370944451698483,4488400172409282628,3360585682163646017,70491371773842674,17839653070258839032,1323561179628942125,8628353799776243726,76629599105265137,1251449970014486798,4818598257154600441,2182838504827051793,4912848713497632512,112750045828947474,4818570449690595329,10235307640264781829,10451448726076527328,17501026497708089489,3666057837376726061,16191251129351278560,1936600633004917003,3315913767911295714,10489409380797067999,16087385849838190560,6065771661194299458,13480435732752233184,14394652407815528494,250748812410375]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_4 : List (List Nat) := [[w62,w101,w2,w4,w0,w3,w1],[w30,w21,w2,w4,w0,w3,w1],[w30,w21,w4,w0,w3,w1],[w30,w2,w4,w0,w3,w1],[w291,w2,w4,w0,w3,w1],[w21,w2,w4,w0,w405,w3,w1],[w40,w21,w2,w4,w0,w3,w1],[w40,w2,w4,w0,w3,w1],[w118,w2,w4,w0,w3,w1],[w21,w4,w0,w3,w1,w81],[w21,w2,w16,w4,w0,w3,w1],[w19,w21,w2,w4,w0,w3,w1],[w21,w2,w56,w4,w0,w3,w1],[w21,w2,w4,w12,w0,w3,w1],[w72,w21,w2,w4,w0,w3,w1],[w21,w2,w4,w0,w3,w1,w71],[w14,w21,w2,w4,w0,w3,w1],[w2,w373,w4,w0,w3,w1],[w2,w4,w0,w3,w132,w1,w81],[w26,w2,w4,w0,w3,w1,w81],[w2,w4,w9,w0,w3,w1,w81],[w62,w2,w4,w0,w3,w1,w81],[w2,w4,w79,w0,w3,w1],[w2,w4,w0,w411,w3,w1],[w21,w2,w4,w0,w3,w1],[w2,w372,w4,w0,w3,w1],[w30,w2,w4,w0,w389,w3,w1],[w30,w2,w4,w27,w0,w3,w1],[w2,w4,w27,w0,w3,w1],[w2,w4,w0,w108,w3,w1],[w30,w55,w4,w0,w3,w1],[w30,w2,w16,w4,w0,w3,w1],[w30,w19,w2,w4,w0,w3,w1],[w30,w97,w2,w4,w0,w3,w1],[w30,w2,w4,w0,w3,w132,w1],[w30,w26,w2,w4,w0,w3,w1],[w30,w2,w4,w9,w0,w3,w1],[w30,w62,w2,w4,w0,w3,w1],[w121,w2,w4,w0,w3,w1],[w121,w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_4 : LevelN true s14_T 7 s14_d_7_4 := levelStep_fast (nl := 690) (nx := s14_x_6) (decHints s14_P 1408 [4674789435703755236,12268946684889861905,15200546159150907616,4899998809349572064,11830388648691245280,16221411876232303584,2311718847951216160,11520962121152115202,1009088762405371392,16190970135546105347,1166397261404511750,16213206053249475518,2730072953596023328,16440723654131726382,2386490267278397986,16290945933952041038,16433116641522738178,9331880977603318306,16292689602993557311,586044382862262400,10085849319976411656,16105103026348349583,13559567579408007954,17594986372805176818,8515590992084036,1009088762174770689,16105047220719717891,18324556713419637201,9214626663188262923,2585380821206688032,6779952889378037555,2369212322795296063,16289543139244442688,2166885489006485777,1306045009705099554,3153419200164639265,1013795622166674235,12691671782355165474,3684298683442011683,135391530181346015,14682263847907237649,16160373359055810043,4674797381580034592,17524647451797302768,4558784161673966637,5071214000253942,7290752125081239044,288549256283955680,8588366748671205166,777649672897180483,9453585789389636654,16150617646051500512,63613680281978146,3323745656663568990,2171263349451535840,2332830522688021216,1013325396801085696,16145690413365334240,16154101740437647376,306252472082633792,743902113452647632,10538823424367854398,16070019981789630793,290200925401008978,13479940001664151024,568036402359492622,17450900255687107118,2382669264067952737,16293476250964590622,26493841566785280,801099637020491810,1562857783182820606,10455548963264540145,17294360230558763281,7057145315554768429,5971576294608805378,1288114284775015644,655575974074518302,388117724804481550,10588211449296915710,1165881646291763426,1793568318591880715,16232630425061819902,496259217607418112,847486306317557777,16518651682570684134,12539681629704032784,1011278851458351839,842178977130274956,13143543985373323553,8515739253997972987,13569873322517968143,3313436268823443659,16121492185716603747,16097581830527916130,14280343525805390434,3310152215111267846,147193841943704806,13867391995024804894,2193781385909546760,16189100484482920927,8299557835204587536,104390945461400800,12539114299403144190,6994128283319132689,17730168589903792305,1673997018904634925,1009105675789144670,1225578427549146913,1306291286406520598,14271404058909301606,2801647658920717816,1602738382151156800,3471730028453500646,10127555509332880883,288281043345371871,2162631484609069943,4899938475011681780,4638215998195900705,249670383610262239,4706565342106935091,208291994637780578,3315181508820333632,789028189315924706,17466698919798973408,2513046173068203821,14064810000662864096,144148316518759944,279787098017002207,1234652859125858848,3481248573361753616,1288696033195401822,16113328809530483502,4772816008051440498,14]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_5 : List (List Nat) := [[w89,w2,w4,w0,w3,w1],[w2,w4,w0,w131,w1],[w196,w2,w4,w0,w3,w1],[w196,w2,w4,w0,w1],[w55,w2,w4,w12,w0,w3,w1],[w72,w55,w2,w4,w0,w3,w1],[w55,w2,w4,w0,w3,w1,w71],[w14,w55,w2,w4,w0,w3,w1],[w85,w2,w4,w0,w3,w1],[w2,w355,w4,w0,w3,w1],[w114,w2,w4,w0,w3,w1],[w2,w357,w4,w0,w3,w1],[w2,w4,w0,w3,w1,w135],[w245,w2,w4,w0,w3,w1],[w177,w2,w4,w0,w3,w1],[w2,w16,w4,w12,w0,w3,w1],[w26,w2,w16,w4,w0,w3,w1],[w2,w16,w4,w9,w0,w3,w1],[w2,w16,w4,w9,w3,w1],[w14,w2,w16,w4,w0,w3,w1],[w62,w2,w16,w4,w3,w1],[w2,w16,w4,w0,w17,w3,w1],[w2,w16,w4,w0,w3,w1,w10],[w8,w2,w16,w4,w0,w3,w1],[w18,w2,w16,w4,w0,w3,w1],[w74,w2,w4,w0,w3,w1],[w2,w4,w0,w392,w3,w1],[w2,w4,w0,w3,w1,w431],[w2,w4,w0,w393,w3,w1],[w19,w2,w56,w0,w3,w1],[w60,w19,w2,w0,w3,w1],[w19,w2,w4,w9,w3,w1],[w19,w2,w4,w0,w17,w3,w1],[w19,w2,w4,w0,w3,w1,w10],[w8,w19,w2,w4,w0,w3,w1],[w18,w19,w2,w4,w0,w3,w1],[w174,w2,w4,w0,w3,w1],[w143,w2,w4,w0,w3,w1],[w2,w363,w4,w0,w3,w1],[w2,w4,w0,w3,w1,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_5 : LevelN true s14_T 7 s14_d_7_5 := levelStep_fast (nl := 690) (nx := s14_x_6) (decHints s14_P 1630 [8277385294472371723,15047125482278609933,796595208260180464,8277385359954878926,2453716262839178319,16878940608595431652,16290102670951231778,2414737576447581858,2368905502399667778,16257503036490911758,72635946048020657,1306056062767588462,1303194721785364544,17528264024676893666,83367103010223917,11835731597455527425,4612510348535401994,64244481592004100,1225280228334367854,9430306739470864223,4842511391514562052,10179276496632286515,2463519856641966221,3310180967181918822,2491948477871939592,63613421643375104,9300079662905295392,16078525916784897576,9430258367906131058,2453901183457304065,1014169814212543008,7930854414507838992,3311808944416042635,9430388283541741400,1648333065889582600,10965684611071405617,12686130939263197408,2200983758720568837,13218930086745338336,3310321516679274472,6789705708186309032,137560316705706466,829470670073290542,5620650564613509422,16213519423120978011,1072704426556268087,16341361765555167854,2167889545061872392,16362746424496234123,12906798355881160225,4480854146684238008,12268336449311582782,5634385158632124419,9430387206308105783,16364692480765124413,1022854436776831152,12914275011067523959,4612683288597955304,17562085337099104739,1950660315128789037,6567342804214160881,10016903064849625089,3617152338146550320,1098177779300807602,10030089413043818041,14128600576544420747,12840521968960442615,626997618706438949,10583188636410350371,6572459405157469729,2369838277040418864,3714204032084195086,10025872602314321462,4603568521481171502,17946652297872663328,3473125111411027856,12346668933285274254,3328089417034377135,2324984278596235915,16299532963729832766,9430400245422303088,7040170834684063622,2493757337846977247,10033564089604768832,13123807490329684150,16078012157193104885,7578984610818056594,1229043866203808614,16217023052846796827,17839566749913518624,9430413578389129517,14684992835606114183,8271830622394400802,1950378008362582751,2170982540041040354,17495026763822194483,2453349268303153197,10583210775418111040,16216087640475635234,16222213526557614384,16946503045988737280,3313121963939664174,12817764806007381945,2165829957304844770,1432162411903798785,1193418931096794592,17955271270436055838,1360106741742768864,1009336282073015008,16293507910240054019,16290615111980020240,3324076817121816060,2009799654803451939,16232909580005153406,1270823310506995839,4283454490905076494,16424094040458138551,11400265813576003059,3631627408947518994,63807074255121963,14416830677842361891,17429552563182384375,16305895910198618669,16355852486671253424,63633228872757171,18091435983868141636,2454024268962521851,12745875751076609971,4251651604738865289,7008334524937444126,13183841704817147489,7467776742853776095,16577252573100840470,3310724736486609424,7162564187394893386,16646653591710495347,6590773375118962960,2493355907129161585,2196838057251490663,14336963131961566411,8511366565398261239,2170748412762317515,2717273807972798993,14033429907900674578,2324984278508187122,2360112081872674828,2819829562871964594,1014173287186305248,783940804346646032,12262725313527558113,16361036158808752896,2162343565067477161,4268022793766155235,16360701195867869919,1288115464175701509,2159019834310516894,3315866344154542455,85019336632935135,783170737369653515,16081806312567865902,3099371613252947618,3808]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_6 : List (List Nat) := [[w246,w2,w4,w0,w3,w1],[w176,w2,w4,w0,w3,w1],[w2,w56,w77,w0,w3,w1],[w2,w56,w4,w9,w0,w3,w1],[w197,w2,w4,w0,w3,w1],[w2,w4,w152,w0,w3,w1],[w2,w4,w0,w3,w1,w235],[w2,w4,w0,w3,w227,w1],[w14,w97,w2,w4,w0,w3,w1],[w173,w2,w4,w0,w3,w1],[w60,w2,w77,w0,w3,w1],[w142,w2,w4,w0,w3,w1],[w175,w2,w4,w0,w3,w1],[w2,w77,w4,w12,w0,w3,w1],[w201,w2,w4,w0,w3,w1],[w2,w4,w154,w0,w3,w1],[w2,w4,w0,w128,w3,w1],[w60,w26,w2,w4,w0,w3,w1],[w2,w4,w12,w0,w127,w3,w1],[w29,w2,w4,w12,w0,w3,w1],[w29,w2,w4,w0,w3,w1],[w140,w2,w4,w0,w3,w1],[w2,w4,w125,w0,w3,w1],[w2,w4,w0,w3,w1,w136],[w138,w2,w4,w0,w3,w1],[w65,w2,w4,w0,w3,w1],[w2,w4,w12,w9,w0,w3,w1],[w2,w4,w12,w9,w3,w1],[w62,w2,w4,w12,w3,w1],[w2,w4,w12,w0,w1,w10],[w8,w2,w4,w12,w0,w1],[w199,w2,w4,w0,w3,w1],[w2,w369,w4,w0,w3,w1],[w2,w4,w0,w3,w427,w1],[w252,w2,w4,w0,w3,w1],[w75,w2,w4,w0,w3,w1],[w2,w92,w4,w0,w3,w1],[w2,w92,w0,w3,w1],[w2,w4,w12,w0,w3,w1],[w2,w4,w0,w3,w1,w162]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_6 : LevelN true s14_T 7 s14_d_7_6 := levelStep_fast (nl := 690) (nx := s14_x_6) (decHints s14_P 1390 [3450071795888951520,1215989500902157872,2169011132193186016,3978995462336991,18309912111370776097,4468946392445749764,2466770429616569857,2441016007165219249,3310673710756859394,3594455343094096090,157065411587908319,1013325391218581008,4689617272536436242,12889077964727233249,1216842107513332784,1014562118506029539,16366330776251297763,1289188602882024192,308179997157351198,85006671358923038,2224833055211520558,1361230661606825758,4470652431707634,16460131839728889411,1953173559687803662,805573150933909794,229930018669781760,1013325391217466896,12543349664903204372,12565926156956464358,12540241289429049355,16375337885312620131,4729111626404389664,16438669853870416161,1156897356907417601,2157753766282932448,208031878266040759,12948658013258309648,16145428867304239373,2175241978862648880,7927234607482679776,2369175846164506337,16214613435909808386,2369858926791226122,3665666343560950062,13706110252925706780,6786930007963995696,2157823551700328496,410635711667057095,503879390747308414,16151049548342681347,16358396419182953537,3612803557517176323,16373745955636445198,17432786437829177345,15789183650255066909,12712569373562745567,16177478808329303037,6776284943291049790,16133897106937983719,7871734429543958241,13669639945893009376,6754748575305823069,17665566209711689732,1581253572680980749,421931531758319067,12891302633699139664,698866103770116097,13487701077045282512,63332836763221520,76629571153240334,136175811943399694,987096462394712606,18157378030627893983,17298426372700037599,2453386456861834029,11205098668185104352,18329982543473896968,11575623422603091970,3310392086513070816,4468696802738102332,16029965343683899879,2368911958524177120,2170981498331791422,2729355225616925343,5489314963004776606,16130569751299603200,16080994414477817282,3311332404914948833,4674502405544342636,3315777570177555971,12268946686851859167,16072854720268349664,1005218471223773122,16077298595120725812,12560223405995199666,16187134294685696735,18303717417371251778,16072792808707804934,2159961681224993458,16175161744509624510,14041950696720172105,5621262955892149768,4177012985482923523,5181213305735203787,3329251167350022158,14142967894999506571,3112985197419955459,3329362878481558078,12876708233993730628,1217201363572825666,16446636842818735632,12745804752314711568,16328976866677621218,3612414889604153487,4674754060763530032,2309837397801574404,16383534567562557664,16446586247899811330,14321535992067109200,12258305863566213974,10312710245395217476,4917559028762826434,4819891411555206508,12406840640848272187,1144384633793299517,1013325378324028977,12745645503109336594,17429245318414799795,8277356761916205085,16879837862359347479,4499973729210463041,184086707896532737,16157191733181820929,3317124908418276974,3451465819338178788,3593947329576840704,3808]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_7 : List (List Nat) := [[w2,w4,w0,w3,w69,w1],[w14,w26,w2,w4,w0,w3,w1],[w8,w26,w2,w4,w0,w1],[w193,w2,w4,w0,w3,w1],[w2,w208,w4,w0,w3,w1],[w2,w4,w0,w3,w1,w80],[w2,w4,w0,w3,w80],[w2,w4,w0,w213,w3,w1],[w2,w4,w0,w213,w3],[w72,w2,w4,w9,w3,w1],[w2,w4,w9,w0,w225,w3,w1],[w38,w2,w4,w9,w0,w3,w1],[w38,w2,w4,w0,w3,w1],[w2,w9,w0,w93,w3,w1],[w39,w2,w4,w0,w3,w1],[w39,w2,w9,w0,w3,w1],[w39,w2,w0,w3,w1],[w14,w2,w4,w9,w0,w3,w1],[w14,w2,w4,w9,w3,w1],[w14,w2,w4,w0,w3,w1],[w64,w2,w4,w0,w3,w1],[w2,w4,w9,w3,w1,w71],[w2,w4,w9,w0,w3,w10],[w18,w2,w4,w9,w0,w3],[w342,w2,w4,w0,w3,w1],[w2,w374,w4,w0,w3,w1],[w2,w4,w0,w412,w3,w1],[w14,w2,w148,w4,w0,w3,w1],[w14,w48,w2,w4,w0,w3,w1],[w48,w2,w4,w0,w3,w1],[w2,w371,w4,w0,w3,w1],[w2,w4,w9,w0,w3,w1],[w2,w4,w0,w107,w3,w1],[w14,w62,w2,w4,w3,w1],[w14,w2,w4,w0,w3,w10],[w14,w18,w2,w4,w0,w3],[w192,w2,w4,w0,w3,w1],[w2,w359,w4,w0,w3,w1],[w2,w4,w0,w159,w1],[w2,w4,w211,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_7 : LevelN true s14_T 7 s14_d_7_7 := levelStep_fast (nl := 690) (nx := s14_x_6) (decHints s14_P 1378 [16276004636079288802,17573850785846125582,2327868427213113133,2174889934142358239,3311282501655259716,14042061374348189708,949678995946043151,5071690537157297152,17600876803378654707,202908488052304941,6794738727701958208,9358470093502103104,3310678981169953977,16659674865044600824,5765140442675065649,3708489038527667714,17295230267367112235,3114080825779610613,16223622886203711550,496259217607418112,136002089106211297,3310955096249430814,4408443803064787061,517354434626523872,3310178896653200897,721488543623602253,15190674714083394046,16387805127984209666,3311239428533587570,16334804552314137421,2162329116859179521,16150521804627161058,2441710907405885489,3603442850228077056,3255535046274252832,3593957362402083840,3395356893693315979,16290110436479724475,3899886664687530629,16301029543715357744,13250716756105817008,4751825132441447355,10173053386155303470,16324508797323047394,13476196915675999808,16430717998930539963,2331663605821156849,13500586133236163154,6607391646345785823,17501623786212039458,11325982152367299629,17449147137181762188,4477688396957603869,4675484278432360420,2183369007309251166,77160436647209953,2451363451010875617,6788862051521470993,2941658843448719586,16104385123145959922,1289241305582291922,17878713148510442030,3310463767391629617,3311028923532177815,15195070079619572669,11325981468154454540,16079646045544908024,2657178896931105746,16315979264550297614,1009173555023339013,16149909367054798655,208113369980543544,16285091079516980190,8267452289800601856,6853912095290941214,15195072909572719072,3310158912369483309,16442570920439767277,500426893030923760,3310307216322269919,9097836714863997465,3311408162881667584,2502842519175881868,14092290304446964558,712252914367590592,2179757418983121422,26506146363945184,7147636883307119944,16163425110011851574,3112092908570993537,16232630085458452542,496259217607418112,1017815844464418833,76000316854055136,72624819598775007,9290891053066617774,7376346098384715534,1021740429626151391,60763561820888674,17430619470075795486,9453673695018405165,13564288375253788128,3825848668970374112,16151315936194892536,5800502654511567233,396326602138815631,1972684071561715792,16122038040506932832,1080320617540734162,63332837232938514,1009105650835333390,16288957872910492417,9097304417896559124,1144662170573888290,4747372366710050304,16139770187224311582,9079787771178912241,17573059137442439143,3310935187224792365,16142024932348846317,9700505531820556495,2165077338039912603,216452070650371629,13891247450031091486,13990764234283097584,12912350315556495392,2450770595156088290,3684563666349388047,5840924697935822379,4782307331472024354,2378499846231286030,16225942658216952082,2173886371547439912,3649936593342374378,3326792238178167342,306263329761070658,1163582499287211563,64015778911085312,191333279992548]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_8 : List (List Nat) := [[w2,w4,w211,w0,w1],[w2,w4,w0,w17,w3,w94,w1],[w36,w2,w4,w0,w17,w3,w1],[w36,w2,w4,w0,w3,w1],[w265,w2,w4,w0,w3,w1],[w2,w4,w0,w17,w3,w110,w1],[w32,w2,w4,w0,w17,w3,w1],[w32,w2,w4,w0,w3,w1],[w8,w2,w4,w0,w17,w1],[w8,w2,w4,w0,w3,w1],[w2,w4,w0,w17,w1,w10],[w33,w2,w4,w0,w3,w1],[w33,w4,w0,w3,w1],[w303,w4,w0,w3,w1],[w2,w151,w4,w0,w3,w1],[w2,w151,w0,w3,w1],[w2,w4,w11,w0,w3,w1],[w2,w4,w11,w3,w1],[w284,w2,w4,w3,w1],[w147,w2,w4,w0,w3,w1],[w2,w370,w4,w0,w3,w1],[w2,w4,w53,w0,w3,w1],[w2,w4,w0,w17,w3,w1],[w8,w18,w2,w4,w0,w1],[w337,w2,w4,w0,w3,w1],[w2,w364,w4,w0,w3,w1],[w2,w4,w78,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_8 : LevelN true s14_T 7 s14_d_7_8 := levelStep_fast (nl := 690) (nx := s14_x_6) (decHints s14_P 962 [2306439129270858275,4486482567836664608,48252196544897536,17573854291391684267,18134776745523564077,2174641379819040992,1057059681391851935,2869320226207573472,16347818316115192590,16185424620211285495,18343688296697045334,16347994276943343149,5918257821977034764,16117005502603472207,306256563572529585,4756393987992977952,16069441613444685344,1309387549258485218,1009053711246361121,16214332094619193889,16086345440182546466,774542989943834594,14042218613061957602,18315570939470790144,17645911953546130402,6777846743527624237,16072787224587989727,16074177063541404146,16095634123315418098,3315070636029777650,11592021478154961380,2161657154416472609,2563356466493014239,19140427806540539,644823081048735778,1009013987544724191,16077297589461250530,16289288945667017186,63613637029334533,3395279691920379393,16491746309070965644,10003021999521078826,2585105634817864160,63613959688085710,9360192231735222206,788938639878627153,12633795286150422080,17900152607443787372,18383122813850864413,1964728341042947072,306315160656568758,3311953266848186372,17500969657798156239,16086862285267549695,289427089916912786,12889634460991242304,288248260497644256,16361856803325100100,16222262729702903365,1215987361287265840,8799455196125389572,4747657124954308913,16154416279413850372,11461729173318853873,278994744516820475,13429604475049360884,3314035659137293817,17582123606073335552,17753594617500098621,3312879552574740781,8514635296695946,16429206336358580708,7411504297873260545,17943431082262581471,18089212609798205,4901834208990739956,3667056272605446208,289426878392041003,1026906751875956800,278957383085002306,9609828898828574286,4820852101353832581,1013976429045547518,76682217536884240,17834165592876318990,16088247917752673319,9097306629174246305,16087985134473861954,11109813721003587474,16289236456839201511,17298573197996401905,16069694484536938541,15999586190952890562,17429526501316755938,16176405295367321801,3521832561470873120,1955228405175546080,2428033514571377691,2449995632192028640,17316305512020647136,76009036413303309,16072235300352562143,11037742148883448578,298930392801474]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7 : List (List Nat) := (s14_d_7_0 ++ (s14_d_7_1 ++ (s14_d_7_2 ++ (s14_d_7_3 ++ (s14_d_7_4 ++ (s14_d_7_5 ++ (s14_d_7_6 ++ (s14_d_7_7 ++ s14_d_7_8))))))))
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := (LevelN_append s14_l_7_0 (LevelN_append s14_l_7_1 (LevelN_append s14_l_7_2 (LevelN_append s14_l_7_3 (LevelN_append s14_l_7_4 (LevelN_append s14_l_7_5 (LevelN_append s14_l_7_6 (LevelN_append s14_l_7_7 s14_l_7_8))))))))
def s14_x_7 := toC16 s14_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_7 : 347 = s14_d_7.length := by decide +kernel
def s14_d_8 : List (List Nat) := [[w7,w2,w4,w0,w3,w1],[w13,w2,w4,w0,w3,w1],[w5,w2,w4,w0,w3,w1],[w2,w4,w0,w54,w3,w1],[w20,w2,w4,w0,w3,w1],[w15,w2,w4,w0,w3,w1],[w22,w2,w4,w0,w3,w1],[w2,w4,w0,w3,w95,w1],[w25,w2,w4,w0,w3,w1],[w101,w2,w4,w0,w3,w1],[w21,w2,w4,w0,w3,w1],[w2,w4,w0,w3,w1,w81],[w30,w2,w4,w0,w3,w1],[w55,w2,w4,w0,w3,w1],[w2,w16,w4,w0,w3,w1],[w19,w2,w4,w0,w3,w1],[w2,w56,w4,w0,w3,w1],[w97,w2,w4,w0,w3,w1],[w2,w77,w4,w0,w3,w1],[w60,w2,w4,w0,w3,w1],[w2,w4,w12,w0,w3,w1],[w2,w4,w0,w3,w132,w1],[w26,w2,w4,w0,w3,w1],[w72,w2,w4,w0,w3,w1],[w2,w4,w9,w0,w3,w1],[w2,w4,w0,w3,w1,w71],[w14,w2,w4,w0,w3,w1],[w62,w2,w4,w0,w3,w1],[w2,w4,w0,w17,w3,w1],[w2,w4,w0,w3,w1,w10],[w8,w2,w4,w0,w3,w1],[w18,w2,w4,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := levelStep_fast (nl := 347) (nx := s14_x_7) (decHints s14_P 1917 [4452741575479074395,3527300590005706539,3476667672458535849,1436844980866750751,1122310155882509391,17996936132836696571,17502596803438180800,17578101017522625408,1144181568064123856,3868787680006324479,793179651104770827,17357067710773279246,13093055598668155732,17343560349257511664,16552504472243145538,2446391327965017334,16336877132120548339,13096102059719824624,13307990639393570494,7420413731346510048,18180949209498848762,1008049264096501690,13740680714838126362,795745337192690416,17347495280130440783,18352927933235923962,12253730234366421771,3155349876647190507,13808281834031854015,13199877838041976306,17501753277633704928,13092776328353762061,16334759503897114032,6625042141568257016,8033279002116296203,3137868414839658232,11809205403146476302,3151377220862152235,12735142765193379598,13578084281928954594,16334755688453232368,16085820888780431153,15849823762038864976,12745954133453242047,796001273583612128,13897842418195151039,13897842419722936507,6776557884661821629,9192288368838488753,2085923981268153008,16883134631890833195,2226200928398413296,8265740925526674935,17802179146213916459,1004364224007106625,5695898001775738845,12731933492623372478,17689869959029540848,9102020574851424103,612342933910683422,795394445947213808,10465814947788012303,11389034520716176017,3362246177758491370,14964604128149037279,16072975301462631499,16887107363127865056,16072963000856677872,16072963275553153520,17346124941902345200,12892129832371859267,15416066766533604512,16113107517720956409,16109109734265182192,801269990653053424,16193801725944748814,795957417943806640,1012147792243637455,17356604321747103967,10489198512583073983,16188171268428626599,18074141702041352177,16124278991806930454,9231812434296223233,13010932260044816884,799090674675806384,5183851455742407727,12736163111984215759,795910059734343152,16075317184854426079,2456419026198789377,2158614132860781023,16122336009321045761,1808486728695069185,6565698028745758985,972500519340809712,16192430634900200944,2164832918733456050,11816177733633700026,17734730000831680991,196770661769060637,11544961048944697131,13902806323430289568,13897840147496873739,4591403043140599989,7705696204192080058,17447472081803080031,3886879098768844394,6579208329214680832,829258200420059995,16193011177084365582,12834680460573532065,2237041197697776447,1179800214579896509,15140531409288501529,16430008788905697092,797473443148848178,3132831823381860187,2157610209976512811,6569391833499955632,2159680644500943118,6851437244296261939,3102517847794776244,10600895970824650331,3593638551380680491,4746745583896163004,3390694895938917872,3143761793595388600,4908344025364422414,7274128914813750827,14922379256306540075,17358475925960875807,17501750901904137064,2161684455359218717,11020601939636674484,1206716603513024689,11605790541421912083,4746568264492793610,23044685933110718,6586780424009091375,11537759857480677934,1054370284616933130,16887278510307076619,5899502943439069872,1004836771690647207,1306570644420374938,4749677318092481969,17369005873348987123,12253716129959224605,4544520431892689201,16083112018383410622,5899515513566870609,16426287791644498765,5058725792429595483,2157517862813692206,1347497616445010421,17339316593371640619,2187590468780430877,1725123917415948511,4493318029273272338,10030788794236479,10662119249161428483,7052432635891769823,572716625852041989,15140521465241078432,6590562717083878384,5899485107038204383,7052356515116249214,7052364745741033223,7052403005414617786,60268573191035131,3114442221526388367,4662045880570014238,3360216060353778143,11833406324633334239,12204559985282378283,716329674499690254,17686162534382809578,16086479026539620125,1139684973193635953,5704700752124944634,16091219911270211247,1099417761042577713,3119353171329131258,12353900575526121951,13578879603443437099,3159026584056606946,16653732953128558382,11459442176572748255,2157411146585569073,3506617333074297072,3110283899128477440,5703033918445445150,4176105549445209596,9795556973845672116,4915113291321302852,16079458713510552207,6568924328557934465,4746559996911301087,17734944590371348264,5352354293305434034,7052403006469431114,3110626090011056379,17600826810740896927,16335512631077304349,80484865568067329,3326780366159712000,17753193044126870283,17573808471570524445,12698213553330334537,5693320144930709986,16093927662968068605,16097466349678167697,9653019378867894161,1365350108076482720,14928073742825430886,1233406438894456577,3110794500980727552,8205324337554191878,2157754990068888250,3155085930723737769,12745953988200565518,18036401837895115445,3110794309299743657,4942685072032675487,12997984417243679359,3111464263247153394,16476733662209860063,13766112037265989873,3034850139824970743,12249984818824847115,1114510028728172608,12251399959008992117,7646539742074634304,193806645290196779,12258229047842062506,18017317762814123684,17003462795263436528,18032417437719176143,11664218250216602148,11817517897374684158,11941957617982614943,11457430259563933327,16873613388907674184,13411150846350041778,811632041637311978,6577840427961893040,3118847220017743280,2160143728514122416,7130077232109364347,18062195866930182511,2159199073041662188,18063813877753374644,16882410898818381597,16072960801841552880,12330276244150987185,3362977118343573738,8284440930396123615,296855837036378735,18553324012134208,5517436209681669796,37343932068]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_x_8 := toC16 s14_d_8
theorem s14_n_8 : 32 = s14_d_8.length := rfl
def s14_d_9 : List (List Nat) := [[w2,w4,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_9 : LevelN true s14_T 9 s14_d_9 := levelStep_fast (nl := 32) (nx := s14_x_8) (decHints s14_P 40 [12534347960778709980,4559033979408347199,17706781140499510258,2259611799712127840,2297390029777991101,17365333787200704767,19723012207631]) s14_cfg s14_l_8 s14_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 10 := lowSearch s14_B s14_l_9 (by decide +kernel)

def stop_T : Nat := 590956920823590960
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,0,4),(3,7,15),(4,0,16),(5,12,44)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,10,[3,5,1,4,2],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,10,[3,5,1,4,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[5,12,15,18,19,36,48,59],[7,8,11,14,22,31,32,44,50,51,58])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,4096,32768,262144,524288,68719476736,281474976710656,576460752303423488]
def stop_QM : List Nat := [128,256,2048,16384,4194304,2147483648,4294967296,17592186044416,1125899906842624,2251799813685248,288230376151711744]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 2047 8 11 2048 (ofL [36046397799139329,131136]) (ofL [1152921504606846975,268435455]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w2,w4,w0,w3,w1,w435]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [192480]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17855787152885960655
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [7]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [15, 13]⟩, ⟨.not, [12]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 6) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130106__k13

theorem PEqualNP.Outside.V_meta_130106__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17855787152885960655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17855787152885960655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130106__k13.upper, PEqualNP.Outside.V_meta_130106__k13.lower⟩
