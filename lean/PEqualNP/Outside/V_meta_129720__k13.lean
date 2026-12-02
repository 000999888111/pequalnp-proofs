import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129720__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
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
    | c :: rest => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb c then some hs else
      match rest with
      | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some ((bif Nat.blt h n0 then h else c) :: hs') else none
      | [] => none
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
    | cons c rest =>
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb c
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbr
        cases rest with
        | nil => simp at hbr
        | cons h hs'' =>
          cases hi2 : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · simp [hi2] at hbr
          · exact hint_sound ht hn ho4 nk sub hi2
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm1OK T p0 p1 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm1OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt1
    have h0 : C.gates.countP isNot = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_direct {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_split_mono {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (h0 : T.testBit 0 = false)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hm : LowN false [0, 1, 2, 3, 4, 5] Tp V)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with hz | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hz g hg)
    obtain ⟨k, hk, run⟩ := physical hB' false C legal (fun _ => hno) (Or.inl h0) correct
    exact excludes hB hm k (by omega) (hTpEq ▸ run)
  · obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
    exact excludes hB hf k (by omega) (hTpEq ▸ run)
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xf0f0f0f0f0f0f0f0
def Jb : Nat := 0xffff0000ffff0000
def Jc : Nat := 0xcccccccccccccccc
def Jd : Nat := 0xff00ff00ff00ff00
def Je : Nat := 0xaaaaaaaaaaaaaaaa
def Jf : Nat := 0xffaaffaaffaaffaa
def Jg : Nat := 0xffffffff00000000
def Jh : Nat := 0xfff0fff0fff0fff0
def Ji : Nat := 0x00aa00aa00aa00aa
def Jj : Nat := 0xfafafafafafafafa
def Jk : Nat := 0x0f0a0f0a0f0a0f0a
def Jl : Nat := 0xffffff00ffffff00
def Jm : Nat := 0xfff00000fff00000
def Jn : Nat := 0xf0faf0faf0faf0fa
def Jo : Nat := 0x0a0a0a0a0a0a0a0a
def Jp : Nat := 0x3330333033303330
def Jq : Nat := 0xfffafffafffafffa
def Jr : Nat := 0xeeeeeeeeeeeeeeee
def Js : Nat := 0xf0f00000f0f00000
def Jt : Nat := 0xffa0ffa0ffa0ffa0
def Ju : Nat := 0x0000ffaa0000ffaa
def Jv : Nat := 0x0f0f00000f0f0000
def Jw : Nat := 0x0f000f000f000f00
def Jx : Nat := 0xcceecceecceeccee
def Jy : Nat := 0x00f000f000f000f0
def Jz : Nat := 0x00fa00fa00fa00fa
def JA : Nat := 0xffff0f00ffff0f00
def JB : Nat := 0xf3f0f3f0f3f0f3f0
def JC : Nat := 0xf0a0f0a0f0a0f0a0
def JD : Nat := 0x3300330033003300
def JE : Nat := 0xffccffccffccffcc
def JF : Nat := 0x0000fff00000fff0
def JG : Nat := 0xffffaaaaffffaaaa
def JH : Nat := 4294967040
def JI : Nat := 0xa0a0a0a0a0a0a0a0
def JJ : Nat := 0xffffffaaffffffaa
def JK : Nat := 0x5050505050505050
def JL : Nat := 0xcfcfcccccfcfcccc
def JM : Nat := 0xfcfcfcfcfcfcfcfc
def JN : Nat := 0x3030303030303030
def JO : Nat := 0xbbaabbaabbaabbaa
def JP : Nat := 0xafaaafaaafaaafaa
def JQ : Nat := 0xffff0f0affff0f0a
def JR : Nat := 0xccc0ccc0ccc0ccc0
def JS : Nat := 0xf050f050f050f050
def JT : Nat := 0xff50ff50ff50ff50
def JU : Nat := 0xffeeffeeffeeffee
def JV : Nat := 0xfffff0f0fffff0f0
def JW : Nat := 4294639610
def JX : Nat := 0x0000aaaa0000aaaa
def JY : Nat := 0x0000ff000000ff00
def JZ : Nat := 0x5555000055550000
def J0 : Nat := 0xff0aff0aff0aff0a
def J1 : Nat := 0x2222222222222222
def J2 : Nat := 0xffffcfcccccccccc
def J3 : Nat := 0x000a000a000a000a
def J4 : Nat := 0x3322332233223322
def J5 : Nat := 0xff0fff00ff0fff00
def J6 : Nat := 0xffaa0000ffaa0000
def J7 : Nat := 0x5500550055005500
def J8 : Nat := 0xaaaa0000aaaa0000
def J9 : Nat := 0xecececececececec
def Ka : Nat := 0xfff0f0f0fff0f0f0
def Kb : Nat := 0xfff0ff00fff0ff00
def Kc : Nat := 0xffff00aaffff00aa
def Kd : Nat := 0xffffccccffffcccc
def Ke : Nat := 0xfffffffff0f0f0f0
def Kf : Nat := 0x0000fffa0000fffa
def Kg : Nat := 0x5550555055505550
def Kh : Nat := 0xaaaaffaaaaaaffaa
def Ki : Nat := 4294967210
def Kj : Nat := 0x0050005000500050
def Kk : Nat := 0x00ee00ee00ee00ee
def Kl : Nat := 0x00f0f0f000f0f0f0
def Km : Nat := 0xe0e0e0e0e0e0e0e0
def Kn : Nat := 0xeeeecccceeeecccc
def Ko : Nat := 0xf2f2f2f2f2f2f2f2
def Kp : Nat := 0xf3f00000f3f00000
def Kq : Nat := 0xfcecfcecfcecfcec
def Kr : Nat := 0xff55ff00ff55ff00
def Ks : Nat := 0xffe0ffe0ffe0ffe0
def Kt : Nat := 0xfffa0000fffa0000
def Ku : Nat := 0x00ff00aa00ff00aa
def Kv : Nat := 0x33aa33aa33aa33aa
def Kw : Nat := 0xffa0fff0ffa0fff0
def Kx : Nat := 0xffaaaaaaffaaaaaa
def Ky : Nat := 0xffeeccccffeecccc
def Kz : Nat := 0x3332333233323332
def KA : Nat := 0xaaa0aaa0aaa0aaa0
def KB : Nat := 0xc0f0c0f0c0f0c0f0
def KC : Nat := 0xfaaafaaafaaafaaa
def KD : Nat := 0xff000000ff000000
def KE : Nat := 0xffee0000ffee0000
def KF : Nat := 730144440490
def KG : Nat := 0x0000f0f00000f0f0
def KH : Nat := 0x0000fafa0000fafa
def KI : Nat := 0x0055000000550000
def KJ : Nat := 0x00ff000000ff0000
def KK : Nat := 0x0e0e0e0e0e0e0e0e
def KL : Nat := 0x0f0e0f0e0f0e0f0e
def KM : Nat := 0x0f0f0f000f0f0f00
def KN : Nat := 0x3330330033303300
def KO : Nat := 0x5050f0f05050f0f0
def KP : Nat := 0xa0a0f0f0a0a0f0f0
def KQ : Nat := 0xaafaaafaaafaaafa
def KR : Nat := 0xafafaaaaafafaaaa
def KS : Nat := 0xf000f000f000f000
def KT : Nat := 0xf0aaf0aaf0aaf0aa
def KU : Nat := 0xf0f0fafaf0f0fafa
def KV : Nat := 0xf0f0fffaf0f0fffa
def KW : Nat := 0xf5f5f0f0f5f5f0f0
def KX : Nat := 0xfafa0000fafa0000
def KY : Nat := 0xff22ff22ff22ff22
def KZ : Nat := 0xff550000ff550000
def K0 : Nat := 0xffffffffff00ff00
def K1 : Nat := 4294905600
def K2 : Nat := 0x000f0000000f0000
def K3 : Nat := 0x0f0c0f0c0f0c0f0c
def K4 : Nat := 0x0f500f500f500f50
def K5 : Nat := 0x0faa0faa0faa0faa
def K6 : Nat := 0x0ff00ff00ff00ff0
def K7 : Nat := 0x30ba30ba30ba30ba
def K8 : Nat := 0x3333000033330000
def K9 : Nat := 0x3333330033333300
def Qa : Nat := 0xccceccceccceccce
def Qb : Nat := 0xd0d0d0d0d0d0d0d0
def Qc : Nat := 0xf0f0f0faf0f0f0fa
def Qd : Nat := 0xf0fa00aaf0fa00aa
def Qe : Nat := 0xf5f50000f5f50000
def Qf : Nat := 0xfafaf0f0fafaf0f0
def Qg : Nat := 0xffaaff00ffaaff00
def Qh : Nat := 0xffccccccffcccccc
def Qi : Nat := 0xfffcfffcfffcfffc
def Qj : Nat := 0xffff0a0affff0a0a
def Qk : Nat := 0xffffafaaffffafaa
def Ql : Nat := 4289396650
def Qm : Nat := 0x0030003000300030
def Qn : Nat := 0x0050f0f00050f0f0
def Qo : Nat := 0x0c4c0c4c0c4c0c4c
def Qp : Nat := 0x0f0f0a0a0f0f0a0a
def Qq : Nat := 0x0f0f0c0c0f0f0c0c
def Qr : Nat := 0x3030333030303330
def Qs : Nat := 0x3310331033103310
def Qt : Nat := 0x3311330033113300
def Qu : Nat := 0x5555550055555500
def Qv : Nat := 0xaaaafafaaaaafafa
def Qw : Nat := 0xafaf0000afaf0000
def Qx : Nat := 0xcccfcccccccfcccc
def Qy : Nat := 0xf0a0ffaaf0a0ffaa
def Qz : Nat := 0xf0f0fff0f0f0fff0
def QA : Nat := 0xf3f2f3f2f3f2f3f2
def QB : Nat := 0xfafaaaaafafaaaaa
def QC : Nat := 0xfcccfcccfcccfccc
def QD : Nat := 0xff000f00ff000f00
def QE : Nat := 0xff00ffaaff00ffaa
def QF : Nat := 0xff00fff0ff00fff0
def QG : Nat := 0xff05ff00ff05ff00
def QH : Nat := 0xfff50000fff50000
def QI : Nat := 0xfffc0000fffc0000
def QJ : Nat := 0xffffffffffaaffaa
def QK : Nat := 2863311530
def QL : Nat := 0x00000f0a00000f0a
def QN : Nat := 0x0000a0aa0000a0aa
def QO : Nat := 0x0000afaa0000afaa
def QP : Nat := 0x005a005a005a005a
def QQ : Nat := 0x00ff00ee00ee00ee
def QR : Nat := 0x00ff00ff00f000f0
def QS : Nat := 0x0330033003300330
def QT : Nat := 0x0505000005050000
def QU : Nat := 0x080a080a080a080a
def QV : Nat := 0x0a0a0f0a0a0a0f0a
def QW : Nat := 0x0b0a0b0a0b0a0b0a
def QX : Nat := 0x0f050f000f050f00
def QY : Nat := 0x0f0a0a0a0f0a0a0a
def QZ : Nat := 0x0f0affaa0f0affaa
def Q0 : Nat := 0x0f0f0f0a0f0f0f0a
def Q1 : Nat := 0x0f0f0f0f0f000f00
def Q2 : Nat := 0x0faf00aa0faf00aa
def Q3 : Nat := 0x1100110011001100
def Q4 : Nat := 0x3320332033203320
def Q5 : Nat := 0x33ba33ba33ba33ba
def Q6 : Nat := 0x5050000050500000
def Q7 : Nat := 0x5454545454545454
def Q8 : Nat := 0x5555444455554444
def Q9 : Nat := 0x5a5a5a5a5a5a5a5a
def Va : Nat := 0x5f505f505f505f50
def Vb : Nat := 0x5f5f00005f5f0000
def Vc : Nat := 0xa0a0aaaaa0a0aaaa
def Vd : Nat := 0xa0aaa0aaa0aaa0aa
def Ve : Nat := 0xaa00aa00aa00aa00
def Vf : Nat := 0xaaaa00aaaaaa00aa
def Vg : Nat := 0xaaaaaaaaffaaffaa
def Vh : Nat := 0xaaf0aaf0aaf0aaf0
def Vi : Nat := 0xafa0afa0afa0afa0
def Vj : Nat := 0xbabababababababa
def Vk : Nat := 0xc0c0ccccc0c0cccc
def Vl : Nat := 0xc0d0c0d0c0d0c0d0
def Vm : Nat := 0xcc40cc40cc40cc40
def Vn : Nat := 0xccccfcfcccccfcfc
def Vo : Nat := 0xcf45cc44cf45cc44
def Vp : Nat := 0xddccddccddccddcc
def Vq : Nat := 0xddddccccddddcccc
def Vr : Nat := 0xee00ee00ee00ee00
def Vs : Nat := 0xf0a0f0f0f0a0f0f0
def Vt : Nat := 0xf0e0f0e0f0e0f0e0
def Vu : Nat := 0xf0f0f000f0f0f000
def Vv : Nat := 0xf0f5f0f0f0f5f0f0
def Vw : Nat := 0xfc54fc54fc54fc54
def Vx : Nat := 0xfef0fef0fef0fef0
def Vy : Nat := 0xff30ff30ff30ff30
def Vz : Nat := 0xff50fff0ff50fff0
def VA : Nat := 0xffafff00ffafff00
def VB : Nat := 0xffd0ffd0ffd0ffd0
def VC : Nat := 0xfff0fffafff0fffa
def VD : Nat := 0xfff5ff00fff5ff00
def VE : Nat := 0xfff5fff0fff5fff0
def VF : Nat := 0xfffaf0f0fffaf0f0
def VG : Nat := 0xfffafffa00000000
def VH : Nat := 0xffff0f0000000000
def VI : Nat := 0xffff5500ffff5500
def VJ : Nat := 0xffffefeeeeeeeeee
def VK : Nat := 0xfffffafafffffafa
def VL : Nat := 0xffffff0affffff0a
def VM : Nat := 0xfffffffafffffffa
def VN : Nat := 0xffffffff0f000f00
def VO : Nat := 0xffffffffaaaaaaaa

def s0_T : Nat := 0x2e2e2e2e2e2e2e2e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[Je,Jc,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x6666666666666666
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[Je,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x06fe06fe06fe06fe
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (3840,3,[0,1],false) := mkSlice (w := 8) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(13107,3,[0,2,3],false),(21845,3,[1,2,3],false),(3840,3,[0,1],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_s_0,s2_s_1,s2_s_2,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32,64,128,512,1024]
def s2_QM : List Nat := [1,256,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 3 3 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[1,3,0,2,4]]
def s2_d_4 : List (List Nat) := [[Je,Jc,Jr,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [1]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 1 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[Je,Jc,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 1) (nx := s2_x_4) (decHints s2_P 5 [143620]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 1 = s2_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 0x02ae02ae02ae02ae
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(3855,3,[0,1,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5,7,9],[0,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32,128,512]
def s3_QM : List Nat := [1,16,64,256,1024,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1]]
def s3_d_4 : List (List Nat) := [[Je,Jc,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [1]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 1 = s3_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 0xacacacacacacacac
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[Je,Jc,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 1 = s4_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 0x001af3fa001af3fa
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (1431655765,5,[2,3,1,4],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (13369548,3,[0,2,4],false) := mkSlice (w := 2) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (50529027,3,[0,3,4],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_5 : SliceProp true s5_R s5_T (286331153,3,[2,3,4],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_6 : SliceProp true s5_R s5_T (2290649224,3,[4,3,2],true) := mkSlice (w := 3) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_7 : SliceProp true s5_R s5_T (3342336,3,[0,2],false) := mkSlice (w := 16) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(858993459,6,[0,2,3,4],false),(1431655765,5,[2,3,1,4],false),(3855,3,[0,3,1],false),(13369548,3,[0,2,4],false),(50529027,3,[0,3,4],false),(286331153,3,[2,3,4],false),(2290649224,3,[4,3,2],true),(3342336,3,[0,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,s5_s_1,s5_s_2,s5_s_3,s5_s_4,s5_s_5,s5_s_6,s5_s_7,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(6,[]),(1,[]),(2,[]),(5,[]),(3,[]),(4,[]),(0,[]),(0,[(1,0,1)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4,5,6,7,8,9,12,13,14,15,17,19,20],[0,2,10,11,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16,32,64,128,256,512,4096,8192,16384,32768,131072,524288,1048576]
def s5_QM : List Nat := [1,4,1024,2048,65536,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 9 9 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,3,2,4,5,6,8,7,16,11,180,109,194,15,38],[60,90,132,202,221,12,22,24,53,54,85,119,149,187,207,10],[13,14,17,32,44,48,49,68,70,82,96,105,113,134,228,26],[28,31,34,42,46,51,52,58,77,88,112,117,129,135,138,186],[189,219,226,295,9,18,19,23,27,29,30,35,36,37,40,41],[55,56,59,66,71,72,78,80,81,86,89,91,93,94,95,98],[107,121,128,130,131,139,144,145,152,154,159,160,163,168,176,182],[184,185,192,199,201,206,210,211,222,223,225,227,20,21,25,43],[45,47,61,62,64,69,75,79,83,84,87,92,97,99,103,110],[111,116,120,123,124,125,133,142,143,146,150,151,153,155,158,161],[164,165,169,170,171,172,174,175,177,179,181,183,195,203,204,220],[224,229,231,232,241,401,411,443,465,556,33,39,50,57,63,65],[73,74,101,104,106,114,115,118,122,126,127,136,140,148,156,157],[167,173,178,188,190,191,198,200,205,208,209,213,214,215,216,217],[218,233,234,258,281,291,292,294,434,531,534,547,554,67,76,100],[102,108,137,147,162,166,193,197,212,230,242,254,259,261,263,265],[270,290,296,307,310,312,313,314,318,319,323]]
def s5_d_3 : List (List Nat) := [[Ji,Kv,Ja,KE],[Jk,Jc,KE,Jh],[Jk,Kq,Jh,Jb],[Jk,Ky,Jh,Jb],[K4,Jc,Jf,Jm],[K7,Kv,Ja,Jb],[Je,JB,Ks,Jb],[Jc,Jn,Jf,Jm],[Jx,Jn,Jd,Jm],[Ja,Jf,0xffe0ccc0ffe0ccc0,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 10 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[0x0000ffe00000ffe0,Je,Jc,Ja,Ks],[0x0000ffec0000ffec,Je,Jc,Ja,Jt],[JF,J3,Jc,Ja,Jf],[JF,Jz,Je,Jc,Ja],[JF,Jk,Jc,Jf,Jh],[JF,Jp,Ja,Jf,Jh],[JF,Kz,Je,Ja,Jd],[JF,Je,Jc,Ja,Jt],[JF,Je,Jc,Ja,Kw],[JF,Je,Qa,Ja,Jd],[JF,Je,J9,Ja,Jd],[JF,Jc,JC,Jf,Jh],[JF,Jc,Ja,Jt,Jf],[J3,Jp,Ja,Jf,Jb],[J3,Jc,Ja,Kw,Jb],[J3,Jc,Ja,Jf,Jm],[0x000afffa000afffa,Je,Jc,Ja,Jd],[Qm,Je,JB,Jh,Jb],[0x0030333000303330,Je,Ja,Jh,Jb],[Kj,Jk,Jc,Jh,Jb],[Qn,Jk,Jc,Jd,Jb],[Qn,Jc,Jf,Jh,Jb],[KI,Jk,Jc,Jh,Jb],[QP,Jc,Ja,Jd,Jb],[QP,Jc,Ja,Jt,Jb],[Ji,Jy,Jp,Ja,Jb],[Ji,JN,Kv,Ja,Jb],[Ji,K7,JD,Ja,Jb],[Ji,Jp,Ja,Jd,Jm],[Ji,Kv,Ja,JU,Jb],[Ji,Q5,Ja,Jd,Jb],[Ji,Jc,JS,Jd,Jm],[Ji,Jc,JS,J5,Jb],[Ji,Jc,Qy,Ja,Jb],[Ji,Jc,Ja,Jd,Kt],[Ji,Jc,Ja,QG,Jb],[Ji,Jc,Ja,Kw,Jb],[Ji,Jc,Ja,Jf,Jm],[Ji,Jc,Ja,VA,Jb],[Ji,Jc,Jn,Jd,Jm],[Ji,Jc,Jn,J5,Jb],[Ji,Jx,Ja,Jd,Jm],[Ji,Jx,Ja,J5,Jb],[Ji,Vo,Ja,Jd,Jb],[Ji,JL,Js,Ja,Jd],[Ji,JL,Ja,J5,Jb],[Ji,Ja,Vw,JE,Jb],[Jy,Jx,Jn,Jd,Jb],[Kl,Jp,Je,Jh,Jb],[Jz,Jc,Km,Jd,Jb],[Jz,Jc,Ja,KY,Jb],[Jz,Jc,Ja,JT,Jb],[Jz,Jc,Ja,Kr,Jb],[Jz,Jc,Ja,Jt,Jb],[Jz,Jc,Ja,Qg,Jb],[Jz,Jx,Ja,Jd,Jb],[Jz,J9,Ja,Jd,Jb],[Jz,Kn,Ja,Jd,Jb],[QS,K6,Je,Ja,Jb],[QS,Je,Ja,Jh,Jb],[QU,Jr,JB,Jd,Jb],[Jo,Qs,Ja,Jd,Jb],[Jo,Qt,Ja,Jd,Jb],[Jo,Jr,JB,Jd,Jb],[Qo,JC,Jf,Jh,Jb],[Qo,Ja,Jt,Jf,Jb],[KK,Jc,Jf,Jh,Jb],[Jw,Jc,Ja,Jf,Kt],[QX,Jc,Ja,Jf,Jb],[Jk,J4,Jc,Jh,Jb],[Jk,Jp,Jf,Jh,Jb],[Jk,KO,Jc,Jd,Jb],[Jk,JR,Jf,Jh,Jb],[Jk,Jc,JC,Jh,Jb],[Jk,Jc,KT,Ja,Jb],[Jk,Jc,Ja,Jd,KE],[Jk,Jc,Ja,Jt,Jb],[Jk,Jc,Jn,Jf,Jb],[Jk,Jc,Jt,Jh,Jb],[Jk,Jc,J6,Jh,Jb],[Jk,Jc,Jf,Jm,Jh],[Jk,Jc,Jf,Jh,Jb],[Jk,Jc,JU,Jh,Jb],[Jk,Jx,Ja,Jd,Jb],[Jk,J9,Ja,Jd,Jb],[Jk,Kn,Ja,Jd,Jb],[Jk,Ja,Kq,Jd,Jb],[Jk,Ja,Jd,Ky,Jb],[KL,Jc,Jf,Jh,Jb],[Jv,Jc,Jn,Jf,Jb],[Jv,Jx,Jn,Jd,Jb],[K4,Jc,JC,Jf,Jb],[K4,Jc,Ja,Jf,Jb],[K4,Jc,Jf,Jh,Jb],[0x0f5a0f5a0f5a0f5a,Jc,Ja,Jd,Jb],[K6,Jp,Je,Ja,Jb],[JN,Je,Kp,JB,Jd],[0x3030330030303300,Je,Js,Ja,Jd],[Qr,Je,Js,Ja,Jd],[JD,Je,Ja,Ks,Jb],[JD,Jx,Ja,Jn,Jb],[JD,Jr,Ja,Jn,Jb],[Q4,Je,Ja,Ks,Jb],[J4,Jc,Ja,Jn,Jb],[0x3330000033300000,Je,Kp,JB,Jd],[KN,Je,Ja,Jd,Jm],[KN,Ja,Jf,Kb,Jb],[Jp,Je,Vh,Ja,Jb],[Jp,Je,KB,Jh,Jb],[Jp,Je,Ja,Kp,Jd],[Jp,Je,Ja,Jd,Jm],[Jp,Je,Ja,Jd,QH],[Jp,Je,Ja,Jt,Jb],[Jp,Je,Kp,JB,Jd],[Jp,Je,JB,Jd,Jm],[Jp,Je,Jd,Jm,Ka],[Jp,JO,Ja,Jh,Jb],[Jp,JC,Jf,Jh,Jb],[Jp,Ja,KC,Jh,Jb],[Jp,Ja,Jd,Jf,Jm],[Jp,Ja,Jt,Jf,Jb],[Jp,Ja,Kx,Jh,Jb],[Jp,Ja,Jf,Jm,Jh],[Jp,Ja,Jf,Jh,Jb],[Jp,JB,Jf,Jh,Jb],[Kz,Je,Ja,Jd,Jm],[Kz,Ja,Jf,Jh,Jb],[K9,Je,Ja,Jt,Jb],[0x3333332033333320,Je,Ja,Jt,Jb],[0x333a333a333a333a,Je,Ja,Jd,Jb],[Kv,Jc,Ja,Jn,Jb],[Kv,Jx,Ja,Jb],[Q5,Je,Ja,Jd,Jb],[KO,Jc,Jf,Jh,Jb],[0x555a555a555a555a,Jc,Ja,Jd,Jb],[Va,Jc,Ja,Jf,Jb],[0x5f5a5f5a5f5a5f5a,Jc,Ja,Jd,Jb],[KP,Jc,Jf,Jh,Jb],[Je,0xbbba3330bbba3330,Ja,Jd,Jb],[Je,JR,Ja,Jd,Kt],[Je,JR,Ja,Jf,Jm],[Je,Jc,Ja,Jd,0xfffa000afffa000a],[Je,Jc,Ja,KY,Jm],[Je,Jc,Jn,Jd,Jm],[Je,Jc,Ko,Jd,Jm],[Je,Jc,JB,0xf7f50000f7f50000,Jd],[Je,Jc,JB,Jt,Jb],[Je,Qa,Ja,Jd,Jm],[Je,Jx,Ja,Jd,Jm],[Je,Vo,Ja,Jd,Jb],[Je,Km,JB,Jd,Jb],[Je,0xe2e0e2e0e2e0e2e0,JB,Jd,Jb],[Je,Jr,Kp,JB,Jd],[Je,Ja,0xf3e0f3e0f3e0f3e0,Jd,Jb],[Kh,Jc,Ja,Jt,Jb],[Vi,Jc,Ja,Jf,Jb],[JP,Jc,Ja,Jt,Jb],[0xbba0bba0bba0bba0,JO,Jc,Ja,Jb],[JO,Jc,Ja,Jn,Jb],[JO,Jc,Ja,Jt,Jb],[JO,Jc,Ja,Jm,Jh],[Vl,Jc,Jf,Jh,Jb],[Vm,Ja,JT,Jf,Jb],[JR,JC,Jf,Jh,Jb],[JR,Ja,Jt,Jf,Jb],[JR,Ja,Jf,Jm],[JR,Ja,Jf,Jm,Jh],[Jc,Qb,Jf,Jh,Jb],[Jc,Km,Jf,Jh,Jb],[Jc,JC,Jn,Jf,Jb],[Jc,JC,Jf,Jm,Jh],[Jc,JC,Jf,Jh,Jb],[Jc,Vs,Jf,Jh,Jb],[Jc,KT,Ja,Jq,Jb],[Jc,Vt,Jf,Jh,Jb],[Jc,Js,Jn,Jd,KZ],[Jc,Js,Jn,Jf,Jb],[Jc,Ja,Qd,Jf,Jb],[Jc,Ja,Jn,JU,Jb],[Jc,Ja,0xf3f20000f3f20000,Jd,Jf],[Jc,Ja,Jd,0xff5aff5aff5aff5a,Jb],[Jc,Ja,J0,JT,Jb],[Jc,Ja,J0,Kr,Jb],[Jc,Ja,Vz,Jf,Jb],[Jc,Ja,Jt,Jf,Jm],[Jc,Ja,Jt,Jq,Jb],[Jc,Ja,Kw,Jf,Jb],[Jc,Ja,Kw,0xffaafffaffaafffa,Jb],[Jc,Ja,J6,Jf,Kb],[Jc,Ja,Jf,VB,Jb],[Jc,Ja,Jf,Ks,Jb],[Jc,Ja,Jf,KE,Jh],[Jc,Ja,Jf,Jm,Kb],[Jc,Ja,Jf,Jm,Jh],[Jc,Ja,Jf,Jh,QH],[Jc,Ja,Jf,Jh,Kt],[Jc,Ja,Jf,Jh,QI],[Jc,Ja,Jf,VD,Jb],[Jc,Ja,Jf,VE,Jb],[Jc,Ja,Ks,0xffeaffeaffeaffea,Jb],[Jc,Vv,Jf,Jh,Jb],[Jc,Jn,Jf,Jh,Jb],[Jc,Ko,Jf,Jh,Jb],[Jc,QA,Jf,Jh,Jb],[Jc,KW,Jf,Jh,Jb],[Jc,Qf,Jf,Jh,Jb],[Jc,Jf,Jm,Ka,Jh],[Jc,Jf,Jh,VF,Jb],[Qa,Ja,Jf,Jh,Jb],[Qx,Ja,Jf,Jh,Jb],[Jx,Js,Jn,Jd,Jb],[Jx,Ja,Qd,Jd,Jb],[Jx,Ja,Jn,JE,Jb],[Jx,Ja,Jn,JU,Jb],[Jx,Ja,Jf,Jh,Jb],[Jx,Jn,Jd,Jh,Jb],[JL,Js,Ja,Jd,Jf],[JL,Ja,Jf,Jh,Jb],[J9,Ja,Jf,Jh,Jb],[Kn,Ja,Jf,Jh,Jb],[JC,Kq,Jf,Jh,Jb],[KT,Ja,0xfceefceefceefcee,Jf,Jb],[Js,Ja,Jd,Jf,Ky],[Ja,Kq,Jt,Jf,Jb],[Ja,Kq,Jf,Jh,Jb],[Ja,Jf,Ky,Jh,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 10) (nx := s5_x_3) (decHints s5_P 45 [0x97c990f6c6c90b0f,0x04aba4cab4ca017c,0x043b3b1903b43b5c,0xbaa07c40944c055c,41210]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 226 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[KG,Je,JL,Ja,Jd],[JY,Jz,Je,Jc,Ja,Jb],[JY,Je,Jc,Ja,Qe,Jd],[JY,Je,Jc,Ja,KX,Jd],[JY,Je,Jc,Ja,Jt,Jb],[0x0000ffa00000ffa0,Je,Jc,Ja,Jt,Jb],[JF,J3,Je,Jc,Ja,Jd],[JF,Jy,Je,Jc,Ja,Jh],[JF,Jo,Je,Jc,Ja,Jd],[JF,Jp,Je,Ja,Jd],[JF,Jp,Je,Ja,Jd,Jh],[JF,JK,Je,Jc,Ja,Jd],[JF,Kg,Je,Jc,Ja,Jd],[JF,JI,Je,Jc,Ja,Jd],[JF,KA,Je,Jc,Ja,Jd],[JF,Je,Jc,Ja,Jj,Jd],[JF,Je,Jc,Ja,Jd,Jq],[JF,Je,Jc,Ja,Jf,Jh],[JF,Jc,Ja,Jf,Jh],[J3,Jk,Jc,Ja,Jf,Jb],[J3,Jp,Je,Ja,Jd,Jb],[J3,Kg,Jc,Ja,Jd,Jb],[J3,Je,Jc,Ja,Jd,Jm],[J3,Jc,Ja,Jf,Jh,Jb],[0x000a0a0a000a0a0a,Je,Jc,Jd,Ka,Jb],[0x000aaaaa000aaaaa,Je,Jc,Ja,Jd,Jm],[K2,Jp,Je,Ja,Jd,Jb],[K2,Jc,Ja,Jf,Jh,Jb],[Qm,Jp,Je,Ja,Jh,Jb],[Kj,Ji,Jc,Ja,Jd,Jb],[Kj,Jz,Jc,Ja,Jd,Jb],[Kj,Jw,Jc,Ja,Jf,Jb],[Kj,Jk,Jc,Ja,Jd,Jb],[Kj,Jc,Ja,Jf,Jh,Jb],[Qn,Jc,Ja,Jd,Jf,Jb],[KI,Jk,Jc,Ja,Jd,Jb],[KI,Jc,Ja,Jf,Jh,Jb],[0x00a0f0f000a0f0f0,Ji,Jc,Ja,Jd,Jb],[Ji,Jy,Jc,JS,Jd,Jb],[Ji,Jy,Jc,Ja,Jf,Jb],[Ji,Jy,Jc,Ja,Jh,Jb],[Ji,Jy,Jc,Jn,Jd,Jb],[Ji,Jy,Jx,Ja,Jd,Jb],[Ji,Jz,Jc,Ja,Jd,Jb],[Ji,QT,Jc,Ja,Jd,Jb],[Ji,0x0f0500000f050000,Jc,Ja,Jd,Jb],[Ji,Jk,Jc,Ja,Jd,Jb],[Ji,Jk,Jc,Ja,Jf,Jb],[Ji,Jv,Jc,JS,Jd,Jb],[Ji,Jv,Jc,Js,Ja,Jd],[Ji,Jv,Jc,Ja,J5,Jb],[Ji,Jv,Jc,Ja,Jf,Jb],[Ji,Jv,Jc,Jn,Jd,Jb],[Ji,Jv,Jx,Ja,Jd,Jb],[Ji,Jv,JL,Ja,Jd,Jb],[Ji,0x0faf00000faf0000,Jc,Ja,Jd,Jb],[Ji,Q2,Jc,Ja,Jd,Jb],[Ji,JN,JD,Ja,Jb],[Ji,K7,Jc,Ja,Jd,Jb],[Ji,JD,Jc,JS,Ja,Jb],[Ji,JD,Jc,Ja,Jn,Jb],[Ji,JD,Jx,Ja,Jb],[Ji,JD,Jr,Ja,Jb],[Ji,J4,Jc,Ja,Jb],[Ji,Jp,Je,Ja,Jd,Jb],[Ji,Jp,Ja,Jd,Jh,Jb],[Ji,Jp,Ja,Jd,Jb],[Ji,Kv,Jc,Ja,Jb],[Ji,Q6,Jc,Ja,Jd,Jb],[Ji,Q7,Jc,Ja,Jd,Jb],[Ji,Kg,Jc,Ja,Jd,Jb],[Ji,KP,Jc,Ja,Jd,Jb],[Ji,Je,Jc,Ja,Jd,Jm],[Ji,Je,Jc,Ja,J5,Jb],[Ji,Je,JL,Ja,Jd,Jb],[Ji,KQ,Jc,Ja,Jd,Jb],[Ji,Qw,Jc,Ja,Jd,Jb],[Ji,KR,Jc,Ja,Jd,Jb],[Ji,Vj,Jc,Ja,Jd,Jb],[Ji,JO,Jc,Ja,Jb],[Ji,Jc,0xf0500000f0500000,Ja,Jd,Jb],[Ji,Jc,JS,Js,Jd,Jb],[Ji,Jc,JS,Ja,JE,Jb],[Ji,Jc,JS,Jd,Jh,Jb],[Ji,Jc,JC,Ja,Jd,Jb],[Ji,Jc,JC,Ja,Jf,Jb],[Ji,Jc,Js,Ja,Jd,KZ],[Ji,Jc,Js,Ja,Jf,Jb],[Ji,Jc,Js,Jn,Jd,Jb],[Ji,Jc,Ja,0xf0fa0000f0fa0000,Jd,Jb],[Ji,Jc,Ja,Qd,Jd,Jb],[Ji,Jc,Ja,Jn,JE,Jb],[Ji,Jc,Ja,KW,Jd,Jb],[Ji,Jc,Ja,KX,Jd,Jb],[Ji,Jc,Ja,QB,Jd,Jb],[Ji,Jc,Ja,Vw,Jd,Jb],[Ji,Jc,Ja,Jd,JT,Jb],[Ji,Jc,Ja,Jd,Jm],[Ji,Jc,Ja,Jd,Jm,Jh],[Ji,Jc,Ja,Jd,0xfff5f0f0fff5f0f0,Jb],[Ji,Jc,Ja,Jd,Jq,Jb],[Ji,Jc,Ja,J5,Jb],[Ji,Jc,Ja,J6,Jf,Jb],[Ji,Jc,Ja,Jf,Jh,Jb],[Ji,Jc,Ja,JU,Jb],[Ji,Jc,Jn,Jd,Jh,Jb],[Ji,Jx,Js,Ja,Jd,Jb],[Ji,Jx,Ja,Jd,Jh,Jb],[Ji,Jx,Ja,JE,Jb],[Ji,Jx,Ja,JU,Jb],[Ji,JL,Ja,Jd,Jb],[Ji,Ja,JM,JE,Jb],[0x00af00aa00af00aa,Je,Jc,Ja,Jd,Jb],[0x00ba00ba00ba00ba,Je,Jc,Ja,Jd,Jb],[Kk,Jc,Ja,Jj,Jd,Jb],[Kk,Jc,Ja,Jf,Jb],[Jy,KK,Je,Jc,Jd,Jb],[Jy,Jk,Je,Jc,Jd,Jb],[Jy,Jk,Jc,Jd,Jf,Jb],[Jy,Jp,Je,Ja,Jd,Jb],[Jy,Jp,Je,Ja,Jh,Jb],[Jy,Je,Jc,Jn,Jd,Jb],[Jy,Je,Jc,Ko,Jd,Jb],[Jy,Je,Jx,Ja,Jd,Jb],[Jy,Jc,JC,Jd,Jf,Jb],[Jy,Jc,Ja,Jf,Jh,Jb],[Kl,Jo,Je,Jc,Jd,Jb],[Kl,0xaa0a0a0aaa0a0a0a,Je,Jc,Jd,Jb],[Kl,Je,0xaafafafaaafafafa,Jc,Jd,Jb],[Kl,Je,Jc,Jj,Jd,Jb],[Kl,Je,Jc,Jh,Jb],[0x00f0fff000f0fff0,Je,Jc,Ja,Jh,Jb],[0x00f200f200f200f2,Je,Jc,Ja,Jd,Jb],[0x00fa00aa00fa00aa,Je,Jc,Ja,Jd,Jb],[Jz,Jw,Je,Jc,Ja,Jb],[Jz,J1,Jc,Ja,Jd,Jb],[Jz,JK,Jc,Ja,Jd,Jb],[Jz,JZ,Jc,Ja,Jd,Jb],[Jz,JI,Jc,Ja,Jd,Jb],[Jz,J8,Jc,Ja,Jd,Jb],[Jz,Je,Jc,Ja,Jd,Jb],[Jz,Je,Jc,Ja,Jh,Jb],[Jz,Je,Jc,Ja,Jb,Jl],[Jz,Jc,Jr,Ja,Jd,Jb],[Jz,Jc,Ja,Jd,Jf,Jb],[Jz,Jc,Ja,Jf,Jb],[0x00fafafa00fafafa,Je,Jc,Ja,Jd,Jb],[KJ,Jp,Je,Ja,Jh,Jb],[QU,Je,Jc,JB,Jd,Jb],[Jo,Jw,Jc,Ja,Jf,Jb],[Jo,JD,Jr,Ja,Jd,Jb],[Jo,J4,Jc,Ja,Jd,Jb],[Jo,Jp,Je,Ja,Jd,Jb],[Jo,K9,Je,Ja,Jd,Jb],[Jo,Kg,Jc,Ja,Jd,Jb],[Jo,Q8,Jc,Ja,Jd,Jb],[Jo,Qu,Jc,Ja,Jd,Jb],[Jo,Je,KB,Jc,Jd,Jb],[Jo,Je,Jc,Ja,QD,Jb],[Jo,Je,Jc,Ja,Jd,Jm],[Jo,Je,Jc,Ja,QF,Jb],[Jo,Je,Jc,JB,Jd,Jb],[Jo,Je,Jc,Jd,Ka,Jb],[Jo,Je,Vn,Ja,Jd,Jb],[Jo,Je,JL,Ja,Jd,Jb],[Jo,Je,Ja,QC,Jd,Jb],[Jo,Je,Ja,Jd,Qh,Jb],[Jo,Qv,Jc,Ja,Jd,Jb],[Jo,Kh,Jc,Ja,Jd,Jb],[Jo,JP,Jc,Ja,Jd,Jb],[Jo,KR,Jc,Ja,Jd,Jb],[Jo,JO,Jc,Ja,Jd,Jb],[Jo,Jc,Vq,Ja,Jd,Jb],[Jo,Jc,Ja,KC,Jd,Jb],[Jo,Jc,Ja,Jd,JT,Jb],[Jo,Jc,Ja,Jd,Kr,Jb],[Jo,Jc,Ja,Jd,Kx,Jb],[Jo,Jc,Ja,Jd,JU,Jb],[Jo,Jc,Ja,Jf,Jh,Jb],[Jo,Jr,Ja,JM,Jd,Jb],[Jo,Jr,Ja,Jd,Jb,Kd],[QV,Je,Jc,Ja,Jd,Jb],[QV,Kh,Jc,Ja,Jd,Jb],[0x0a0afafa0a0afafa,Je,Jc,Ja,Jd,Jb],[0x0a0aff0a0a0aff0a,Je,Jc,Ja,Jd,Jb],[0x0afa0afa0afa0afa,Je,Jc,Ja,Jd,Jb],[QW,Je,Jc,Ja,Jd,Jb],[QW,JO,Jc,Ja,Jd,Jb],[Qo,JC,Ja,Jd,Jf,Jb],[0x0d0d0c0c0d0d0c0c,Je,Jc,Ja,Jd,Jb],[KK,Je,Jc,Jd,Jh,Jb],[KK,Jc,Ja,Jd,Jf,Jb],[Jw,Jk,Jc,Ja,Jf,Jb],[Jw,JK,Jc,Ja,Jf,Jb],[Jw,JI,Jc,Ja,Jf,Jb],[Jw,Je,KQ,Jc,Ja,Jb],[Jw,Je,Jc,Ja,J0,Jb],[Jw,Je,Jc,Ja,Jt,Jb],[Jw,Jc,JC,Ja,Jf,Jb],[Jw,Jc,Ja,Jj,Jf,Jb],[Jw,Jc,Ja,Jf,Jq,Jb],[QX,Je,Jc,Ja,Jd,Jb],[0x0f0a00000f0a0000,Jc,Ja,Jd,Jf,Jb],[QY,Je,Jc,Ja,Jd,Jb],[QY,Jc,Ja,Jd,Kx,Jb],[0x0f0a0f000f0a0f00,Je,Jc,Ja,Jd,Jb],[Jk,J1,Jc,Ja,Jd,Jb],[Jk,J4,Jc,Ja,Jd,Jb],[Jk,JK,Jc,Ja,Jd,Jb],[Jk,JZ,Jc,Ja,Jd,Jb],[Jk,JI,Jc,Ja,Jd,Jb],[Jk,J8,Jc,Ja,Jd,Jb],[Jk,Je,Jc,Ja,Jd,Jb],[Jk,Je,Jc,Jd,Jh,Jb],[Jk,Je,Jc,Jf,Jh,Jb],[Jk,JP,Jc,Ja,Jd,Jb],[Jk,Jc,Jr,Ja,Jd,Jb],[Jk,Jc,JC,Ja,Jd,Jb],[Jk,Jc,Ja,Jd,J6,Jb],[Jk,Jc,Ja,Jd,Jf,Jb],[Jk,Jc,Ja,Jd,JU,Jb],[Jk,Jc,Ja,Jf,Jh,Jb],[Jk,Jc,Jd,Jf,Jh,Jb],[Jk,Jc,Jf,Jh,Jb],[QZ,Je,Jc,Ja,Jd,Jb],[QZ,Jc,Ja,Jd,Jf,Jb],[KL,Je,Jc,Ja,Jd,Jb],[KL,Jc,Ja,Jd,Jf,Jb],[Jv,Jp,Je,Ja,Jd,Jb],[Jv,Je,Jc,Jn,Jd,Jb],[Jv,Je,Jc,Ko,Jd,Jb],[Jv,Je,Jx,Ja,Jd,Jb],[Jv,Jc,Js,Ja,Jd,Jf],[Jv,Jc,Ja,Jf,Jh,Jb],[Jv,JL,Ja,Jd,Jf,Jb],[Qq,Je,JL,Ja,Jd,Jb],[Qq,Je,Jr,Ja,Jd,Jb],[KM,JK,Je,Jc,Jd,Jb],[KM,Je,Jc,Jj,Jd,Jb],[0x0f0ff0f00f0ff0f0,Je,Jc,Ja,Jd],[0x0f5f00000f5f0000,Jc,Ja,Jd,Jf,Jb],[Q2,Je,Jc,Ja,Jd,Jb],[K6,Je,Jc,Ja,Jh,Jb],[K6,Je,Jc,Ja,Jb],[J1,Je,Jc,Ja,Jd,Jm],[J1,Jc,Ja,Jf,Jh,Jb],[0x22f222f222f222f2,Je,Jc,Ja,Jd,Jb],[0x2a0a2a0a2a0a2a0a,Je,KB,Jc,Jd,Jb],[0x2f2f22222f2f2222,Je,Jc,Ja,Jd,Jb],[JN,JD,Je,Ja,Jh,Jb],[JN,Je,Ja,JB,Jd,Jb],[JN,Je,JB,Jd,Jb],[JN,Jc,Ja,Jf,Jh,Jb],[Qr,Je,Ja,Qz,Jd,Jb],[Qr,Je,Ja,Jd,Jb],[K7,Je,Jc,Ja,Jd,Jb],[JD,Jp,Je,Ja,Jh,Jb],[JD,Je,Jc,Ja,Jn,Jb],[JD,Je,Jc,Ja,Jt,Jb],[JD,Je,Jc,Ja,Jm,Jh],[JD,Je,Km,Ja,Jd,Jb],[JD,Je,Jr,Ja,Jh,Jb],[Qs,Je,Ja,Jd,JT,Jb],[Qs,Je,Ja,Jd,Jb],[Qt,Je,Ja,Jd,Kr,Jb],[Qt,Je,Ja,Jd,Jb],[Q4,Je,Jc,Ja,Jt,Jb],[J4,Je,Jc,Ja,Jh,Jb],[J4,Jc,Ja,Jf,Jh,Jb],[KN,Je,Js,Ja,Jd,Jb],[KN,Je,Ja,Jd,Kb,Jb],[KN,Je,Ja,Jd,Jb],[Jp,J7,Je,Ja,Jh,Jb],[Jp,JI,Je,Ja,Jd,Jb],[Jp,KA,Je,Ja,Jd,Jb],[Jp,J8,Je,Ja,Jd,Jb],[Jp,Je,Jc,Ja,Jd,Jm],[Jp,Je,0xcccf0000cccf0000,Ja,Jd,Jb],[Jp,Je,KS,Ja,Jh,Jb],[Jp,Je,Js,Ja,Jd,Jb],[Jp,Je,Ja,JB,Jd,Jb],[Jp,Je,Ja,KD,Jh,Jb],[Jp,Je,Ja,Jd,Jm],[Jp,Je,Ja,Jd,Jm,Jh],[Jp,Je,Ja,Jd,Jm,Jb],[Jp,Je,Ja,Jd,Jh,Jb],[Jp,Je,Ja,Jd,Jb],[Jp,Je,Ja,Jf,Jh,Jb],[Jp,Je,Ja,JE,Jh,Jb],[Jp,Je,JB,Jd,Jh,Jb],[Jp,Je,JB,Jd,Jb],[Jp,Jc,Ja,Jf,Jh,Jb],[Jp,Ja,Jd,Jf,Jh,Jb],[Jp,Ja,Jd,Jf,Jb],[Jp,Ja,Jf,Jh,Jb],[Kz,Je,Ja,Jd,Jh,Jb],[Kz,Je,Ja,Jd,Jb],[Kz,Ja,Jd,Jf,Jb],[K9,JI,Je,Ja,Jd,Jb],[0x3b0a3b0a3b0a3b0a,Je,Jc,Ja,Jd,Jb],[JK,0x50fa50fa50fa50fa,Jc,Ja,Jd,Jb],[JK,Jc,Ja,Jn,Jd,Jb],[JK,Jc,Ja,Jd,J0,Jb],[JK,Jc,Ja,Jf,Jh,Jb],[KO,Je,Jc,Jd,Jh,Jb],[KO,Jc,Ja,Jd,Jf,Jb],[0x5050fafa5050fafa,Jc,Ja,Jj,Jd,Jb],[0x5050ff505050ff50,Je,Jc,Ja,Jd,Jb],[J7,Je,Jc,Ja,Jm,Jh],[Kg,Je,JR,Ja,Jd,Jb],[Kg,Je,Jc,Ja,Jd,Jm],[Kg,Jc,Ja,Jf,Jh,Jb],[0x5550fff05550fff0,Je,Jc,Ja,Jd,Jb],[JZ,Jc,Ja,Jn,Jd,Jb],[JZ,Jc,Ja,Jd,J0,Jb],[JZ,Jc,Ja,Jf,Jh,Jb],[Q9,Jc,Ja,Jj,Jd,Jb],[Q9,Jc,Ja,Jd,Jb],[0x5f0a5f0a5f0a5f0a,Jc,Ja,Jd,Jf,Jb],[Va,Je,Jc,Ja,Jd,Jb],[Vb,Jc,Ja,Jd,Jf,Jb],[0x5f5f4c4c5f5f4c4c,Je,Jc,Ja,Jd,Jb],[0x5f5f5f005f5f5f00,Je,Jc,Ja,Jd,Jb],[JI,Je,Jc,JB,Jd,Jb],[JI,Kh,Jc,Ja,Jd,Jb],[JI,JP,Jc,Ja,Jd,Jb],[JI,JO,Jc,Ja,Jd,Jb],[JI,Jc,Ja,Jd,Jq,Jb],[JI,Jc,Ja,Jf,Jh,Jb],[Vc,Je,JL,Ja,Jd,Jb],[0xa0a0f0a0a0a0f0a0,Kh,Jc,Ja,Jd,Jb],[KP,Je,Jc,Jd,Jh,Jb],[KP,Jc,Ja,Jd,Jf,Jb],[0xa0a0ffa0a0a0ffa0,Je,Jc,Ja,Jd,Jb],[0xa2a0a2a0a2a0a2a0,Je,Jc,JB,Jd,Jb],[KA,Je,Jc,Ja,Jd,Jm],[KA,Jc,Ja,Jd,Jq,Jb],[KA,Jc,Ja,Jf,Jh,Jb],[0xaaa0fff0aaa0fff0,Je,Jc,Ja,Jd,Jb],[J8,Jc,Ja,Jd,Jq,Jb],[J8,Jc,Ja,Jf,Jh,Jb],[Je,Vh,Jc,Ja,Jh,Jb],[Je,KQ,Jc,Ja,Jh,Jb],[Je,Vi,Jc,Ja,Jd,Jb],[Je,KR,Vk,Ja,Jd,Jb],[Je,0xafafaf00afafaf00,Jc,Ja,Jd,Jb],[Je,0xb3a0b3a0b3a0b3a0,Jc,Ja,Jd,Jb],[Je,JO,Jc,Ja,Jh,Jb],[Je,KB,Jc,Jh,Jb],[Je,Vm,Ja,Jd,JT,Jb],[Je,JR,Ja,Jd,Jm],[Je,JR,Ja,Jd,Jm,Jh],[Je,JR,Ja,Jd,Jq,Jb],[Je,JR,Ja,Jf,Jh,Jb],[Je,Jc,Qb,Jd,Jh,Jb],[Je,Jc,0xddd0ddd0ddd0ddd0,Ja,Jd,Jb],[Je,Jc,Km,Jd,Jh,Jb],[Je,Jc,Jr,Ja,Jd,Jm],[Je,Jc,JS,Jd,Jh,Jb],[Je,Jc,JC,Jd,Jh,Jb],[Je,Jc,JC,Jf,Jh,Jb],[Je,Jc,Qy,Ja,Jd,Jb],[Je,Jc,KT,Ja,Jf,Jb],[Je,Jc,Js,Ja,0xf0f0ff00f0f0ff00,Jd],[Je,Jc,Js,Ja,Qz,Jd],[Je,Jc,Js,Jn,Jd,Jb],[Je,Jc,Js,Ko,Jd,Jb],[Je,Jc,Vu,Jj,Jd,Jb],[Je,Jc,Ja,Qd,Jd,Jb],[Je,Jc,Ja,Jn,JE,Jb],[Je,Jc,Ja,0xf2f22222f2f22222,Jd,Jb],[Je,Jc,Ja,Kp,JB,Jd],[Je,Jc,Ja,Kp,Jd],[Je,Jc,Ja,QA,Jd,Jb],[Je,Jc,Ja,Qe,Jd,Kd],[Je,Jc,Ja,0xf5f5c4c4f5f5c4c4,Jd,Jb],[Je,Jc,Ja,0xf5f5f4f4f5f5f4f4,Jd,Jb],[Je,Jc,Ja,0xf5f5f500f5f5f500,Jd,Jb],[Je,Jc,Ja,0xf5f5f5f0f5f5f5f0,Jd,Jb],[Je,Jc,Ja,0xfa0afa0afa0afa0a,Jd,Jb],[Je,Jc,Ja,KC,Jh,Jb],[Je,Jc,Ja,0xfafa00fafafa00fa,Jd,Jb],[Je,Jc,Ja,0xfafa0a0afafa0a0a,Jd,Jb],[Je,Jc,Ja,0xfafafa00fafafa00,Jd,Jb],[Je,Jc,Ja,Jj,QD,Jb],[Je,Jc,Ja,Jj,Jd,Jm],[Je,Jc,Ja,Jj,QF,Jb],[Je,Jc,Ja,JM,Jd,Jm],[Je,Jc,Ja,Jd,QG,Jb],[Je,Jc,Ja,Jd,0xff0a0a0aff0a0a0a,Jb],[Je,Jc,Ja,Jd,0xff0eff0eff0eff0e,Jb],[Je,Jc,Ja,Jd,0xff50ff00ff50ff00,Jb],[Je,Jc,Ja,Jd,JT,Jb],[Je,Jc,Ja,Jd,Vz,Jb],[Je,Jc,Ja,Jd,0xff54ff54ff54ff54,Jb],[Je,Jc,Ja,Jd,0xff5fff00ff5fff00,Jb],[Je,Jc,Ja,Jd,Kw,Jb],[Je,Jc,Ja,Jd,Jf,Jm],[Je,Jc,Ja,Jd,VA,Jb],[Je,Jc,Ja,Jd,VB,Jb],[Je,Jc,Ja,Jd,Ks,Jb],[Je,Jc,Ja,Jd,KE],[Je,Jc,Ja,Jd,Jm],[Je,Jc,Ja,Jd,Jm,Kb],[Je,Jc,Ja,Jd,Jm,Jh],[Je,Jc,Ja,Jd,Jm,0xfffaaaaafffaaaaa],[Je,Jc,Ja,Jd,Jm,Jq],[Je,Jc,Ja,Jd,Jm,0xfffcccccfffccccc],[Je,Jc,Ja,Jd,Jm,Qi],[Je,Jc,Ja,Jd,Jh,QH],[Je,Jc,Ja,Jd,Jh,Kt],[Je,Jc,Ja,Jd,Jh,QI],[Je,Jc,Ja,Jd,0xfff2fff2fff2fff2,Jb],[Je,Jc,Ja,Jd,VD,Jb],[Je,Jc,Ja,Jd,VE,Jb],[Je,Jc,Ja,Jd,Kt],[Je,Jc,Ja,Jd,0xfffaff00fffaff00,Jb],[Je,Jc,Ja,Jd,0xfffafff0fffafff0,Jb],[Je,Jc,Ja,Jd,QI],[Je,Jc,Ja,QG,Jb],[Je,Jc,Ja,J0,Jh,Jb],[Je,Jc,Ja,J5,Jh,Jb],[Je,Jc,Ja,KY,Jh,Jb],[Je,Jc,Ja,Jt,JE,Jb],[Je,Jc,Ja,Jt,0xffecffecffecffec,Jb],[Je,Jc,Ja,Jt,Jh,Jb],[Je,Jc,Ja,Jt,Jb,Kd],[Je,Jc,Ja,Jt,Jb,Jl],[Je,Jc,Ja,Jt,Jb,0xffffffa0ffffffa0],[Je,Jc,Ja,Kw,Jb],[Je,Jc,Ja,Kx,Jh,Jb],[Je,Jc,Ja,Qg,Jh,Jb],[Je,Jc,Ja,Jf,Jm,Jh],[Je,Jc,Ja,Jf,Kb,Jb],[Je,Jc,Ja,Jf,Jh,Jb],[Je,Jc,Ja,JE,Jm,Jh],[Je,Jc,Ja,Ks,Jb],[Je,Jc,Ja,JU,Jh,Jb],[Je,Jc,Jn,Jd,Jh,Jb],[Je,Jc,Ko,Jd,Jh,Jb],[Je,Jc,Kp,JB,Jd],[Je,Jc,KW,Jd,Jh,Jb],[Je,Jc,Qf,Jd,Jh,Jb],[Je,Jc,Jj,Jd,Ka,Jb],[Je,Jc,Jd,Jm,Ka],[Je,Jc,Jd,Jm,Ka,Jh],[Je,Jc,Jd,Ka,0xfffafafafffafafa,Jb],[Je,Qa,Ja,Jd,Jh,Jb],[Je,Qx,Ja,Jd,Jh,Jb],[Je,Qx,Ja,Jd,Jb],[Je,Jx,Js,Ja,Jd,Jb],[Je,Jx,Ja,Jd,Jh,Jb],[Je,0xcdcdcccccdcdcccc,Ja,Jd,Jb],[Je,JL,Js,Ja,Jd],[Je,JL,Ja,Jd,J5,Jb],[Je,JL,Ja,Jd,Jh,Jb],[Je,JL,Ja,Jd,Jb],[Je,J9,Ja,Jd,Jh,Jb],[Je,J9,Ja,Jd,Jb,Jl],[Je,0xececfcfcececfcfc,Ja,Jd,Jb],[Je,Kn,Ja,Jd,Jh,Jb],[Je,Jr,Js,Ja,Jd,Kd],[Je,Jr,Ja,JB,Jd,Jb],[Je,Jr,JB,Jd,Jb],[Je,0xefefccccefefcccc,Ja,Jd,Jb],[Je,Js,Ja,Jd,Qh],[Je,Ja,QC,Jh,Jb],[Je,Ja,Kq,Jd,Jb],[Je,Ja,JM,JE,Jh,Jb],[Je,Ja,Jd,0xffcfccccffcfcccc,Jb],[Je,Ja,Jd,Ky,Jb],[Je,Ja,Qh,Jh,Jb],[Qw,Jc,Ja,Jd,Jf,Jb],[0xb0a0b0a0b0a0b0a0,JO,Jc,Ja,Jd,Jb],[JO,Jc,Ja,Jh,Jb],[Vl,Jc,Ja,Jd,Jf,Jb],[JR,Ja,Jf,Jh,Jb],[Jc,Jx,Ja,Jn,Jd,Jb],[Jc,Qb,Ja,Jd,Jf,Jb],[Jc,Km,Ja,Jd,Jf,Jb],[Jc,Km,Jj,Jd,Jb],[Jc,Jr,Ja,Jn,Jd,Jb],[Jc,Jr,Ja,Jd,J0,Jb],[Jc,Jr,Ja,Jf,Jh,Jb],[Jc,JS,Ja,Jn,Jd,Jb],[Jc,JS,Ja,Jd,Jf,Jb],[Jc,0xf0a00000f0a00000,Ja,Jd,Jf,Jb],[Jc,JC,Ja,Jd,Jf,Jb],[Jc,JC,Ja,Jd,Jq,Jb],[Jc,JC,Ja,Jt,Jf,Jb],[Jc,JC,Ja,Jf,Jh,Jb],[Jc,JC,Jd,Jf,Jh,Jb],[Jc,JC,Jf,Jh,Jb],[Jc,Vs,Ja,Jd,Jf,Jb],[Jc,Qy,Ja,Jd,Jf,Jb],[Jc,KT,Ja,Jf,Jb],[Jc,Vt,Ja,Jd,Jf,Jb],[Jc,Js,Ja,Jd,J6,Jf],[Jc,Js,Ja,Jf,Kb,Jb],[Jc,Js,Ja,Jf,Jh,Jb],[Jc,Ja,0xf0f50000f0f50000,Jd,Jf,Jb],[Jc,Ja,Vv,Jd,Jf,Jb],[Jc,Ja,Jn,Jd,KZ,Jb],[Jc,Ja,Jn,Jd,Jf,Jb],[Jc,Ja,Jn,Jf,Jb],[Jc,Ja,Ko,Jd,Jf,Jb],[Jc,Ja,QA,Jd,Jf,Jb],[Jc,Ja,0xf5a0f5a0f5a0f5a0,Jd,Jf,Jb],[Jc,Ja,Qe,Jd,Jf,Jb],[Jc,Ja,KW,Jd,Jf,Jb],[Jc,Ja,0xfa50fa50fa50fa50,Jj,Jd,Jb],[Jc,Ja,KC,Jh,Jb],[Jc,Ja,KX,Jd,Jf,Jb],[Jc,Ja,Qf,Jd,Jf,Jb],[Jc,Ja,Jj,Jd,KY,Jb],[Jc,Ja,Jj,Jd,JT,Jb],[Jc,Ja,Jj,Jd,Kr,Jb],[Jc,Ja,Jj,Jd,Jt,Jb],[Jc,Ja,Jj,Jd,Qg,Jb],[Jc,Ja,Jj,Jt,Jb],[Jc,Ja,Jj,Jf,Jh,Jb],[Jc,Ja,JM,Jf,Jh,Jb],[Jc,Ja,Jd,J0,Jf,Jb],[Jc,Ja,Jd,JT,Jf,Jb],[Jc,Ja,Jd,JT,Jq,Jb],[Jc,Ja,Jd,Jt,Jf,Jb],[Jc,Ja,Jd,J6,Jq,Jb],[Jc,Ja,Jd,Jf,0xffaf0000ffaf0000,Jb],[Jc,Ja,Jd,Jf,KE],[Jc,Ja,Jd,Jf,Jm],[Jc,Ja,Jd,Jf,Jm,Jh],[Jc,Ja,Jd,Jf,Kt],[Jc,Ja,Jd,Jf,Kt,Jb],[Jc,Ja,Jd,Jf,VF,Jb],[Jc,Ja,Vy,Jf,Jb],[Jc,Ja,JT,Jf,Jb],[Jc,Ja,Kr,Jf,Jb],[Jc,Ja,Jt,Jf,Jh,Jb],[Jc,Ja,Jt,Jf,Jb],[Jc,Ja,J6,Jf,Jh,Jb],[Jc,Ja,Kx,Jh,Jb],[Jc,Ja,Jf,JU,Jh,Jb],[Jc,Ja,Jf,Jm,Jh],[Jc,Ja,Jf,Jm,Jh,Jb],[Jc,Ja,Jf,Kb,Jb],[Jc,Ja,Jf,Jh,Jq,Jb],[Jc,Ja,Jf,Jh,Qi,Jb],[Jc,Ja,Jf,Jh,Jb],[Jx,Ja,Jn,Jd,Jb],[Jx,Ja,Jj,Jd,Jb],[Jx,Ja,Jd,Jf,Jb],[JL,Ja,Jd,Jf,Jb],[J9,Ja,Jj,Jd,Jb],[J9,Ja,Jd,Jf,Jb],[Kn,Ja,Jj,Jd,Jb],[Kn,Ja,Jd,Jf,Jb],[JC,Ja,Kq,Jd,Jf,Jb],[Ja,Kq,Jd,Jf,Jb],[Ja,Jd,J6,Jf,Ky,Jb],[Ja,Jd,Jf,Ky,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 226) (nx := s5_x_4) (decHints s5_P 1155 [0x3f313f13102be0df,0xb0f6c0ca0a0f34f1,0xc8b9aab3bf5fab99,0xffbe1fa24f5c14f6,0xd2f39fd5fbb75f30,0xb427fb3f4afcbf5f,0x4d8b5af0c020acbb,0xf5d30b5d35f78f5b,0x6ff9f6de0ff0f073,0xd3154f056d17f3cf,0x194f61f394f61f07,0xe1f0305f9c059c45,0xf8d10142febdb41f,0x0ad4525fbc042f25,0x11f510564f45dbeb,0x1ba2f111f015001f,0x1401411b419f1410,0x14101fd4014045f4,0x08f21f7d07bd80df,0x4b0a2f19f407d515,0xd2f49f54f050101f,0xf40164f0536f19d2,0x4179f304531f4159,0xf63f60f63f40f53f,0x51012c9b40f47f53,0x31fac018f50151f0,0xd044f501321f8b9d,0xfe3f0109c141fbca,0x1012c409d31013b3,0x0f47fac3b3f57f10,0x9b018f541e3f57f6,0xbd50410d3f414104,0x5010101051f10db1,0x8f0b0417d6b41014,0xf5b071f102d0f022,0x38f81f84f48f8c74,0xfe2f01013cd10ab1,0xa1f01c2f40a1f4a4,0xfa9fdc50f99f4202,0x0158f068f1403291,0xfb2fd4f6bb4f4b4f,0x050b30366f030556,0x0dd103bf50343f03,0x22ffb12f0c2fb1f4,0xedfcecfb32f6bc1f,0xec30e4f02f6b4e0f,0xfb1f02f0bec0fb5d,0x1f6ded5df4fc4fd1,0xf4142f015f4035cf,0x1020102f3f70f0f3,0xf216f2bf0288fcc0,0x52f0d0133fc3f006,0x5f59f600fa5f152f,0x9bf076f226f23f44,0x105dc1516bf41f2f,0x04226f323f091f10,0xb8f4b1f086fdbf42,0x62f62f565f7b0a8f,0xfc8f88ff8fcc08bf,0x1f72f85f28f82fd0,0x62fbb0c7b92f95f2,0x72fd8f0185fb5f4d,0x0fc4fe8f0b5f17b5,0x53b2d20f6c92fbb1,0x50f99f409f50120f,0x1fc5f073f2c5f56f,0x5f0afa9f0108b14c,0x05b2f0148c50f3ce,0xf0166f0113f0126f,0x1b2f004fc2f2b123,0x5f17f0121e5f13f0,0x020d5f2b226f013e,0x56f65fc5f1af3d01,0x0196f0200f040403,0x29f30f0cc6fb6f1c,0xb201d6f02133f1c4,0x40f63f52f98f8d00,0x1409c1021c8f0d2c,0xf5010101073f1010,0xf1b9f64f9d054f17,0xf02052026bf40483,0x0c34f2d0c8ba8f93,0x0129f37f075f427f,0x13c41a3f02101d9f,0x409c10101044f103,0x49262f42b04c206f,0xcc0f4c0df27bf09f,0x64e9f20321ccb307,0xd2fb3f20490f255f,0xfd8f1d46f16f0c3f,0x0295f2af021af10a,0x31025afa0f39f4af,0xdbf3f5049f141e3f,0x214104f20270feb0,0xf1021413d5254b0f,0xf003f5a4f10f2fa1,0x025202cc02025246,0xf010102d0f020202,0xb9f76fa5f04abf23,0xf469fd1fa6f7b86f,0xb9f2c41b9bb6f0c6,0x1214d6f183f533f0,0x4fd6f02c45f4cd12,0xf2b10b030530514b,0x6af0bfb068f87f35,0x8fa6f58f67fec78f,0x4fe6f5bf4bf6bece,0x03ebf8df6f17f011,0x7f07f183f5d4f43f,0x53f3cf9fa3f0cbf7,0xe1f79f3fd2c01b3f,0x9fdbf1c3f042f63f,0x2f8f03c0afa3f308,0x074f105b171f1af0,0xf7f2b438f8c84f2b,0x01010135b1503030,0x9d8b010e4f1c9f01,0x144f3bf37f72f93f,0x3c101096f10103af,0x2bf4f00b10f69fdd,0x7af3fb2b024fbbf3,0x2f0282fedf0f3af0,0xf0c9f83f415f07f0,0xaff1fe6f92fb6fc6,0x3f0cbf3b8fcbbbf2,0xf7b037f32b6b20f9,0xd3f408b36b0b7bd9,0xf125f60f61f57f1b,0x005f10e3f94f1394,0x4f48f121f3f070f1,0xf103d81f1412f150,0xaf67f32f587f0322,0x7ffc17af01532f16,263]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 560 = s5_d_5.length := rfl
def s5_d_6_0 : List (List Nat) := [[KG,Jo,Je,Jc,Ja,Jd,Jb],[KG,Jv,Je,Jc,Ja,Jd],[KG,Je,Jc,Ja,Jj,Jd,Jb],[KH,Je,Jc,Ja,Jj,Jd,Jb],[JY,Jo,Je,Jc,Ja,Jd,Jb],[JY,JK,Je,Jc,Ja,Jd,Jb],[JY,JI,Je,Jc,Ja,Jd,Jb],[JY,Je,Jc,Js,Ja,Jd],[JY,Je,Jc,Ja,Jj,Jd,Jb],[JF,Je,Jc,Ja,Jd],[JF,Je,Jc,Ja,Jd,Jh],[J3,Je,Jc,Ja,Jd,Jh,Jb],[K2,Je,Jc,Ja,Jd,Jh,Jb],[K2,Je,Jc,Ja,Jd,Jb],[Qm,Je,Jc,Ja,Jd,Jb],[Kj,Je,Jc,Ja,Jd,Jb],[Kj,Jc,Ja,Jd,Jf,Jb],[KI,Je,Jc,Ja,Jd,Jb],[KI,Jc,Ja,Jd,Jf,Jb],[Ji,Jy,Je,Jc,Ja,Jd,Jb],[Ji,Jy,Jc,Ja,Jd,Jb],[Ji,Jv,Je,Jc,Ja,Jd,Jb],[Ji,Jv,Jc,Ja,Jd,Jb],[Ji,JN,Je,Jc,Ja,Jd,Jb],[Ji,JN,Jc,Ja,Jd,Jb],[Ji,JD,Je,Jc,Ja,Jb],[Ji,JD,Jc,Ja,Jb],[Ji,JK,Jc,Ja,Jd,Jb],[Ji,JZ,Jc,Ja,Jd,Jb],[Ji,Je,Jc,Js,Ja,Jd,Jb],[Ji,Je,Jc,Ja,JM,Jd,Jb],[Ji,Je,Jc,Ja,Jd,Jh,Jb],[Ji,Je,Jc,Ja,JE,Jb],[Ji,0xcc44cc44cc44cc44,Ja,Jd,Jb],[Ji,Jc,Jx,Ja,Jd,Jb],[Ji,Jc,Jr,Ja,Jd,Jb],[Ji,Jc,JS,Ja,Jd,Jb],[Ji,Jc,Js,Ja,Jd,Jb],[Ji,Jc,Ja,Jn,Jd,Jb],[Ji,Jc,Ja,Jj,Jd,Jb],[Ji,Jc,Ja,JM,Jd,Jb],[Ji,Jc,Ja,Jd,KZ,Jb],[Ji,Jc,Ja,Jd,Jf,Jb],[Ji,Jc,Ja,Jd,Jh,Jb],[Ji,Jc,Ja,Jd,Jb],[Ji,Jc,Ja,Jf,Jb],[Ji,Jc,Ja,JE,Jb],[Ji,Jx,Ja,Jd,Jb],[0x00aaaaaa00aaaaaa,Jc,Ja,Jd,Jb],[Kk,Je,Jc,Ja,Jd,Jb],[0x00f0000000f00000,Je,Jc,Ja,Jd,Jb],[Jy,Jo,Je,Jc,Ja,Jd,Jb],[Jy,Jw,Je,Jc,Ja,Jb],[Jy,J1,Je,Jc,Ja,Jd,Jb],[Jy,0xaa0aaa0aaa0aaa0a,Je,Jc,Ja,Jd,Jb],[Jy,Je,KQ,Jc,Ja,Jd,Jb],[Jy,Je,Jc,Jr,Ja,Jd,Jb],[Jy,Je,Jc,Ja,Jj,Jd,Jb],[Jy,Je,Jc,Ja,Jd,Jf,Jb],[Jy,Je,Jc,Ja,Jd,Jh,Jb],[Jy,Je,Jc,Ja,Jd,Jb],[Jy,Je,Jc,Ja,Jh,Jb],[Jy,Jc,Ja,Jd,Jf,Jb],[Kl,Je,Jc,Ja,Jd,Jb],[Kl,Je,Jc,Jd,Jb],[Jz,Je,Jc,Ja,Jj,Jd,Jb],[Jz,Je,Jc,Ja,Jd,Jb],[0x00fc00fc00fc00fc,Je,Jc,Ja,Jd,Jb],[KJ,Jo,Je,Jc,Ja,Jd,Jb],[KJ,Je,Jc,Ja,Jj,Jd,Jb],[KJ,Je,Jc,Ja,Jh,Jb],[0x0303000003030000,Je,Jc,Ja,Jd,Jb],[QT,Je,Jc,Ja,Jd,Jb],[Jo,Jw,Je,Jc,Ja,Jd,Jb],[Jo,Jv,Je,Jc,Ja,Jd,Jb],[Jo,JN,Je,Jc,Ja,Jd,Jb],[Jo,JD,Je,Jc,Ja,Jd,Jb],[Jo,K8,Je,Jc,Ja,Jd,Jb],[Jo,JK,Jc,Ja,Jd,Jb],[Jo,JZ,Jc,Ja,Jd,Jb],[Jo,Je,Jc,KS,Ja,Jd,Jb],[Jo,Je,Jc,Js,Ja,Jd,Jb],[Jo,Je,Jc,Ja,JM,Jd,Jb],[Jo,Je,Jc,Ja,KD,Jd,Jb],[Jo,Je,Jc,Ja,Jd,JE,Jb],[Jo,Je,Jc,Ja,Jd,Jh,Jb],[Jo,Je,Jc,Ja,Jd,Jb,Kd],[Jo,Je,Jc,Ja,Jd,Jb,JV],[Jo,Je,Jc,Ja,Jd,Jb,Jl],[Jo,Jc,Jr,Ja,Jd,Jb],[Jo,Jc,Ja,Jd,Jf,Jb],[0x0a0aaaaa0a0aaaaa,Je,Jc,Js,Ja,Jd,Jb],[0x0aaa0aaa0aaa0aaa,Jc,Ja,Jd,Jb],[KK,Je,Jc,Ja,Jd,Jb],[Jw,JK,Je,Jc,Ja,Jd,Jb],[Jw,JI,Je,Jc,Ja,Jd,Jb],[Jw,Je,Jc,Ja,Jj,Jd,Jb],[Jw,Je,Jc,Ja,Jf,Jb],[Jw,Jc,Ja,Jf,Jb],[Jk,Je,Jc,Ja,Jd,Jf,Jb],[Jk,Je,Jc,Ja,Jd,Jb],[Jk,Jc,Ja,Jd,Jf,Jb],[Jv,J1,Je,Jc,Ja,Jd,Jb],[Jv,Vc,Je,Jc,Ja,Jd,Jb],[Jv,Je,KR,Jc,Ja,Jd,Jb],[Jv,Je,Vk,Ja,Jd,Jb],[Jv,Je,Jc,JL,Ja,Jd,Jb],[Jv,Je,Jc,Jr,Ja,Jd,Jb],[Jv,Je,Jc,Js,Ja,Jd],[Jv,Je,Jc,Ja,Jj,Jd,Jb],[Jv,Je,Jc,Ja,JM,Jd,Jb],[Jv,Je,Jc,Ja,Jd,J5,Jb],[Jv,Je,Jc,Ja,Jd,Jf,Jb],[Jv,Je,Jc,Ja,Jd,Jh,Jb],[Jv,Je,Jc,Ja,Jd,Jb],[Jv,Je,JL,Ja,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_0 : LevelN true s5_T 6 s5_d_6_0 := levelStep_fast (nl := 560) (nx := s5_x_5) (decHints s5_P 1000 [0xfa6f433f73f932df,0x190f08f0df259f76,0x1dfb81df781df713,0xfa0d6f3bbf012198,0x1df30651df31c31d,0x571df471df5c05d4,0xbbab4c0681df1031,0xdb7fd91df14f7ccb,0xf24f3b34fc0fd0f4,0xb1df8c1df99a0fb0,0x48c2a1df01da1dff,0x09c1df3b6de0ff0f,0x01f11fd91dfea1df,0xf202ac1df0231302,0xb1a7f212160210b7,0x2df412df0f1df124,0x1f131f8d812df002,0xdfef1df1202024b4,0xc154f01122df06f1,0x4f382f7b61c30109,0xf18f0ad4bbdac4be,0xf2af0df3bcbcac64,0xbe1f32ee0df00f0d,0xfeb48f35bec0d4fd,0x0c38f5b28f74f084,0x801df3cdcd45f71f,0x51052bf313f4f501,0x4a01df010481f050,0x3bf010141491fed1,0x1df381f0cca4f4dc,0xdd4b0d045019cf53,0x78fdd0241df301fb,0x1df3bc1df03c1fdb,0xdd35f320671df297,0xdf1b1f53056161fc,0x7ff61dffb1df0cc1,0xf0c4f1bfda7f313c,0x14148a71df4d1f58,0x6e1df0503030101d,0x54540dc00f505053,0x91f053ae1df0501d,0x1dfde1df301d5454,0xcc02f5050ee1dfde,0xf05f94ff1f4b0d03,0x1f25f3b8f28f6b64,0xcdcd32f0fc6b15ff,0xde1dfd22df6e1df3,0xf102df002dfde1df,0xf3a4f4bf5050ff1d,0xbd1b074f15f18fa8,0xf323e22df13eb42f,0xd1b031505021702d,0x50188f5305db5bfb,0xf1f030ff1df3075f,0x22df0332feb9d6bf,0xcfd0ee1df002df3f,0x8f65f51f4b1b12fa,0xf00d1b3e7ffd05fa,0x398f52fbcbcb4f68,0xf1d101030102df30,0xf5b0fc61f122f0a1,0xd002f4bf400f0155,0x4f22dfd22df375f1,0xad65f504dcc8f545,0x05454340384f0b8f,0x0606313095f5485f,0x0237fcf0df022b06,0xf321292f31ff0df2,0xfa5f20414131f51d,0xf2ac31c7f313481d,0x63130272fbc2d0e8,0x010f6206f51df020,0x2d0eaf13e7f2d092,0x0f206313acf8fb5f,0x9f7bf2a2f02020f3,0x10bd1c2f013a2f00,0xfd2f20210301008f,0xde2f16f1c2f8bfb2,0x06fd5ff5fe5f29fb,0x201202036063134c,0x6010d7f10239f020,0x1dfd81df20dc1df1,0x9fd9f09b3db120ca,0x69f4e6f201036f37,0x86f0b481431df327,0x41df232010f2fabf,0x123207f63731df16,0x481df53ff6f23fcf,0x1012781dfb6f443f,0x463f20e81df389f6,0xf40f40120f96fc6f,0x6f13f42c0310da1d,0xf03f71df017c23f4,0x3202056f350f081d,0xdf19bf66f4281df0,0x0f250ff2f89f4be1,0x2df30eaf31010244,0x2c03f40f502df040,0x1df414032123236f,0xa5f83fc9f42020f8,0xf061df8b231841df,0x13127fa3f053e41d,0x1dfc7f03d5f0e9f3,0xf068b36fe9f27f37,0xf31ff9f3c8f1dfe7,0x3e3f61f123030393,0x20230101460f057f,0xf3d4af160f2aff3f,0x10e8fd3f5af47f51,0x70f035deaf093f10,0x67fdf1dfc3f0f1df,0xff8f87f77febf3af,0xf61f51f41f170f93,0xe0df012101df9c04,0x1df1324251df212f,0x02d7f024161df216,0xf0ec1df624141602,0x201020137131cd97,0x0131371f02fc1df0,0xf00d1df5b271df12,0x1302de0dffbfea1d,0x0251df1202d7f023,0x0dfec1df202fc1df,233279]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_1 : List (List Nat) := [[Jv,Jc,Ja,Jd,Jf,Jb],[Qp,Je,Jc,Ja,Jd,Jb],[Qq,Je,Jc,Ja,Jd,Jb],[KM,Je,Jc,Ja,Jd,Jb],[0x1010101010101010,Je,Jc,Ja,Jd,Jb],[0x1111000011110000,Je,Jc,Ja,Jd,Jb],[J1,Je,Jc,Js,Ja,Jd,Jb],[J1,Je,Jc,Ja,Jd,Jh,Jb],[J1,Jc,Ja,Jj,Jd,Jb],[J1,Jc,Ja,Jd,Jf,Jb],[0x3030000030300000,Je,Jc,Ja,Jd,Jb],[JN,JD,Je,Ja,Jd,Jb],[JN,Je,Jc,Ja,Jd,Jh,Jb],[JN,Je,Ja,JM,Jd,Jb],[JN,Je,Ja,Jd,Jb,Kd],[JN,Jc,Ja,Jd,Jf,Jb],[0x3232323232323232,Je,Jc,Ja,Jd,Jb],[JD,JI,Je,Jc,Ja,Jd,Jb],[JD,Je,Jc,Ja,Jh,Jb],[JD,Je,Jr,Ja,Jd,Jb],[J4,Je,Jc,Ja,Jd,Jb],[J4,Jc,Ja,Jd,Jf,Jb],[Jp,Je,Jc,Ja,Jd,Jh,Jb],[Jp,Je,Jc,Ja,Jd,Jb],[Jp,Je,Ja,Jd,Jh,Jb],[Jp,Je,Ja,Jd,Jb],[K8,Je,Jc,Js,Ja,Jd],[K8,Je,Ja,JM,Jd,Jb],[K9,Je,Ja,Jd,Jb],[Q6,Je,Jc,Ja,Jd,Jb],[JK,Je,0xaf00af00af00af00,Jc,Ja,Jd,Jb],[JK,Je,Jc,Ja,Jd,JT,Jb],[JK,Je,Jc,Ja,Jd,Jh,Jb],[JK,Je,Jc,Ja,Jd,Jb],[JK,Je,Jc,Ja,Jd,Jb,Jl],[JK,Jc,Ja,Jj,Jd,Jb],[JK,Jc,Ja,Jd,Jf,Jb],[KO,Je,Jc,Ja,Jd,Jb],[0x50f050f050f050f0,Je,Jc,Ja,Jd,Jb],[Q7,Je,Jc,Ja,Jd,Jb],[J7,Je,Jc,Ja,Jh,Jb],[Kg,Je,Jc,Ja,Jd,Jh,Jb],[Kg,Je,Jc,Ja,Jd,Jb],[JZ,Je,Jc,Ja,Jd,Kr,Jb],[JZ,Je,Jc,Ja,Jd,Jh,Jb],[JZ,Je,Jc,Ja,Jd,Jb],[JZ,Jc,Ja,Jj,Jd,Jb],[JZ,Jc,Ja,Jd,Jf,Jb],[Q8,Je,Jc,Ja,Jd,Jb],[0x5555505055555050,Je,Jc,Ja,Jd,Jb],[Qu,Je,Jc,Ja,Jd,Jb],[0x5f005f005f005f00,Je,Jc,Ja,Jb],[Vb,Je,Jc,Ja,Jd,Jb],[0x88aa88aa88aa88aa,Jc,Ja,Jd,Jb],[JI,Je,Jc,Ja,Jd,JE,Jb],[JI,Je,Jc,Ja,Jd,Jh,Jb],[JI,Je,Jc,Ja,Jd,Jb,Kd],[JI,Je,Jc,Ja,Jd,Jb,Jl],[JI,Jc,Ja,Jj,Jd,Jb],[JI,Jc,Ja,Jd,Jf,Jb],[KP,Je,Jc,Ja,Jd,Jb],[Vd,Jc,Ja,Jd,Jb],[0xa0f0a0f0a0f0a0f0,Je,Jc,Ja,Jd,Jb],[KA,Je,Jc,Ja,Jd,Jh,Jb],[J8,Je,Jc,Ja,JM,Jd,Jb],[J8,Je,Jc,Ja,Jd,Jh,Jb],[J8,Jc,Ja,Jj,Jd,Jb],[J8,Jc,Ja,Jd,Jf,Jb],[Vf,Jc,Ja,Jd,Jb],[0xaaaa0a0aaaaa0a0a,Jc,Ja,Jd,Jb],[Je,Qv,Jc,Ja,Jd,Jb],[Je,Kh,Jc,Ja,Jd,Jb],[Je,KQ,Jc,Ja,Jd,Jb],[Je,JP,Jc,Ja,Jd,Jb],[Je,Qw,Jc,Ja,Jd,Jb],[Je,KR,Jc,Ja,Jd,Jb],[Je,Vj,Jc,Ja,Jd,Jb],[Je,JO,Jc,Ja,Jd,Jb],[Je,KB,Jc,Ja,Jd,Jb],[Je,KB,Jc,Jd,Jb],[Je,JR,Ja,Jd,Jh,Jb],[Je,Jc,Jx,Ja,Jd,Jb],[Je,Jc,0xccfcccfcccfcccfc,Ja,Jd,Jb],[Je,Jc,0xcececececececece,Ja,Jd,Jb],[Je,Jc,0xcfcf0000cfcf0000,Ja,Jd,Jb],[Je,Jc,JL,Ja,Jd,Jb],[Je,Jc,Qb,Ja,Jd,Jb],[Je,Jc,0xdcdcdcdcdcdcdcdc,Ja,Jd,Jb],[Je,Jc,0xdddd0000dddd0000,Ja,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_1 : LevelN true s5_T 6 s5_d_6_1 := levelStep_fast (nl := 560) (nx := s5_x_5) (decHints s5_P 817 [0x032df3f0df0932df,0xfbf097f7f1df1c3f,0xf03130103135b97f,0x0105f0df6d7f4f0d,0x0df7f0df03130602,0x052021616525416f,0xdf31771df2b71df1,0xf10fa1dfb61df0c1,0xdf140cfc61df5a1d,0xf142b02df1210df0,0x0cf07e1df202dfb2,0x1080f10520102af1,0xaf81f01401df1cf0,0x25010218af2cf028,0xf010102d7f020105,0x2312cf010101f12d,0xf3361df071751205,0x01df012c41dff41d,0xdf63e1df461df04b,0xf4cf8af045cf0561,0xd1df7d1df031c01d,0xf0d01df91f5f2f18,0xf003f102e71df15c,0xf302df1411df01a1,0x3af1511df0504e1d,0x1dfc21df020a1f10,0x0501d11df014cf92,0xf21f4cfa21df0101,0xf68ff21dfd21df7c,0xf11dfe0f1b11df9a,0x39f6cf10f72f10f0,0x0fb0faaf521dfbaf,0x0b21df121df101fa,0x46f1a11dfe11df05,0x1dfb4f58fe21df10,0x021df72fcaf010c1,0xcf052020602de0df,0x120091df2109bf18,0x6310c02df13a7fdd,0xf21631acf061df21,0xdf0131320a7f2114,0x02df36f0df616261,0x2df412df13c2f12c,0xbacf1e1df0101002,0x20291df63234af18,0xdf6503032bcfccf3,0xc7f0b1f162010391,0xf9af03e51df02e7f,0xff0f1041df32d31d,0x10a7f12024fecfdc,0xf101010c4f13f120,0xf7a1df2451df2c1d,0x2021031441dfb51d,0x12d02df016103120,0x0551df602df12e5f,0x5af1441df01122df,0x056f102181df1010,0x66f102381df10202,0xf20491df20103030,0x10b1df010323941d,0x841dfdaf02d1df40,0xa11df4051df151df,0x41df033b1df01bb2,0x1df034b1df3d1dfa,0x541df132df8cf6b4,0x2012dfe02df641df,0x232df18bf051df36,0x41df300bffaf3103,0xf27f151df941df07,0x1df63202360f051d,0x206b1df591df204d,0x2451dfc1f551df61,0xf1daf02010631303,0xfb11df4951dfa51d,0x5d1df6161c0f851d,0xf48b1dfbcf3c1df0,0xdfd51df141dfaa1d,0x32df1302c11dfc51,0x1df3f02dfb31df23,0xdf3432df03229fc5,0xdfd51df030ccfa02,0x3f1203030347fc51,0x0d6f1d41df013203,0x3012e4f121099f12,0xf37ff51df1021c10,0x20109b13079fe41d,0x29d1df121fb1e1df,0xe1fe6f160791df20,0xf1210262f1010312,0x717102d8f10372f4,0xf12ed0150bf41df1,0xf12313461df01817,0xdf12561df02020ab,0xdfa61df561df0001,0xcaf0dcf961df45e1,0x61df861df060680f,0x0141201010531057,0x2025414145360601,0x10512024d7f20131,0xf67e1df323216010,0x52561b61df20891d,0x0010202020102502]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_2 : List (List Nat) := [[Je,Jc,Vq,Ja,Jd,Jb],[Je,Jc,Km,Ja,Jd,Jb],[Je,Jc,J9,Ja,Jd,Jb],[Je,Jc,0xeeee0000eeee0000,Ja,Jd,Jb],[Je,Jc,Kn,Ja,Jd,Jb],[Je,Jc,Jr,Js,Ja,Jd,Jb],[Je,Jc,Jr,Ja,Jd,Jh,Jb],[Je,Jc,KS,Ja,Jj,Jd,Jb],[Je,Jc,KS,Ja,Jh,Jb],[Je,Jc,JS,Ja,Jd,Jb],[Je,Jc,JC,Ja,Jd,Jf,Jb],[Je,Jc,JC,Ja,Jd,Jb],[Je,Jc,Js,Ja,QB,Jd,Jb],[Je,Jc,Js,Ja,Jj,Jd,Jb],[Je,Jc,Js,Ja,KD,Jd],[Je,Jc,Js,Ja,Jd,Jf,Jb],[Je,Jc,Js,Ja,Jd,Kb,Jb],[Je,Jc,Js,Ja,Jd,Jh,Jb],[Je,Jc,Js,Ja,Jd,Jb],[Je,Jc,Js,Ja,Jd,Kd],[Je,Jc,Js,Ja,Jd,JV],[Je,Jc,0xf0f000f0f0f000f0,Ja,Jd,Jb],[Je,Jc,0xf0f05050f0f05050,Ja,Jd,Jb],[Je,Jc,0xf0f0a0a0f0f0a0a0,Ja,Jd,Jb],[Je,Jc,0xf0f0c0c0f0f0c0c0,Ja,Jd,Jb],[Je,Jc,Vu,Ja,Jd,Jb],[Je,Jc,Ja,KU,Jd,Jb],[Je,Jc,Ja,Qz,Jd,Jb],[Je,Jc,Ja,Jn,Jd,Jb],[Je,Jc,Ja,Ko,Jd,Jb],[Je,Jc,Ja,JB,Jd,Jb],[Je,Jc,Ja,0xf5f0f5f0f5f0f5f0,Jd,Jb],[Je,Jc,Ja,Qe,Jd,Jb],[Je,Jc,Ja,KW,Jd,Jb],[Je,Jc,Ja,0xfa00fa00fa00fa00,Jj,Jd,Jb],[Je,Jc,Ja,KC,Jd,Jb],[Je,Jc,Ja,0xfaf0faf0faf0faf0,Jd,Jb],[Je,Jc,Ja,KX,Jj,Jd,Jb],[Je,Jc,Ja,KX,Jd,Jb],[Je,Jc,Ja,QB,Jd,Jb],[Je,Jc,Ja,Qf,Jd,Jb],[Je,Jc,Ja,Jj,KD,Jd,Jb],[Je,Jc,Ja,Jj,Jd,Jh,Jb],[Je,Jc,Ja,Jj,Jd,Jb],[Je,Jc,Ja,Jj,Jd,Jb,JV],[Je,Jc,Ja,Jj,Jd,Jb,Jl],[Je,Jc,Ja,0xfcfc0000fcfc0000,Jd,Jb],[Je,Jc,Ja,0xfcfcccccfcfccccc,Jd,Jb],[Je,Jc,Ja,JM,Jd,Jh,Jb],[Je,Jc,Ja,0xfefefefefefefefe,Jd,Jb],[Je,Jc,Ja,KD,Jh,Jb],[Je,Jc,Ja,QD,Jb],[Je,Jc,Ja,Jd,J0,Jb],[Je,Jc,Ja,Jd,0xff0f0000ff0f0000,Jb],[Je,Jc,Ja,Jd,J5,Jb],[Je,Jc,Ja,Jd,KY,Jb],[Je,Jc,Ja,Jd,Vy,Jb],[Je,Jc,Ja,Jd,JT,Jb],[Je,Jc,Ja,Jd,KZ,Jb],[Je,Jc,Ja,Jd,Kr,Jb],[Je,Jc,Ja,Jd,Jt,Jb],[Je,Jc,Ja,Jd,J6,Jf,Jb],[Je,Jc,Ja,Jd,J6,Jb],[Je,Jc,Ja,Jd,Kx,Jb],[Je,Jc,Ja,Jd,Qg,Jb],[Je,Jc,Ja,Jd,Jf,Jh,Jb],[Je,Jc,Ja,Jd,Jf,Jb],[Je,Jc,Ja,Jd,JU,Jb],[Je,Jc,Ja,Jd,Jm],[Je,Jc,Ja,Jd,Jm,Jh],[Je,Jc,Ja,Jd,Jm,Jh,Jb],[Je,Jc,Ja,Jd,Jm,Jb],[Je,Jc,Ja,Jd,Ka,Jb],[Je,Jc,Ja,Jd,Kb,Jb],[Je,Jc,Ja,Jd,Jh,Jq,Jb],[Je,Jc,Ja,Jd,Jh,Qi,Jb],[Je,Jc,Ja,Jd,Jh,Jb],[Je,Jc,Ja,Jd,Jq,Jb],[Je,Jc,Ja,Jd,Qi,Jb],[Je,Jc,Ja,QF,Jb],[Je,Jc,Ja,Jt,Jb],[Je,Jc,Ja,Jf,Jh,Jb],[Je,Jc,Ja,JE,Jh,Jb],[Je,Jc,JB,Jd,Jb],[Je,Jc,Jd,Ka,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_2 : LevelN true s5_T 6 s5_d_6_2 := levelStep_fast (nl := 560) (nx := s5_x_5) (decHints s5_P 893 [0x9f12505f6f1932df,0x8e1df9e1df24040b,0xdf991df2d01df634,0x256531d61df20db1,0x0263402010250241,0x0141201010531502,0xe1df1416d1df4131,0xf83fd61df15cf03c,0x10e61df14140eb1d,0x802df6581df2b713,0xfbf0dff11dfbd1df,0xe1df32321020cf0d,0x1303f61df20a7f6e,0x031171df9b03022f,0xdf12f0f1df612302,0x13071df202320cd1,0x020b7f2ad1df073f,0xaf120ab1dffc1313,0x202611dfbf1df026,0x30202021dfcf1df0,0x606026d1df020131,0x3030131308f0df20,0x1df2313013130131,0xf601df0131303087,0xe1df571df571df3c,0x2df002df9cf9cf3a,0xa71df1010241df10,0xdf82ffb1df3a01df,0x20201c10ee0df671,0x92f0c1df57202df3,0xf5a1dffe0df771df,0x1df07d1df202d80d,0xdf1cf0131386f1c4,0xc71df80f121df401,0x02df3013131d71df,0x06a1dff71df20105,0x078f602df13031a2,0x1207a1df2c1df201,0x1df312043f121c13,0x02df101010203058,0x209a1df210105bf9,0xf103101235f121ab,0xf2010a02df3102c5,0xf713120aa1df3c1d,0xdf0226f1030f4c1d,0xdf131f5f01713112,0x021c1031312cba81,0xdf871df171310302,0x3131881df06f07f0,0xdf212df025150201,0x5456c81df0601dd1,0xdf522df07b1df102,0x019f2a2f066cf0e1,0x3be1df059f981df2,0xfcf30eafeaf731df,0x9b01d9fda1df5010,0xed1df20131302023,0x131345fec0206020,0x303b02df02ea1df0,0x51055a1df2fa1df0,0x02080f50531f12df,0x412df107fc02df01,0xd0512df100d022df,0xf01df101661df010,0x20302020302011df,0x22df0153fd02df30,0xa1df2211df111df1,0xbffaf3e02df0b3f7,0x01df0b1df430faf0,0xf2010a3fdaf2101b,0x0201055f205c4b1d,0x3f121020fd1df201,0x2df0dbf127b1df06,0xa1df28b1df0303f0,0xdf0101313fd01afa,0x0691df1313d3f071,0x1039b12c7f031313,0x2eb1df01011d540f,0x61dfa91df0be0df5,0x023fa81df2df0dfe,0x98fd1fa12df691df,0x020c81df7de91df2,0x1df20d91df20a1df,0xdf9b1df2c91df05c,0xd31df52f722dfb12,0x0ecf6df91df851df,0xf861dfc01dfcb1df,0xafd11df1a1df761d,0xf026c1df0202aafb,0x3130202521df822d,0x6f4c1df202020202,0x1dfb7f2020131309,0x1df01313922df0ab,0xc91df0202811df71,0x61df1951df1bfb7f,0xdf3f5fd3f031df09,0x22df03a1df34ff91,0x1df01a1df60caf1b,0xcaf01313e7fc7f4a,0x1b7fd91df060280f,0xdf10c51df1b051df,0x2018a1df21c9b131,0xdf2ba1df01080f10,0x0bf012df3076fb81,0x3b1df311df1b1df6,0xf06c5b1dfa3fdaf2,0x12df151df0cfce1d,0xc1bfa51df3acf2c1,0x41df0d51df041df8,0xa61df411dfeb1df4,0xaf30e3f171df27cf,0x40eb1df4d9b1df2d,0xf0602921dfdd1df0,0xf1751df8d1dfcb1d,0xdf21c1dfb21df049,0x00005c1df0f7f7c1]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_3 : List (List Nat) := [[Je,Vn,Ja,Jd,Jb],[Je,Jx,Ja,Jd,Jb],[Je,JL,Ja,Jd,Jb],[Je,J9,Ja,Jd,Jb],[Je,Kn,Ja,Jd,Jb],[Je,Jr,Ja,JM,Jd,Jb],[Je,Jr,Ja,Jd,Jb,Kd],[Je,Ja,QC,Jd,Jb],[Je,Ja,JM,Jd,JE,Jb],[Je,Ja,Jd,Qh,Jb],[Qv,Jc,Ja,Jd,Jb],[Kh,Jc,Ja,Jd,Jb],[JP,Jc,Ja,Jd,Jb],[JO,Jc,Ja,Jd,Jb],[Jc,Jr,Ja,Jj,Jd,Jb],[Jc,Jr,Ja,Jd,Jf,Jb],[Jc,JC,Ja,Jd,Jf,Jb],[Jc,Js,Ja,Jd,Jf,Jb],[Jc,Ja,KC,Jd,Jb],[Jc,Ja,Jj,Jd,Jf,Jb],[Jc,Ja,JM,Jd,Jf,Jb],[Jc,Ja,Jd,J6,Jf,Jb],[Jc,Ja,Jd,Kx,Jb],[Jc,Ja,Jd,Jf,JU,Jb],[Jc,Ja,Jd,Jf,Jh,Jb],[Jc,Ja,Jd,Jf,Jq,Jb],[Jc,Ja,Jd,Jf,Jb],[Jc,Ja,Jf,Jh,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_3 : LevelN true s5_T 6 s5_d_6_3 := levelStep_fast (nl := 560) (nx := s5_x_5) (decHints s5_P 337 [0xf3030a6f120932df,0x1045414f22dfe22d,0x0dfbc1df7bcc1df0,0xf032df1069f1210f,0x2024f0df52020cd4,0x090fec1df200d1df,0x41256232df132df3,0x3253d1df252d1df2,0x025412432df332df,0x12589f10205d1df2,0x0312521050f10253,0x0b6f125f0df6d1df,0xdd1df075f51bd1df,0xf0e1df0c6f120205,0x1351df033f12ad1d,0xdf057f1e41df0a9f,0xe1dfed04c0df12e1,0x019e1df217171713,0x1df010d2f13285f1,0x1ce1df095fc9f58e,0x632df532df103f3f,0xbffaf2f1df01cbf0,0xffe1df3d70f03c30,0xdf4f1df3f1df9f0d,0x0f11f1df3cb5f5f1,0x2dfbf1df022f12f7,0xf097f7af1fe1df92,0x12af1dffc97fcf1d,0x112df31802df043f,0xf10e2f16f1012e9f,0x212df0502310902d,0xdf832df732df0101,0x44fe12dffe1df422,0xaf1df04f712dfc3f,0xaf12522df010155f,0xf67f1622df010100,0xf101d10ce0df9f1d,0x1dfd21df912df095,0x2dfd77f4f1df2de2,0x12df0b12df131faf,0xff9f1bf231df101a,0xdfe2f16f1b3d1f1d,0x010c12dfd12df712,0xdf0303d10f1dfe7f,0x511df622df2cf212,0xfc21dfb22df5e1df,0xbf5f1df3f1dff21d,0xbfcf1df87febf8d1,0xd38c1bf0bf222dff,0xf822df54f0422df8,77260091949]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6 : List (List Nat) := (((s5_d_6_0 ++ s5_d_6_1) ++ s5_d_6_2) ++ s5_d_6_3)
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := (LevelN_append (LevelN_append (LevelN_append s5_l_6_0 s5_l_6_1) s5_l_6_2) s5_l_6_3)
def s5_x_6 := toC16 s5_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_6 : 318 = s5_d_6.length := rfl
def s5_d_7_0 : List (List Nat) := [[JX,Je,Jc,Ja,Jd,Jb],[KG,Je,Jc,Ja,Jd,Jb],[JY,Je,Jc,Ja,Jd,Jb],[Ji,Je,Jc,Ja,Jd,Jb],[Ji,Jc,Ja,Jd,Jb],[Jy,Je,Jc,Ja,Jd,Jb],[KJ,Je,Jc,Ja,Jd,Jb],[Jo,Je,Jc,Ja,Jd,Jb],[Jw,Je,Jc,Ja,Jd,Jb],[Jv,Je,Jc,Ja,Jd,Jb],[J1,Je,Jc,Ja,Jd,Jb],[JN,Je,Jc,Ja,Jd,Jb],[JD,Je,Jc,Ja,Jd,Jb],[K8,Je,Jc,Ja,Jd,Jb],[JK,Je,Jc,Ja,Jd,Jb],[J7,Je,Jc,Ja,Jd,Jb],[JZ,Je,Jc,Ja,Jd,Jb],[JI,Je,Jc,Ja,Jd,Jb],[Ve,Je,Jc,Ja,Jd,Jb],[J8,Je,Jc,Ja,Jd,Jb],[Je,Jc,Jr,Ja,Jd,Jb],[Je,Jc,KS,Ja,Jd,Jb],[Je,Jc,Js,Ja,Jd,Jb],[Je,Jc,Ja,Jj,Jd,Jb],[Je,Jc,Ja,JM,Jd,Jb],[Je,Jc,Ja,KD,Jd,Jb],[Je,Jc,Ja,Jd,Jf,Jb],[Je,Jc,Ja,Jd,JE,Jb],[Je,Jc,Ja,Jd,Jh,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_7_0 : LevelN true s5_T 7 s5_d_7_0 := levelStep_fast (nl := 318) (nx := s5_x_6) (decHints s5_P 845 [0xe0df0f0df03741df,0x2b3531df17f0303c,0x521df87f08b21df0,0x4c0df4c090fa24cf,0xbe0df97f0bbf39cf,0x1dfa3f396c5c7c3b,0x0811dfe3ffbf38c2,0xd11fac309c011df3,0x8c08f021f3030eba,0xff0f4b5d31f7d41f,0x54f64f38d0361f44,0xfbc18f0541dfebad,0xd9de0fbd01f51ff7,0x338fcb2cbf94f326,0x66cfdccc0c0f3c60,0x4f48f6b01df2071f,0xf5d91f2bf05b81f8,0x4fdccc02060202e0,0xf2bb71f4d0302067,0xdf30e9f3c4f0ddb1,0xf0df3030a01df101,0x02f4ed25ff4f42f6,0x1fe1f32ffb12fe4f,0xf90ffc6bec5b22ff,0xb9f0dd5c15f05fd4,0x88f6cf040f3731df,0x74f52f98f35fec0d,0xf03fdd1f2c9f1d32,0x1f2d21dfb3f95fb8,0x2c01df75f08a8f0c,0x5f65f087f00f20bb,0xfa5f62f0d4fc8f25,0x2d8f0200c2026df0,0x3f0df3834c000f20,0x00af3030d01dfc3f,0x92f84f7b082db5f3,0x0f8310f93f13155f,0x2020f10c0f5cf503,0x8c19f10e4f121f9f,0xa2f09f30f8102f7f,0x79f3acf8b0207bf2,0x7f27f921df4f0df0,0x01f7d0fb1c5fb2f3,0x1f20f82f03d5f09f,0x3f106fd2f0e1f12c,0x3010fdbf10101df0,0x26fcb1f01df39f01,0xf13183f2010e2f20,0x3111f346f1f4f303,0x5f49f26121616131,0x41df811df06cf2f3,0xf03013132c5f0df5,0xdfe2f2082f1af166,0x1df23f063fd1f7f0,0xed396f131304d111,0x10303021f3a6f101,0xdf3af3020276f010,0xcaf211df36f38e21,0x53f07fd6f30333f0,0x88f0b2f6fc5fe6f6,0x3faf0df0db33b43f,0xcf38f21df5af3031,0x9f86f30611df9bf0,0x299f0250f03073fa,0x142f3bcf13038020,0xdf8310309c3ccf10,0x12af4131dfb2f031,0x9af5010f15bf43cf,0x47f082f104af40cd,0xdf9f0df65f60f48f,0xf0f1f9b278f03d31,0xf60fd3fa4f08231d,0x24bfdf0df70f3292,0x31df67f06b04fe2f,0xf602cf602029d4bc,0x11dfebf06f6af020,0x77f85f00f2071f2f,0xbcf1903d00f27af0,0x3f36f03f107f3b5f,0x31a9f31ac3dcf130,0xf103cf10171796f1,0xf9b317171717d80d,0xa8af04f0d81f001d,0x68faaf108f0dfc8f,0x01cf0dfbf0df0b4f,0x7c1cfff0dfd1f1ab,0x1302f168031dfb1f,0x08fecf1056f133cf,0xcf30f30f81050fbc,0x50c060601df6d2f8,0xf10401df603bfbaf,0x1df005fff0df20c1,0x31df28f03141df51,0xa1fa21dfe11df084,0x2dccf13d801df58f,0x6f125f3dcf153f30,0xf1073f30ebad3034,0xc2f109af101010a6,0xf98f2bf80f711df0,0x1b6bfcbaaf1f3f57,0xdf311df0362f067f,0x41f012fe6f4d1411,0xaf7cf8cf039af51f,0x001df0b7b47fc0fb,0xcf80f711df49f22f,0x9f66fbd31f641dff,0xabf14faaf021df38,0xf601df76f099f59f,0x21df8d9fd5f7cf7b,0xf5f1c29f8bf0baf1,0xfccd8f77fdcccd3f,0x11dfc4f801dfdca4,0xa11dfd11dfb11dfc,0x00000bb24fa0fb0f]) s5_cfg s5_l_6 s5_n_6 rfl (by decide +kernel)
def s5_d_7_1 : List (List Nat) := [[Je,Jc,Ja,Jd,Jb,JG],[Je,Jc,Ja,Jd,Jb,Kd],[Je,Jc,Ja,Jd,Jb,JV],[Je,Jc,Ja,Jd,Jb,Jl],[Jc,Ja,Jd,Jf,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_7_1 : LevelN true s5_T 7 s5_d_7_1 := levelStep_fast (nl := 318) (nx := s5_x_6) (decHints s5_P 64 [0x86f03013130741df,0xf6f131dfe8fde0df,0x6afa2f69f03032f1,0x30fc8af2f8fee0df,0x1cf43f85f7afb6f0,0x16f08c6f03f2f15f,0xdf19fecf72ffe0df,0x1f641dffcfe5f241,0x4f441dfb31df52f9,0xdbada5fc31df45f3,897384046571]) s5_cfg s5_l_6 s5_n_6 rfl (by decide +kernel)
def s5_d_7 : List (List Nat) := (s5_d_7_0 ++ s5_d_7_1)
theorem s5_l_7 : LevelN true s5_T 7 s5_d_7 := (LevelN_append s5_l_7_0 s5_l_7_1)
def s5_x_7 := toC16 s5_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_7 : 34 = s5_d_7.length := rfl
def s5_d_8 : List (List Nat) := [[Je,Jc,Ja,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_8 : LevelN true s5_T 8 s5_d_8 := levelStep_fast (nl := 34) (nx := s5_x_7) (decHints s5_P 36 [0xf98c4db0fe0f844f,0xcb5cab8d01fd0fc0,0x14ff7f34f90f4b5d,0x1ff0fbb08f24f11f,0xda0f4c31f6d7c6c2,62538231]) s5_cfg s5_l_7 s5_n_7 rfl (by decide +kernel)
def s5_x_8 := toC16 s5_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_8 : 1 = s5_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 9 := lowSearch s5_B s5_l_8 (by decide +kernel)

def s6_T : Nat := 0x07fa07fa07fa07fa
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (3084,3,[0,3],false) := mkSlice (w := 2) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (4369,3,[2,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(3084,3,[0,3],false),(4369,3,[2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s6_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2]]
def s6_d_5 : List (List Nat) := [[Je,Jc,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 7 [1052690]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 1 = s6_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 0x000f336e000f336e
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (65535,6,[0,2,3,1],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (16711935,6,[0,1,4,2],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (16843009,3,[3,4],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(65535,6,[0,2,3,1],false),(16711935,6,[0,1,4,2],false),(16843009,3,[3,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,s7_s_2,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5,6,8,9,12,13,16,17,18,19],[0,4,7,10,11,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32,64,256,512,4096,8192,65536,131072,262144,524288]
def s7_QM : List Nat := [1,16,128,1024,2048,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,2,0,3]]
def s7_d_7 : List (List Nat) := [[Je,Jc,Ja,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 9 [269615395]) s7_cfg (LevelN_nil true s7_T 6) rfl rfl (by decide +kernel)
def s7_x_7 := toC16 s7_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_7 : 1 = s7_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 0x012e012e012e012e
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (255,3,[0,1,2],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (771,3,[0,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (1285,3,[1,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(255,3,[0,1,2],false),(771,3,[0,3],false),(1285,3,[1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,s8_s_2,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,8],[0,4,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,256]
def s8_QM : List Nat := [1,16,64,128,512,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4,10,12,13,5,7,9,6,8,11,14,16],[18,15,17,19]]
def s8_d_2 : List (List Nat) := [[Jr,Vx,JE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_2 : 1 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[Kk,Q3,Jc,Ja],[Kk,J7,Jc,Ja],[Kk,Jr,Ja,JE],[0x0d0c0d0c0d0c0d0c,Je,Jc,Jd],[K3,Jr,Jd,JE],[KL,Je,Jc,Jd],[KL,Jc,Jr,Jd],[J4,Jr,Ja,Jd],[Jc,Jr,Vx,Jd],[Vp,Jr,Ja,Jd],[Vr,Jr,Ja,JE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 1) (nx := s8_x_2) (decHints s8_P 4 [13060]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 11 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[Kk,Je,Jc,Ja,Jd],[Kk,Jc,Jr,Ja,Jd],[K3,Je,Jc,Jd],[K3,Je,Jc,Jd,JE],[Q3,Jc,Jr,Ja,Jd],[J4,Je,Jc,Ja,Jd],[J7,Jc,Jr,Ja,Jd],[0x5544554455445544,Je,Jc,Ja,Jd],[Je,JO,Jc,Ja,Jd],[Je,Jc,Vp,Ja,Jd],[Je,Jc,Ja,Jd,JU],[Je,Jr,Ja,Jd,JE],[Jc,Vr,Jr,Ja,Jd],[Jc,Jr,Ja,Jd,Jf],[Jc,Jr,Ja,Jd,JU],[Jr,Ja,Jd,JE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 11) (nx := s8_x_3) (decHints s8_P 30 [0xb64653690381403b,0x187a552b701211b0,144]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 16 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[Jw,Je,Jc,Ja,Jd],[J1,Jc,Ja,Jd],[JD,Je,Jc,Ja,Jd],[J7,Je,Jc,Ja,Jd],[Je,Jc,Jr,Ja,Jd],[Je,Jc,Ja,Jd,Jf],[Je,Jc,Ja,Jd,JE],[Je,Jc,Ja,Jd,Jh],[Jc,Jr,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 16) (nx := s8_x_4) (decHints s8_P 65 [0x2b2010120102018b,0x1012a10621202021,0xb70214b37203ba4b,0x80b0205715b03b11,0x000947b6b5b01201]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 9 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[Je,Jc,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 9) (nx := s8_x_5) (decHints s8_P 14 [0x58a00b1b1042b916,3]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 1 = s8_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 0x03ae03ae03ae03ae
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (1285,3,[1,3],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(13107,3,[0,3,2],false),(1285,3,[1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,s9_s_1,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,128,256,512]
def s9_QM : List Nat := [1,16,64,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,3,4,1,5]]
def s9_d_3 : List (List Nat) := [[K3,Je,Jc,Jd],[JO,Jc,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[JD,Je,Jc,Ja,Jd],[Je,Jc,Ja,Jd,JE],[Jc,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 4 [4131]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 3 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[Je,Jc,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 7 [1196805]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 1 = s9_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 0x035a035a035a035a
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (204,3,[0,2],false) := mkSlice (w := 2) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (4369,3,[2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(204,3,[0,2],false),(4369,3,[2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,s10_s_1,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,64,256,512]
def s10_QM : List Nat := [1,4,32,128,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2]]
def s10_d_5 : List (List Nat) := [[Je,Jc,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 5 [4114]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 1 = s10_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def stop_T : Nat := 0x0005002633370326
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,0,16),(5,8,40)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,9,[0,2,4,3,5],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,8,[4,0,5,1,3],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (65535,7,[0,3,2,1],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1431655765,6,[4,3,2,1],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (16557098929935,6,[0,5,1,3],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (4222189076152335,6,[4,5,1,0],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1229782938247303441,5,[4,3,2,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (5570645,3,[4,1,2],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (13511005043687472,3,[0,4,5],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (2314885530818453536,3,[5,3,4],true) := mkSlice (w := 5) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (15,3,[0,1],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1285,3,[1,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (64424509440,3,[0,1],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (844437815033856,3,[0,4],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,9,[0,2,4,3,5],false),(1085102592571150095,8,[4,0,5,1,3],false),(65535,7,[0,3,2,1],false),(1431655765,6,[4,3,2,1],false),(16557098929935,6,[0,5,1,3],false),(4222189076152335,6,[4,5,1,0],false),(1229782938247303441,5,[4,3,2,5],false),(5570645,3,[4,1,2],false),(13511005043687472,3,[0,4,5],false),(2314885530818453536,3,[5,3,4],true),(15,3,[0,1],false),(1285,3,[1,3],false),(64424509440,3,[0,1],false),(844437815033856,3,[0,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(12,[]),(11,[]),(9,[]),(5,[]),(13,[]),(2,[(1,0,1)]),(3,[]),(7,[]),(2,[]),(0,[(1,0,3),(1,2,3)]),(10,[]),(6,[]),(0,[(1,0,3)]),(0,[(1,0,3),(1,2,3),(2,5,2)]),(0,[(2,0,3),(1,5,1)]),(0,[(1,0,3),(2,5,2)]),(0,[(1,0,1)]),(0,[(1,0,3),(1,5,1)]),(0,[(1,0,3),(2,5,1)]),(0,[(2,0,3)]),(8,[]),(0,[(3,1,3),(1,5,0)]),(1,[]),(0,[(2,0,3),(1,0,3)]),(0,[(1,0,2)]),(0,[(2,0,3),(1,1,3)]),(0,[(1,0,3),(1,5,2)]),(0,[(3,2,3),(1,0,3)]),(0,[(1,0,3),(1,5,1),(1,2,3)]),(0,[(1,0,1),(1,0,3)]),(0,[]),(0,[(1,2,3),(2,5,4)]),(0,[(1,1,2)]),(0,[(3,1,3),(1,5,2)]),(0,[(1,1,3)]),(0,[(2,0,3),(3,1,3)]),(2,[(2,0,1)]),(0,[(1,0,3),(1,2,3),(2,6,4)]),(0,[(3,2,3),(1,5,0)]),(0,[(1,0,1),(3,1,3),(1,6,2)]),(0,[(2,3,4),(1,5,0)]),(0,[(1,2,3)]),(0,[(3,1,3)]),(0,[(2,0,2),(1,5,3)]),(0,[(1,0,3),(1,2,3),(2,5,1)]),(0,[(3,1,3),(1,0,1)]),(0,[(3,0,3)]),(0,[(2,0,3),(1,5,2)]),(0,[(2,0,3),(1,5,1),(1,6,3)]),(0,[(2,0,2),(1,0,3)]),(0,[(1,0,3),(2,0,3),(1,6,2)]),(0,[(2,0,1),(1,5,3)]),(0,[(2,0,1),(1,0,3)]),(0,[(2,0,3),(1,2,3)]),(0,[(1,2,3),(3,1,3),(1,6,0)]),(0,[(1,0,3),(1,0,2)]),(0,[(1,0,3),(1,5,2),(3,3,6)]),(0,[(1,0,3),(2,0,3),(1,6,1)]),(0,[(1,0,3),(2,5,1),(1,6,2)]),(0,[(2,0,1)]),(0,[(1,0,3),(1,5,1),(2,6,2)]),(0,[(2,0,3),(1,5,1),(1,2,3)]),(0,[(2,0,3),(1,0,3),(2,6,2)]),(0,[(2,0,2)]),(0,[(1,3,4)]),(0,[(3,2,3)]),(0,[(1,1,4)]),(0,[(3,1,3),(1,5,0),(2,6,2)]),(0,[(2,0,2),(1,1,3)]),(0,[(1,0,3),(2,5,2),(1,5,1)]),(0,[(1,0,1),(1,2,3)]),(0,[(1,0,1),(2,5,2),(1,6,3)]),(0,[(1,0,1),(2,5,3)]),(0,[(0,0,3)]),(0,[(2,0,2),(1,0,1)]),(0,[(1,0,1),(1,0,2)]),(0,[(2,0,3),(1,0,1)]),(0,[(1,0,1),(2,0,2),(1,6,3)]),(0,[(2,3,4)]),(0,[(1,2,3),(2,5,4),(1,5,0)]),(0,[(3,1,3),(1,5,2),(0,6,4)]),(0,[(3,1,3),(3,5,0)]),(0,[(1,1,3),(1,2,3)]),(0,[(3,1,3),(2,0,2)]),(0,[(2,0,2),(1,5,1)]),(0,[(3,1,3),(2,0,3),(1,6,5),(1,7,1)]),(0,[(3,1,3),(2,0,3),(1,6,5)]),(0,[(2,0,3),(1,5,2),(1,2,3)]),(0,[(2,0,3),(1,5,1),(1,1,3)]),(0,[(2,0,3),(1,5,1),(1,5,2)]),(0,[(2,0,3),(3,5,1)]),(0,[(1,0,2),(2,5,3)]),(0,[(1,2,3),(1,5,0)]),(0,[(2,0,3),(1,0,2)]),(0,[(1,0,3),(2,5,2),(2,6,3)]),(0,[(1,0,3),(3,2,3),(3,6,5)]),(0,[(1,0,3),(1,2,3),(2,5,2),(2,6,4)]),(0,[(1,0,3),(1,5,1),(3,3,6)]),(0,[(2,0,1),(1,2,3)]),(0,[(2,0,1),(1,5,2)]),(0,[(1,0,1),(2,5,2)]),(0,[(1,0,1),(1,1,4)]),(0,[(1,0,1),(1,1,2)]),(0,[(1,0,1),(3,1,3),(1,6,2),(0,7,4)]),(0,[(2,0,2),(1,1,3),(1,6,0)]),(0,[(3,1,3),(2,0,2),(1,0,1)]),(0,[(1,0,2),(2,0,3),(1,6,1)]),(0,[(2,0,1),(1,0,2)]),(0,[(1,0,1),(1,0,3),(2,6,2)]),(0,[(1,2,3),(1,0,3),(2,6,2),(1,6,1)]),(0,[(1,0,1),(1,0,3),(1,2,3)]),(0,[(1,3,4),(2,5,0)]),(0,[(1,2,3),(2,5,1)]),(0,[(1,2,3),(3,5,0),(2,5,4)]),(0,[(3,1,3),(1,2,3)]),(0,[(1,1,3),(1,1,2)]),(0,[(1,0,4)]),(0,[(2,0,2),(3,1,3),(1,6,0)]),(0,[(2,0,2),(3,1,3),(1,5,6)]),(0,[(1,0,2),(2,5,1)]),(0,[(3,0,3),(1,5,2)]),(0,[(2,0,3),(3,1,3),(1,6,0)]),(0,[(3,1,3),(2,0,3),(1,6,1)]),(0,[(2,0,3),(3,1,3),(1,5,6),(1,5,1)]),(0,[(1,2,3),(3,5,0)]),(0,[(2,0,2),(1,0,3),(2,6,1)]),(0,[(1,0,3),(1,2,3),(3,6,0),(2,6,4)]),(0,[(2,0,3),(1,2,3),(1,6,0)]),(0,[(2,0,3),(1,0,3),(1,2,3)]),(0,[(1,0,3),(1,2,3),(3,6,0)]),(0,[(1,0,3),(2,5,2),(2,0,3),(1,7,2)]),(0,[(1,0,3),(1,1,2)]),(0,[(1,0,3),(2,5,1),(2,5,2)]),(0,[(2,0,3),(1,0,3),(2,6,1)]),(0,[(1,0,3),(1,2,3),(2,5,1),(1,7,2)]),(0,[(1,0,3),(1,2,3),(1,5,1),(2,7,2)]),(0,[(1,0,3),(2,0,1),(1,6,2)]),(0,[(2,0,1),(1,5,3),(1,6,2)]),(0,[(3,0,3),(1,2,3)]),(0,[(1,2,3),(2,0,1),(1,6,3)]),(0,[(1,0,2),(2,0,1),(1,6,3)]),(0,[(2,0,4)]),(0,[(1,1,4),(2,5,0)]),(0,[(1,1,2),(1,5,0)]),(0,[(3,1,3),(1,0,1),(1,2,3)]),(0,[(3,1,3),(2,0,3),(1,0,1)]),(0,[(2,0,1),(1,0,3),(1,2,3)]),(0,[(1,0,3),(1,0,1),(2,6,2)]),(0,[(2,3,4),(3,5,0)]),(0,[(1,2,3),(2,5,4),(3,5,0),(1,7,1)]),(0,[(1,2,3),(3,5,0),(1,6,1)]),(4,[]),(0,[(3,1,3),(1,5,2),(0,6,4),(3,1,7)]),(0,[(3,1,3),(1,5,2),(2,0,6)]),(0,[(1,2,3),(1,5,1)]),(0,[(2,0,2),(3,1,3),(1,6,2)]),(0,[(3,2,3),(3,5,0)]),(0,[(2,0,3),(1,1,2)]),(0,[(2,0,3),(1,1,3),(1,1,2)]),(0,[(1,2,3),(2,0,3),(1,6,1),(1,6,2)]),(0,[(1,2,3),(2,5,0)]),(0,[(1,0,3),(1,2,3),(3,6,0),(1,7,1)]),(0,[(1,0,3),(1,2,3),(2,0,3),(1,7,2)]),(0,[(1,0,3),(2,5,2),(2,0,3),(1,7,1)]),(0,[(1,0,3),(1,2,3),(2,0,3),(1,7,1)]),(0,[(1,2,3),(1,0,3),(2,6,1),(2,6,2)]),(0,[(0,0,3),(1,5,2)]),(0,[(2,0,1),(1,0,3),(2,6,2)]),(0,[(1,2,3),(2,0,1),(1,6,2)]),(0,[(1,0,3),(1,2,3),(2,0,1),(1,7,2)]),(0,[(1,2,3),(1,0,1),(2,6,2)]),(0,[(1,0,1),(3,1,3),(1,6,2),(2,0,7)]),(0,[(2,0,2),(1,0,1),(3,1,3),(1,7,2)]),(0,[(1,0,3),(1,2,3),(1,0,1),(2,7,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,5,8,9,16,17,18,20,21,24,25,28,29,33,34,37,48,50],[0,3,4,6,7,10,11,12,13,14,15,19,22,23,26,27,30,31,32,35,36,38,39,40,41,42,43,44,45,46,47,49,51,52,53,54,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,32,256,512,65536,131072,262144,1048576,2097152,16777216,33554432,268435456,536870912,8589934592,17179869184,137438953472,281474976710656,1125899906842624]
def stop_QM : List Nat := [1,8,16,64,128,1024,2048,4096,8192,16384,32768,524288,4194304,8388608,67108864,134217728,1073741824,2147483648,4294967296,34359738368,68719476736,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,562949953421312,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 174 174 35184372088831 19 45 35184372088832 (ofL [35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,3,2,6,5,7,4,10,20,8,36,151,22,175,174],[13,177,181,182,186,209,211,249,254,14,15,178,180,200,202,203],[207,213,216,225,226,228,234,9,19,176,179,183,184,185,188,189],[191,193,194,196,204,206,215,217,218,224,230,235,252,268,304,12],[18,31,48,192,195,208,214,222,229,232,262,264,269,285,349,21],[25,27,33,35,37,38,40,53,56,62,187,190,197,198,199,201],[205,220,223,227,231,233,242,247,248,251,270,272,278,279,23,39],[44,54,60,61,67,80,103,210,212,219,221,243,244,245,253,255],[259,260,265,266,271,276,277,282,283,286,287,290,291,313,320,321],[328,335,337,16,17,24,28,42,45,46,58,59,65,69,72,78],[83,85,86,94,96,98,104,105,111,112,113,121,133,142,160,236],[239,241,250,256,257,267,273,275,281,284,289,293,299,302,303,305],[310,329,332,336,341,342,345,346,26,29,30,32,34,41,47,49],[50,51,52,55,63,64,66,68,70,73,74,76,79,82,87,88],[91,92,97,100,101,102,108,109,114,117,118,119,120,122,123,124],[125,126,128,129,130,131,132,135,138,139,141,144,145,146,147,149],[152,153,154,155,163,165,167,170,171,172,173]]
def stop_d_3 : List (List Nat) := [[0x00af00ae00ae00ae,Je,JA,J2],[QQ,Jj,JA,J2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[QQ,Je,Ja,JA,J2],[0x0505050404040404,Je,Jd,JA,J2],[0x0f0f0f0e0e0e0e0e,Je,Jd,JA,J2],[Je,0xafafafaeaeaeaeae,Jd,JA,J2],[Jj,Jd,JA,J2,VJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 5 [15842622444]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 5 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[JW,Ji,K5,Jc,Jq,Jb],[0x0f0f0f0c0c0c0c0c,Je,Jd,JA,J2],[0x5555454444444444,Je,Ja,Jd,JA,J2],[Je,Jc,Jq,JQ,Jl,Jg],[Je,Ja,Jd,JA,J2,VJ],[Je,Jj,Jd,JA,J2],[Jc,Jj,Jf,JQ,Jl,Jg],[Jc,Jf,Jq,JQ,Jl,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 5) (nx := stop_x_4) (decHints stop_P 23 [0xb75cf05cf3b6b0fc,0x3b160c4bec0c0103,68415]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 8 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[JW,Ji,Jc,Ja,Jf,Jb],[JW,Ji,Jc,Ja,Jq,Jb],[JW,Ji,Jc,Jn,Jd,Jb],[JW,Ji,Jc,Jn,Jq,Jb],[JW,Jz,Jc,Ja,Jf,Jb],[JW,Je,Jc,Jn,Jd,Jb],[K1,Je,Jc,Jj,Jd,Jb],[K1,Je,Jc,Jj,Jd,JA],[JH,KF,Jc,Ja,Jf,Jb],[JH,Ju,Je,Jc,Ja,Jd,JJ],[JH,Ju,Je,Jc,Ja,Jf,Jl],[JH,Ju,Jc,Ja,Jf,Jl],[JH,Ji,Jc,Ja,Jf,Jb],[JH,Ji,Jc,Jn,Jd,Jb],[JH,Je,Jc,Qc,Jd,Jb],[JH,Je,Jc,Jn,Jd,Jb],[JH,Je,Jc,0xfafafafaf0f0f0fa,Jd,Jb],[Ki,Ji,Jc,Ja,Jf,Jb],[Ki,Ku,Jc,Ja,Jf,Jb],[QN,Jc,Jj,Jd,JA,Jg],[JX,Jc,Jj,Jd,JA,Jg],[KH,Jc,Ja,Jf,Jl,Jg],[Ju,Ku,Jc,Ja,Jf,Jg],[Ju,Jk,Jc,Ja,Jl,Jg],[Ju,Je,Jc,Ja,Jq,Jl,Jg],[Ju,Jc,Ja,KV,Jf,Jl,Jg],[Ju,Jc,Ja,Jj,Jf,Jl,Jg],[Ju,Jc,Ja,Jf,Jq,Jl,Jg],[Ju,Jc,Ja,Jf,Kc,Jg],[Ju,Jc,Ja,Jq,Jl,Jg],[Ju,Jc,Jn,Jd,Jb,Jg],[Kf,Je,Jc,Ja,Jf,Jl,Jg],[Kf,Je,Jc,Ja,Jq,Jl,Jg],[Kf,Jc,Ja,Jf,Jq,Jl,Jg],[Kf,Jc,Ja,Jf,Jl,Jg],[Ji,Jk,Jc,Jq,Jb,Jg],[Ji,K5,Jc,Jq,Jb,Jg],[Jz,Jk,Jc,Jf,Jb,Jg],[Jk,Je,Jc,Ja,JQ,Jl,Jg],[Jk,Je,Jc,Jq,Jb,Jl,Jg],[Jk,Jc,Ja,Jf,JQ,Jl,Jg],[Jk,Jc,Jj,Jf,Jb,Jl,Jg],[Jk,Jc,Jf,Jq,Jb,Jl,Jg],[K5,Jc,Jn,Jb,Jg],[Je,Jc,Ja,Jf,JQ,Jl,Jg],[Je,Jc,Qc,Jd,JA,Jg],[Je,Jc,KU,Jd,JA,Jg],[Je,Jc,Jj,Jd,VH,JA],[Je,Jc,Jd,Jq,Jb,JQ,Jg],[Je,Ja,Jd,JA,J2],[Jc,Ja,Jf,Kc,Jl,Jg],[Jc,Ja,Jf,Qj,Jl,Jg],[Jc,Ja,Jf,JQ,Jl,Jg],[Jc,Qc,Jf,Jb,Jl,Jg],[Jc,Jn,Jd,Jb,JJ,Jg],[Jc,Jn,Jd,Kc,Jl,Jg],[Jc,Jn,Jf,Jb,Jl,Jg],[Jc,Jj,Jd,Jf,Jb,JQ,Jg],[Jc,Jj,Jd,JA,JG,Jg],[Jc,Jj,Jd,JA,Qk,Jg],[Jc,Jd,Jf,Jq,Jb,JQ,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 8) (nx := stop_x_5) (decHints stop_P 232 [0x310901730370378b,0x0707070730371310,0x96f06bf1016bf107,0x7017017096f096f0,0x303037074cf04cf1,0xcf0ecf0dcf130dcf,0xcf03030fcf0fcf0e,0xf0606060acf0606a,0xcaf060caf19bf19b,0xcbf089cf309cf086,0x066f31310310cbf0,0xb03194b666f166f1,0x67b061c07b16b016,0x306b101c13bf13bf,0xb3ffc0b3f0b3f030,0x3b0ec0c1fc06b610,0xdf012102a0df0a3f,0x8107b680df0429a0,0x90df3130611a0df0,0x061c10614a0df01f,0x7b10813030301303,6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 61 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[JW,Je,Jc,Ja,Jj,Jd,Jb],[JW,Je,Jc,Ja,Jd,Jf,Jb],[JW,Je,Jc,Ja,Jd,Jq,Jb],[JW,Je,Jc,Ja,Jd,Jb],[JW,Jc,Ja,Jd,Jf,Jq,Jb],[JW,Jc,Ja,Jd,Jf,Jb],[K1,Je,Jc,Ja,Jd,Jb],[K1,Je,Jc,Ja,Jd,JA],[JH,KF,Je,Jc,Ja,Jd,Jb],[JH,Ji,Je,Jc,Ja,Jd,Jb],[JH,Ji,Jc,Ja,Jd,Jb],[JH,Jo,Je,Jc,Ja,Jd,Jb],[JH,0xaaaaaaaa000000aa,Je,Jc,Ja,Jd,Jb],[JH,Je,0xaaaaaaaaffffffaa,Jc,Ja,Jd,Jb],[JH,Je,Jc,Ja,Jj,Jd,Jb],[JH,Je,Jc,Ja,Jd,Jf,Jb],[JH,Je,Jc,Ja,Jd,Jb,JJ],[JH,Je,Jc,Ja,Jf,Jb,Jl],[JH,Jc,Ja,Jd,Jf,Jb],[JH,Jc,Ja,Jf,Jb,Jl],[Ki,Je,Jc,Ja,Jd,Jf,Jb],[Ki,Je,Jc,Ja,Jd,Jb],[Ki,Je,Jc,Ja,Jd,Jb,JG],[Ki,Je,Jc,Ja,Jd,Jb,JJ],[Ki,Jc,Ja,Jd,Jf,Jb],[Ki,Jc,Ja,Jd,Jf,Jb,JJ],[4294967280,Je,Jc,Ja,Jd,Jb],[KF,Ju,Jc,Ja,Jf,Jb,Jg],[KF,Jc,Ja,Jf,Jb,Jl,Jg],[QL,Je,Jc,Ja,Jd,Jb,Jg],[QL,Jc,Ja,Jd,Jf,Jb,Jg],[QN,Je,Jc,Ja,Jd,JA,Jg],[JX,Jw,Jc,Jj,Jd,Jb,Jg],[JX,Jk,Jc,Ja,Jd,Jb,Jg],[JX,Je,Jc,Ja,Jd,JA,Jg],[JX,JP,Jc,Ja,Jd,Jb,Jg],[JX,Jc,Ja,Jd,Jf,Jq,Jb,Jg],[JX,Jc,Ja,Jd,Jq,Jb,Jg],[QO,Je,Jc,Ja,Jd,Jb,Jg],[QO,JP,Jc,Ja,Jd,Jb,Jg],[KH,Je,Jc,Ja,Jd,Jl,Jg],[KH,Jc,Ja,Jd,Jf,Jb,Jg],[0x0000ff0a0000ff0a,Je,Jc,Ja,Jd,Jb,Jg],[Ju,Ji,Jc,Ja,Jd,Jb,Jg],[Ju,Ji,Jc,Ja,Jf,Jb,Jg],[Ju,Jo,Jc,Ja,Jd,Jb,Jg],[Ju,Jk,Jc,Ja,Jd,Jb,Jg],[Ju,Je,Jc,Ja,KV,Jd,Jb,Jg],[Ju,Je,Jc,Ja,Jd,Jq,Jb,Jg],[Ju,Je,Jc,Ja,Jd,JG,Jg],[Ju,Je,Jc,Ja,Jd,Jl,JJ,Jg],[Ju,Je,Jc,Ja,Jd,Jl,Jg],[Ju,Je,Jc,Ja,Jd,JJ,Jg],[Ju,Je,Jc,Ja,Jf,Jl,Jg],[Ju,Jc,Ja,KV,Jd,Jf,Jb,Jg],[Ju,Jc,Ja,Jj,Jd,Jf,Jb,Jg],[Ju,Jc,Ja,Jj,Jd,Jb,Jg],[Ju,Jc,Ja,Jd,Jf,Jq,Jb,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 61) (nx := stop_x_6) (decHints stop_P 452 [0x0134b0170309700f,0x39871701093b0317,0x11c704b700c93b30,0x6f0f6f510707b707,0x71f6f8b010103d1f,0xbf1f79b0170104d1,0x02f17170170170b9,0x7017017070717070,0x01af011af0179b01,0x8b01091f091f0d01,0xf091f59b711d091f,0x75135d0178b2d891,0x5d73013013030375,0x7303080f30303530,0x6186f3c10186f071,0x1082f18bf06186f1,0x98b0401608bf80ed,0x1e3f066cf0630391,0x0c6f106cf066d180,0xf010c6f7d040c6f1,0xf05bf06b6f61065b,0xcf067d10162f068c,0x01eaf031010eaf08,0x016b6f1010b6f016,0x1093f093f106093f,0x01091ccf093f0606,0xf10103cf0ccf190f,0xe1f09190390f013c,0xe1f010e1f069d161,0x031e1f3c16e1f161,0x6bbf0bcf06162bcf,0x12f0bbf0626f6310,0x1361350122f31303,0xb0650615b00d5105,0x5b05b63636303505,0x60622f5b506502c6,0x01640332f016101d,0x901baf3060baf32c,1396896097]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Ju,Jc,Ja,Jd,Jf,JG,Jg],[Ju,Jc,Ja,Jd,Jf,Jl,Jg],[Ju,Jc,Ja,Jd,Jf,JJ,Jg],[Ju,Jc,Ja,Jd,Jq,Jb,Jg],[Ju,Jc,Ja,Jf,Jl,Jg],[Kf,Je,Jc,Ja,Jd,Jf,Jb,Jg],[Kf,Je,Jc,Ja,Jd,Jq,Jb,Jg],[Kf,Je,Jc,Ja,Jd,Jb,Jg],[Kf,Jc,Ja,Jd,Jf,Jq,Jb,Jg],[Kf,Jc,Ja,Jd,Jf,Jb,Jg],[Ji,Jw,Jc,Jn,Jb,Jg],[Ji,Jw,Jc,Jj,Jb,Jg],[Ji,Jk,Jc,Ja,Jf,Jb,Jg],[Ji,Jk,Jc,Ja,Jb,Jg],[Ji,K5,Jc,Ja,Jb,Jg],[Ji,JP,Jc,Ja,Jb,Jg],[Ji,Jc,Ja,Jd,Jf,Jb,JJ,Jg],[Ji,Jc,Ja,Jd,Jb,JJ,Jg],[Ji,Jc,Ja,Jd,Kc,Jl,Jg],[Ji,Jc,Ja,Jf,Jq,Jb,Jg],[Ji,Jc,Ja,Jf,Jb,Jl,Jg],[Ji,Jc,Ja,Jf,Jb,JJ,Jg],[Ji,Jc,Ja,Jq,Jb,Jg],[Ji,Jc,Jn,Jd,Jq,Jb,Jg],[Ji,Jc,Jn,Jd,Jb,Jl,Jg],[Ji,Jc,Jn,Jh,Jb,Jg],[Ji,Jc,Jn,Jq,Jb,Jg],[Ji,Jc,Jh,Jb,JV,Jg],[Ji,Jc,Jh,Jb,Jg,Ke],[Jz,Jc,Ja,Jf,Jq,Jb,Jg],[Jz,Jc,Ja,Jf,Jb,Jg],[Ku,Jc,Ja,Jd,Jf,Jb,JJ,Jg],[Ku,Jc,Ja,Jd,Jf,Jb,Jg],[Ku,Jc,Ja,Jf,Jb,JJ,Jg],[Ku,Jc,Ja,Jf,Jb,Jg],[QR,Jc,Ja,Jf,Jb,Jg],[Jo,Jc,Ja,Jd,Jb,JJ,Jg],[Jo,Jc,Ja,Jf,Jb,Jl,Jg],[Jw,Je,Jc,KU,Jd,Jb,Jg],[Jw,Je,Jc,Jj,Jb,Jl,Jg],[Jw,Jc,Jj,Jd,Jb,JG,Jg],[0x0f000f0a0f000f0a,Je,Jc,Ja,Jd,Jb,Jg],[0x0f00afaa0f00afaa,Je,Jc,Ja,Jd,Jb,Jg],[Jk,Je,Jc,Ja,Jd,Jb,JQ,Jg],[Jk,Je,Jc,Ja,Jf,Jb,Jl,Jg],[Jk,Je,Jc,Ja,Jb,Jl,Jg],[Jk,Je,Jc,Jj,Jd,Jb,Jg],[Jk,Je,Jc,Jd,Jq,Jb,Jg],[Jk,Jc,Ja,Jd,Jf,Jb,JQ,Jg],[Jk,Jc,Ja,Jd,Jb,JG,Jg],[Jk,Jc,Ja,Jd,Jb,JJ,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 61) (nx := stop_x_6) (decHints stop_P 413 [0x7605b8d36306300f,0x6f8d36306305605b,0x04c810626f310602,0x2f05b5650632f05b,0x3132d565012f64c4,0x3073f01ad313052f,0x0835c13019073f10,0x0f01373f0301073f,0xf270f212bfcd213a,0x12311cf211cf212b,0xab117f117f1ab313,0x3f176fcd176f117f,0x07f107f107f076fc,0xf70df0ac10161030,0x3af0bed0d0f10161,0xf4b131ab312300b1,0x07bf010ed12fd17b,0x6303010139b04016,0xb170f12170f5d131,0xfec19129103093ba,0x3f1ac0d0f1fd0183,0xaf1214aff1f04018,0x6b1270f1270f1214,0x1bb31230712e90df,0xbb17af1217af0c13,0x13061d1f01d1f016,0x0f1318d3131d1f10,0x0478d1d1f121d1f8,0xf08c1212cf313017,0xcf03162f0430622c,0x31e0f043010cf100,0x060faf0310190131,0x0d3f8613c0f0faf1,0x53fd3f6c06c6bddd,0xf03131313053f101,0xf1bc6c963ab936c0,0x01030310313086b0,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Jk,Jc,Ja,Jf,Jb,Jl,Jg],[Jk,Jc,Jj,Jd,Jf,Jb,Jg],[Jk,Jc,Jd,Jf,Jq,Jb,Jg],[Qp,Jc,Ja,Jd,Jf,Jb,Jg],[KM,Je,Jc,Jj,Jd,Jb,Jg],[Q0,Je,Jc,Ja,Jd,Jb,Jg],[Q0,Jc,Ja,Jd,Jf,Jb,Jg],[Q1,Je,Jc,Jj,Jd,Jb,Jg],[Je,JP,Jc,Ja,Jb,Jl,Jg],[Je,0xafafafaaafafafaa,Jc,Ja,Jd,Jb,Jg],[Je,Jc,Ja,KV,Jd,Jb,Jg],[Je,Jc,Ja,Jd,QE,VC,Jb,Jg],[Je,Jc,Ja,Jd,0xff00fffaff00fffa,Jb,Jg],[Je,Jc,Ja,Jd,J0,Jb,VL,Jg],[Je,Jc,Ja,Jd,0xff0fff0aff0fff0a,Jb,Jg],[Je,Jc,Ja,Jd,Jf,Jb,JQ,Jg],[Je,Jc,Ja,Jd,VC,Jb,Jg],[Je,Jc,Ja,Jd,VG,Jq,Jb],[Je,Jc,Ja,Jd,Jb,JQ,Jg],[Je,Jc,Ja,Jd,Jb,Qk,Jg],[Je,Jc,Ja,Jd,Jb,VL,Jg],[Je,Jc,Ja,Jd,Jb,VM,Jg],[Je,Jc,Ja,Jd,Kc,Jl,Jg],[Je,Jc,Ja,Jd,Qj,Jl,Jg],[Je,Jc,Ja,Jd,VH,JA],[Je,Jc,Ja,Jd,JA,JG,Jg],[Je,Jc,Ja,Jd,JA,Qk,Jg],[Je,Jc,Ja,Jd,VI,JG,Jg],[Je,Jc,Ja,J0,Jb,Jl,Jg],[Je,Jc,Ja,Jf,Jq,Jb,Jl,Jg],[Je,Jc,Ja,Jq,Jb,Jl,Jg],[Je,Jc,Qc,Jd,Jb,Jl,Jg],[Je,Jc,Jn,Jd,Jq,Jb,Jg],[Je,Jc,Jn,Jd,Jb,Jl,Jg],[Je,Jc,Jj,Jd,Jb,JA,Jg],[Je,Jc,Jj,Jd,Jb,Jg,VN],[Je,Jc,Jj,Jd,JA,Jg],[Je,Jc,Jd,Jq,Jb,JV,Jg],[Je,Jc,Jd,Jq,Jb,Jg,Ke],[JP,Jc,Ja,Jd,Jb,JG,Jg],[JP,Jc,Ja,Jd,Jb,Qk,Jg],[JP,Jc,Ja,Jb,Jl,Jg],[Jc,Ja,KU,Jd,Jf,Jb,Jg],[Jc,Ja,KV,Jd,Jf,Jb,Jg],[Jc,Ja,Jj,Jd,QE,Jb,Jg],[Jc,Ja,Jj,Jd,Jb,JJ,Jg],[Jc,Ja,Jj,Jf,Jb,Jl,Jg],[Jc,Ja,Jd,J0,Jb,JG,Jg],[Jc,Ja,Jd,Jf,VG,Jq,Jb],[Jc,Ja,Jd,Jf,Jb,Kc,Jg],[Jc,Ja,Jd,Jf,Jb,Qj,Jg],[Jc,Ja,Jd,Jf,Jb,JQ,Jg],[Jc,Ja,Jd,Jf,Jb,VK,Jg],[Jc,Ja,Jd,Jf,Jb,VM,Jg],[Jc,Ja,Jd,Jq,Jb,JG,Jg],[Jc,Ja,Jd,Jq,Jb,JJ,Jg],[Jc,Ja,0xffaa00aaffaa00aa,Jf,Jb,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 61) (nx := stop_x_6) (decHints stop_P 444 [0x3f9cb0f07c53f00f,0x2f6530112f067c05,0x6bc03632bd10bb99,0x31303637cbb9ab39,0x090309131b909024,0x3f101063f7090301,0x0df1013019131306,0x61092f1901610174,0x9819191016ddc0f0,0x0130f5f1f5f17161,0x090161980df05313,0x00b13af01ed01053,0xf012108a0df18c01,0xa3f72f0a3ff3f0a3,0xa2f30301030e0f10,0x10ebf06103081030,0x22f26c1012160ebf,0x6c0b5f10b5f052f1,0x90df182f0101ad02,0x3191070f93d04016,0xf1ac01fd2183ffc1,0xe0f1243f4d040183,0x67871c01243f107d,0xf606d1a2f30243f0,0x197bf3f010130243,0x6131089017303090,0x063f086103031031,0x1063131063063f01,0x31010604d40df010,0x2bd1e60df3131030,0x80df042c01090f10,0xf87818683910101c,0x80df106101ed0159,0x01bc0f5f1068c018,0x013191313083069c,0x0308313131305301,0x50df308301010303,4639]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[Jc,Ja,Jf,Jq,Jb,Jl,Jg],[Jc,Ja,Jf,Jb,Kc,Jg],[Jc,Jn,Jd,Jf,Jb,Jg],[Jc,Jn,Jd,Jb,Kc,Jg],[Jc,Jn,Jd,Jb,JG,Jg],[Jc,Jj,Jd,Jf,Jb,JV,Jg],[Jc,Jj,Jd,Jf,Jb,Jg,Ke],[Jc,Jd,Jf,Jq,Jb,JV,Jg],[Jc,Jd,Jf,Jq,Jb,Jg,Ke]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 61) (nx := stop_x_6) (decHints stop_P 75 [0x42f027c7c0b5f00f,0x159f081a0f5c014c,0xfd21212930df403c,0xf1950df409d6ac30,0x1913ac1a60dfacd0,0x6013081519173010,0x0000803020173030]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 175 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[QK,Jc,Ja,Jd,Jf,Jb,Jg],[4210752250,Je,Jc,Ja,Jd,Jb,Jg],[Ql,Je,Jc,Ja,Jd,Jf,Jb,Jg],[Ql,Je,Jc,Ja,Jd,Jb,Jg],[Ql,Jc,Ja,Jd,Jf,Jb,Jg],[JH,Je,Jc,Ja,Jd,Jb],[JH,Je,Jc,Ja,Jd,Jb,Jl],[KF,Je,Jc,Ja,Jd,Jb,Jl,Jg],[0x0000550000005500,Je,Jc,Ja,Jd,Jb,JG,Jg],[JX,Jw,Je,Jc,Ja,Jd,Jb,Jg],[JX,Je,Jc,Ja,Jd,Jh,Jb,Jg],[JX,Jc,Ja,Jj,Jd,Jb,Jg],[JX,Jc,Ja,Jd,Jf,Jb,Jg],[KH,Je,Jc,Ja,Jd,Jb,Jg],[JY,Je,Jc,Ja,Jf,Jb,Jg],[JY,Jc,Ja,Jf,Jb,Jg],[Ju,Je,Jc,Ja,Jd,Jf,Jb,Jg],[Ju,Je,Jc,Ja,Jd,Jb,Jg],[Ju,Jc,Ja,Jd,Jf,Jb,Jg],[Ji,Jw,Je,Jc,Ja,Jb,Jg],[Ji,Jw,Jc,Ja,Jb,Jg],[Ji,Je,Jc,Ja,Jd,Jb,Jl,Jg],[Ji,Je,Jc,Ja,Jh,Jb,Jg],[Ji,Jc,JS,Jd,Jb,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 175) (nx := stop_x_7) (decHints stop_P 337 [0x274707454758731f,0x4757450175047578,0x0f9bf1f050475747,0xd80f4d2d3d760f06,0x60f5060f060fa1d0,0xbf060f8b02f6d5d0,0xaf48f1510a31df14,0x0404bf013c010b06,0xdf61030558f0358b,0x061f2f0656f04211,0xf10ad1a0f056fab1,0x0118f01210c9f056,0xf1f9f0c9f1bb0103,0x449fbbad1f9f741d,0x049f5404542541df,0x18af1b515c6bbc3f,0xb0f18afbd10721df,0x1f5261f521061f42,0x61f5351df261f526,0xf6fb5615030fb052,0xc0f0fbe0f5dd60d0,0xf3f0fb09c5382f56,0xd1fb9c51514c608f,0xc0fb72f5cd65e3ff,0x09d6641dfac0fb58,0xf92f0fbbc5442f65,0xa2f5ddcd6062f600,0xf1212181f21bc47f,0xf2081f04f181f2c2,0x81f21b2f281f6f0d,0xf1cc10c31df1c1f0,0x110f21c1f0b51548,0x1f0d040c1f00bcb0,0x251f1db2151f1215,0x00002a50df424241]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[Ji,Jc,Ja,Jn,Jd,Jb,Jg],[Ji,Jc,Ja,Jj,Jd,Jb,Jg],[Ji,Jc,Ja,Jd,Jf,Jb,Jg],[Ji,Jc,Ja,Jd,Jb,Kc,Jg],[Ji,Jc,Ja,Jd,Jb,JG,Jg],[Ji,Jc,Ja,Jd,Jb,JV,Jg],[Ji,Jc,Ja,Jd,Jb,Jl,Jg],[Ji,Jc,Ja,Jd,Jb,Jg,Ke],[Ji,Jc,Ja,Jd,Jb,Jg,K0],[Ji,Jc,Ja,Jf,Jb,Jg],[Ji,Jc,Ja,Jh,Jb,Jg],[Ji,Jc,Jn,Jd,Jb,Jg],[Jz,Je,Jc,Ja,Jd,Jb,Jg],[Ku,Je,Jc,Ja,Jd,Jb,Jg],[QR,Je,Jc,Ja,Jd,Jb,Jg],[Jo,Je,Jc,Ja,Jd,Jb,Jl,Jg],[Jo,Jc,Ja,Jd,Jf,Jb,Jg],[Jo,Jc,Ja,Jd,Jb,JG,Jg],[Jw,Je,Jc,Ja,Jd,Jb,JG,Jg],[Jw,Je,Jc,Ja,Jb,Jl,Jg],[Jw,Je,Jc,Jj,Jd,Jb,Jg],[Jk,Je,Jc,Ja,Jd,Jf,Jb,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 175) (nx := stop_x_7) (decHints stop_P 299 [0x7f24eb12124eb31f,0x12b40af1db21b2f9,0xf1db2104f240af12,0x33f4078f4a8f2433,0x1cd6cbd2f04110f2,0x39f98f78f751df10,0xf15851df10cb77f1,0xd90df1210cb1d50d,0x0510f87f0c1f54f0,0x11d040c1f0bcb77f,0x433f07424064f742,0x4fdbe2f133f98f42,0x7f251f4dd34f24f1,0xb064f54f251f1db9,0x4f1eb751dfa8f42e,0x1287f1b2f2201df4,0xf2136f1214136f24,0x515af00b1236f1f0,0x7f01715af84f01f1,0x1df1731df21a6f7a,0xf21a6f0138f01523,0x2d040a6f120f0111,0x79f40d41df42479f,0x1e3f620f3011f242,0x20f1b60dfa41df10,0x31431df03241df10,0x5f21031003f1228f,0x194f0daf05441df1,0x1df242d5f120daf0,0x2d5fe31dff31dfd3,0x12d5fad03f104f21,0xa21df3232094f212,0xf606314f62e7f360,0x0636a4f1223f6250,6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[Jk,Je,Jc,Ja,Jd,Jb,Jg],[Jk,Jc,Ja,Jd,Jf,Jb,Jg],[Qp,Je,Jc,Ja,Jd,Jb,Jg],[KM,Je,Jc,Ja,Jd,Jb,Jg],[Q1,Je,Jc,Ja,Jd,Jb,Jg],[J7,Je,Jc,Ja,Jd,Jb,JG,Jg],[J7,Je,Jc,Ja,Jb,Jl,Jg],[Qu,Je,Jc,Ja,Jd,Jb,Jg],[0x5555555550505050,Je,Jc,Ja,Jd,Jb,Jg],[0x5555555555005500,Je,Jc,Ja,Jd,Jb,Jg],[Vd,Jc,Ja,Jd,Jb,Jg],[Vf,Jc,Ja,Jd,Jb,Jg],[0xaaaaaaaa00aa00aa,Jc,Ja,Jd,Jb,Jg],[Je,Vg,Jc,Ja,Jd,Jb,Jg],[Je,Kh,Jc,Ja,Jd,Jb,Jg],[Je,JP,Jc,Ja,Jd,Jb,Jg],[Je,Jc,Ja,0xf0f0f0f0fafafafa,Jd,Jb,Jg],[Je,Jc,Ja,KU,Jd,Jb,Jg],[Je,Jc,Ja,Jn,Jd,Jb,Jg],[Je,Jc,Ja,Jj,Jd,Jf,Jb,Jg],[Je,Jc,Ja,Jj,Jd,Jq,Jb,Jg],[Je,Jc,Ja,Jj,Jd,Jb,Jl,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 175) (nx := stop_x_7) (decHints stop_P 256 [0xfc7f023f250f231f,0x3f250f8014c3d21d,0x250f5cd7f124f211,0x11df021f250f0b4f,0x250f8089d3e41df8,0x4f30d4f24f14f21f,0xdf10bf1b06062f6c,0xdf01b0bfe4f12921,0x0e6f071f0e6f1421,0x105f707808e6ff4f,0x3031050558f03507,0x50dbf010dbf05010,0x827f037f037f037f,0x8d6f8d6f027f827f,0x4542150df4540d6f,0xf0490df4542c90df,0xa1f0b1f52b1f52b1,0x1241f0a1f52a1f52,0x808ab241df10c2f2,0x101d3f628f31241f,0x41df4070115f241f,0xb1218ff2f1450df5,0x04e8f12124eb124e,0x231212113f623131,0x9f4b1312113f9101,0x1d9f155f0168f21d,0xf125f01f4f0294f0,0x00003d040130f0b0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[Je,Jc,Ja,Jj,Jd,Jb,Jg,K0],[Je,Jc,Ja,Jd,0xff00ff00ffaaffaa,Jb,Jg],[Je,Jc,Ja,Jd,QE,Jb,Jg],[Je,Jc,Ja,Jd,J0,Jb,Jg],[Je,Jc,Ja,Jd,Jf,Jq,Jb,Jg],[Je,Jc,Ja,Jd,Jf,Jb,JG,Jg],[Je,Jc,Ja,Jd,Jf,Jb,JV,Jg],[Je,Jc,Ja,Jd,Jf,Jb,Jl,Jg],[Je,Jc,Ja,Jd,Jf,Jb,JJ,Jg],[Je,Jc,Ja,Jd,Jf,Jb,Jg,Ke],[Je,Jc,Ja,Jd,Jf,Jb,Jg,K0],[Je,Jc,Ja,Jd,Jf,Jb,Jg,QJ],[Je,Jc,Ja,Jd,Jh,Jb,JG,Jg],[Je,Jc,Ja,Jd,Jq,Jb,Jg],[Je,Jc,Ja,Jd,Jb,Kc,Jg],[Je,Jc,Ja,Jd,Jb,Qj,Jg],[Je,Jc,Ja,Jd,Jb,JA,Jg],[Je,Jc,Ja,Jd,Jb,VI,Jg],[Je,Jc,Ja,Jd,Jb,0xffffaa00ffffaa00,Jg],[Je,Jc,Ja,Jd,Jb,JG,JJ,Jg],[Je,Jc,Ja,Jd,Jb,VK,Jg],[Je,Jc,Ja,Jd,Jb,Jl,JJ,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 175) (nx := stop_x_7) (decHints stop_P 316 [0x8005f8167124731f,0x0545741df4074547,0x618f621df0b20df5,0x41df424269f51b7f,0x1df1731df24269fa,0x2f2103407c638f82,0x3223f32308c3f30e,0x101c0f302831df12,0x540133b035de0df3,0x8f34072f5313189f,0xf30abf0465f1010b,0x010cc04c30f30135,0x560210cc0401510f,0x4fd2f3034d04018c,0x3439c53515130853,0x5f3780810c8f37d0,0x4081780847101314,0xf010405451380430,0x295f1230f3103175,0x3f295fbb75f1db21,0x0f3025f2145f35f2,0x5c21df157fee0df3,0xf0b498f78f16bec0,0xfd41df40b548f139,0xf1038f231df1360d,0xa0f431dfd31df071,0x1bf1c05071f0128f,0xdf42101bf01558f0,0x072f3101301306a0,0x0f1f80df65f8d131,0xed0106af01050103,49828236]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[Je,Jc,Ja,Jd,Jb,JJ,Jg],[Je,Jc,Ja,Jd,Jb,0xfffffff0fffffff0,Jg],[Je,Jc,Ja,Jd,Jb,Jg,VN],[Je,Jc,Ja,Jd,Jb,Jg,0xffffffff55005500],[Je,Jc,Ja,Jd,Jb,Jg,0xfffffffffafafafa],[Je,Jc,Ja,Jd,Jb,Jg,QJ],[Je,Jc,Ja,Jd,Jb,Jg,0xfffffffffff0fff0],[Je,Jc,Ja,Jd,JA,Jg],[Je,Jc,Ja,Jf,Jb,Jl,Jg],[Je,Jc,Ja,Jh,Jb,Jl,Jg],[Je,Jc,Jn,Jd,Jb,Jg],[Je,Jc,Jj,Jd,Jb,JV,Jg],[Je,Jc,Jj,Jd,Jb,Jg,Ke],[Je,Jc,Jd,Jh,Jb,JV,Jg],[Je,Jc,Jd,Jh,Jb,Jg,Ke],[Vg,Jc,Ja,Jd,Jb,Jg],[Kh,Jc,Ja,Jd,Jb,Jg],[JP,Jc,Ja,Jd,Jb,Jg],[Jc,Ja,Jj,Jd,Jf,Jb,Jg],[Jc,Ja,Jj,Jd,Jb,JG,Jg],[Jc,Ja,Jd,Jf,Jq,Jb,Jg],[Jc,Ja,Jd,Jf,Jb,JG,Jg],[Jc,Ja,Jd,Jf,Jb,JV,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 175) (nx := stop_x_7) (decHints stop_P 286 [0x0cb15020f55f331f,0x1df3030f30d8f501,0x7cf90f12f9c51002,0xf72c0507cf0130f0,0x747074707801e31d,0xf271f07801757470,0xf8052f531df8f31d,0xf10cc7b331df0271,0x5043c15015211f68,0x4fa4f25f831df2cc,0xaf5d525182f5020b,0xb050202af0125f02,0xf1eb851dfa8f424e,0xaf412c31df12b31d,0x121535f1aafb8f1a,0x1545f19afc8f19af,0x70df35f54f010312,0x50745f64f0170503,0xf52a1f0b1f52b1f0,0x341df8c2f241f0a1,0x8f0441df241f806c,0x0f21c8fb8fe7f24e,0x068f2408bd65f10f,0x40df801fdd0f55f3,0x95f55f1275f03f1b,0x51dfb51df21f21f2,0xdff0f501dfdbe2fc,0x00f92f251df30451,0x867f0f0df88f3808,0x089f8fc0c05b41df,0x4f1065f10d7f75f3,0x0f584f01f105105e,0x01b51df0abf5408e,645263]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[Jc,Ja,Jd,Jf,Jb,Jl,Jg],[Jc,Ja,Jd,Jf,Jb,JJ,Jg],[Jc,Ja,Jd,Jf,Jb,Jg,VO],[Jc,Ja,Jd,Jf,Jb,Jg,Ke],[Jc,Ja,Jd,Jf,Jb,Jg,K0],[Jc,Ja,Jd,Jf,Jb,Jg,QJ],[Jc,Ja,Jf,Jb,Jl,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 175) (nx := stop_x_7) (decHints stop_P 83 [0x040a2f510f2cc31f,0xf251df30d8f80f05,0xd2f5f7f3088f30c4,0x74f01f701df34fcb,0x04722f32fbcbc84f,0x8254c51df7504054,0x4547508084780a7f,0x0d4f451df2cc7505,0x006d52543c47f502]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 120 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[QK,Je,Jc,Ja,Jd,Jb,Jg],[4278255360,Je,Jc,Ja,Jd,Jb,Jg],[JX,Je,Jc,Ja,Jd,Jb,Jg],[JY,Je,Jc,Ja,Jd,Jb,Jg],[Ji,Je,Jc,Ja,Jd,Jb,Jg],[Ji,Jc,Ja,Jd,Jb,Jg],[Jo,Je,Jc,Ja,Jd,Jb,Jg],[Jw,Je,Jc,Ja,Jd,Jb,Jg],[J7,Je,Jc,Ja,Jd,Jb,Jg],[Ve,Je,Jc,Ja,Jd,Jb,Jg],[Je,Jc,Ja,Jj,Jd,Jb,Jg],[Je,Jc,Ja,Jd,Jf,Jb,Jg],[Je,Jc,Ja,Jd,Jh,Jb,Jg],[Je,Jc,Ja,Jd,Jb,JG,Jg],[Je,Jc,Ja,Jd,Jb,JV,Jg],[Je,Jc,Ja,Jd,Jb,Jl,Jg],[Je,Jc,Ja,Jd,Jb,Jg,VO],[Je,Jc,Ja,Jd,Jb,Jg,Ke],[Je,Jc,Ja,Jd,Jb,Jg,K0],[Jc,Ja,Jd,Jf,Jb,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 120) (nx := stop_x_8) (decHints stop_P 507 [0xf4247f4fbf5621df,0xfa2f20fbf4b4a204,0x46fa2a246fe0f423,0xde0df499fa246fa2,0xa9b2d4a5f4214f42,0x1dfbc2a0d1d1b99f,0xd216fa216f92f481,0x0df4dc2a216fa4d3,0x7f440f42b211dfee,0x25c2c4232f4dc458,0x0f16d8d2dc40b3c4,0x12f2ab22f4dc4129,0xdc40b42f440f5c2c,0x24252f0b4c7da0f2,0x5f406f20b2ad0b9d,0x406f4597f4224f48,0x6c22b06fbdb0f42b,0xc5ffd4d7f00f241b,0xf584f2a94f201df2,0x800d7c87d6ddd2c5,0xf2e5f40f20cd2c5f,0xc4242e5f5a7f2554,0xe9fdc209c2e5f408,0x85f02e9f424564f2,0x232fc4f57f12b42b,0x7fdd2b485f2dd4f1,0x3f144f0f0df2a4fc,0x0f145f1ff0f11b2c,0xf1b2f21b67f253b2,0x242b0f4c4f57f240,0x9b421fc2f525c2c4,0xf0df240f54bf7f45,0x2f5d2f62fe3f44f6,0x210f53d03fcb242e,0xf34f5d02f01f77f5,0xfa0f8d219f6bec11,0xf219f801ddb82444,0xf2f2574fb7f13fb4,0x1fc2fbdd4f1a5f05,0xcdb1ba5fa4a8c3c2,0x1df21ac0f12f0f17,0x09fa4abb18b01f50,0xb24ce4fd2f1c7f2b,0xb4f1b09fa1b4f0f1,0x67f229fa201b274f,0x90f08ff4f03fcb6c,0xb01f701df40a9c9d,0x0cdb7f229fa82f07,0x2a2a72f0274f01b2,0x40470dff7f4fc1ca,0x9f4a4211f4a4220f,0x52f05fe2f1a4f2bb,0x2bb9fac1420f04a2,0x2ad3f72f2f02a13f,0xd415f10f0b2f4a9f,0xa9fd0f8411f04a2a,0x0f2a2aed72f2f020,0x205f5e4ff3fe7f24,0x4d08ff4f25cdc2c5,0xdf80f021df5215f5,50209]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 20 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Je,Jc,Ja,Jd,Jb,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 20) (nx := stop_x_9) (decHints stop_P 29 [0xd2d0d1c1d2bf8f7d,0x02fecf1fa8bfc0c6,0x5da3d7b9b2bf8f4b,0x00003b80f6b4da2b]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18445336534757997785
def wit : Circuit := ⟨[⟨.or, [1,5]⟩,⟨.not, [4]⟩,⟨.or, [7,6]⟩,⟨.or, [1,3]⟩,⟨.or, [9,4]⟩,⟨.and, [8,10]⟩,⟨.or, [0,3]⟩,⟨.and, [12,6]⟩,⟨.or, [2,13]⟩,⟨.and, [14,11]⟩,⟨.or, [12,10]⟩,⟨.not, [16]⟩,⟨.or, [15,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 13) (p3 := 29) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_129720__k13

theorem PEqualNP.Outside.V_meta_129720__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336534757997785 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336534757997785 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129720__k13.upper, PEqualNP.Outside.V_meta_129720__k13.lower⟩
